import OMAReductions.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262357.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a262357

private theorem exists_1051 (hpos : 0<1051) (h4 : ¬4∣1051) (hc : (∀ u v : ℕ, 0<u → 1051≠u^2+v^2 ∧ 1051≠2*u^2+v^2 ∧ 1051≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1051 w x y z :=
  have h := hc 21 13 (by decide)
  absurd rfl (h.2.1 : 1051≠2*21^2+13^2)
private theorem exists_1052 (hpos : 0<1052) (h4 : ¬4∣1052) (hc : (∀ u v : ℕ, 0<u → 1052≠u^2+v^2 ∧ 1052≠2*u^2+v^2 ∧ 1052≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1052 w x y z :=
  absurd (by decide) h4
private theorem exists_1053 (hpos : 0<1053) (h4 : ¬4∣1053) (hc : (∀ u v : ℕ, 0<u → 1053≠u^2+v^2 ∧ 1053≠2*u^2+v^2 ∧ 1053≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1053 w x y z :=
  have h := hc 18 27 (by decide)
  absurd rfl (h.1 : 1053≠1*18^2+27^2)
private theorem exists_1054 (hpos : 0<1054) (h4 : ¬4∣1054) (hc : (∀ u v : ℕ, 0<u → 1054≠u^2+v^2 ∧ 1054≠2*u^2+v^2 ∧ 1054≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1054 w x y z :=
  ⟨4, 14, 29, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨946, by norm_num⟩⟩⟩
private theorem exists_1055 (hpos : 0<1055) (h4 : ¬4∣1055) (hc : (∀ u v : ℕ, 0<u → 1055≠u^2+v^2 ∧ 1055≠2*u^2+v^2 ∧ 1055≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1055 w x y z :=
  ⟨1, 27, 10, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1473, by norm_num⟩⟩⟩
private theorem exists_1056 (hpos : 0<1056) (h4 : ¬4∣1056) (hc : (∀ u v : ℕ, 0<u → 1056≠u^2+v^2 ∧ 1056≠2*u^2+v^2 ∧ 1056≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1056 w x y z :=
  absurd (by decide) h4
private theorem exists_1057 (hpos : 0<1057) (h4 : ¬4∣1057) (hc : (∀ u v : ℕ, 0<u → 1057≠u^2+v^2 ∧ 1057≠2*u^2+v^2 ∧ 1057≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1057 w x y z :=
  ⟨2, 24, 6, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1188, by norm_num⟩⟩⟩
private theorem exists_1058 (hpos : 0<1058) (h4 : ¬4∣1058) (hc : (∀ u v : ℕ, 0<u → 1058≠u^2+v^2 ∧ 1058≠2*u^2+v^2 ∧ 1058≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1058 w x y z :=
  have h := hc 23 23 (by decide)
  absurd rfl (h.1 : 1058≠1*23^2+23^2)
private theorem exists_1059 (hpos : 0<1059) (h4 : ¬4∣1059) (hc : (∀ u v : ℕ, 0<u → 1059≠u^2+v^2 ∧ 1059≠2*u^2+v^2 ∧ 1059≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1059 w x y z :=
  have h := hc 7 31 (by decide)
  absurd rfl (h.2.1 : 1059≠2*7^2+31^2)
private theorem exists_1060 (hpos : 0<1060) (h4 : ¬4∣1060) (hc : (∀ u v : ℕ, 0<u → 1060≠u^2+v^2 ∧ 1060≠2*u^2+v^2 ∧ 1060≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1060 w x y z :=
  absurd (by decide) h4
private theorem exists_1061 (hpos : 0<1061) (h4 : ¬4∣1061) (hc : (∀ u v : ℕ, 0<u → 1061≠u^2+v^2 ∧ 1061≠2*u^2+v^2 ∧ 1061≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1061 w x y z :=
  have h := hc 10 31 (by decide)
  absurd rfl (h.1 : 1061≠1*10^2+31^2)
private theorem exists_1062 (hpos : 0<1062) (h4 : ¬4∣1062) (hc : (∀ u v : ℕ, 0<u → 1062≠u^2+v^2 ∧ 1062≠2*u^2+v^2 ∧ 1062≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1062 w x y z :=
  have h := hc 9 30 (by decide)
  absurd rfl (h.2.1 : 1062≠2*9^2+30^2)
private theorem exists_1063 (hpos : 0<1063) (h4 : ¬4∣1063) (hc : (∀ u v : ℕ, 0<u → 1063≠u^2+v^2 ∧ 1063≠2*u^2+v^2 ∧ 1063≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1063 w x y z :=
  ⟨1, 23, 2, 23, by unfold P; exact ⟨by norm_num, by norm_num, ⟨437, by norm_num⟩⟩⟩
private theorem exists_1064 (hpos : 0<1064) (h4 : ¬4∣1064) (hc : (∀ u v : ℕ, 0<u → 1064≠u^2+v^2 ∧ 1064≠2*u^2+v^2 ∧ 1064≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1064 w x y z :=
  absurd (by decide) h4
private theorem exists_1065 (hpos : 0<1065) (h4 : ¬4∣1065) (hc : (∀ u v : ℕ, 0<u → 1065≠u^2+v^2 ∧ 1065≠2*u^2+v^2 ∧ 1065≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1065 w x y z :=
  ⟨2, 6, 31, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2258, by norm_num⟩⟩⟩
private theorem exists_1066 (hpos : 0<1066) (h4 : ¬4∣1066) (hc : (∀ u v : ℕ, 0<u → 1066≠u^2+v^2 ∧ 1066≠2*u^2+v^2 ∧ 1066≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1066 w x y z :=
  have h := hc 15 29 (by decide)
  absurd rfl (h.1 : 1066≠1*15^2+29^2)
private theorem exists_1067 (hpos : 0<1067) (h4 : ¬4∣1067) (hc : (∀ u v : ℕ, 0<u → 1067≠u^2+v^2 ∧ 1067≠2*u^2+v^2 ∧ 1067≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1067 w x y z :=
  have h := hc 13 27 (by decide)
  absurd rfl (h.2.1 : 1067≠2*13^2+27^2)
private theorem exists_1068 (hpos : 0<1068) (h4 : ¬4∣1068) (hc : (∀ u v : ℕ, 0<u → 1068≠u^2+v^2 ∧ 1068≠2*u^2+v^2 ∧ 1068≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1068 w x y z :=
  absurd (by decide) h4
private theorem exists_1069 (hpos : 0<1069) (h4 : ¬4∣1069) (hc : (∀ u v : ℕ, 0<u → 1069≠u^2+v^2 ∧ 1069≠2*u^2+v^2 ∧ 1069≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1069 w x y z :=
  have h := hc 3 32 (by decide)
  absurd rfl (h.2.2 : 1069≠5*3^2+32^2)
private theorem exists_1070 (hpos : 0<1070) (h4 : ¬4∣1070) (hc : (∀ u v : ℕ, 0<u → 1070≠u^2+v^2 ∧ 1070≠2*u^2+v^2 ∧ 1070≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1070 w x y z :=
  have h := hc 13 15 (by decide)
  absurd rfl (h.2.2 : 1070≠5*13^2+15^2)
private theorem exists_1071 (hpos : 0<1071) (h4 : ¬4∣1071) (hc : (∀ u v : ℕ, 0<u → 1071≠u^2+v^2 ∧ 1071≠2*u^2+v^2 ∧ 1071≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1071 w x y z :=
  ⟨1, 3, 10, 31, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2777, by norm_num⟩⟩⟩
private theorem exists_1072 (hpos : 0<1072) (h4 : ¬4∣1072) (hc : (∀ u v : ℕ, 0<u → 1072≠u^2+v^2 ∧ 1072≠2*u^2+v^2 ∧ 1072≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1072 w x y z :=
  absurd (by decide) h4
private theorem exists_1073 (hpos : 0<1073) (h4 : ¬4∣1073) (hc : (∀ u v : ℕ, 0<u → 1073≠u^2+v^2 ∧ 1073≠2*u^2+v^2 ∧ 1073≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1073 w x y z :=
  have h := hc 7 32 (by decide)
  absurd rfl (h.1 : 1073≠1*7^2+32^2)
private theorem exists_1074 (hpos : 0<1074) (h4 : ¬4∣1074) (hc : (∀ u v : ℕ, 0<u → 1074≠u^2+v^2 ∧ 1074≠2*u^2+v^2 ∧ 1074≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1074 w x y z :=
  have h := hc 5 32 (by decide)
  absurd rfl (h.2.1 : 1074≠2*5^2+32^2)
private theorem exists_1075 (hpos : 0<1075) (h4 : ¬4∣1075) (hc : (∀ u v : ℕ, 0<u → 1075≠u^2+v^2 ∧ 1075≠2*u^2+v^2 ∧ 1075≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1075 w x y z :=
  have h := hc 15 25 (by decide)
  absurd rfl (h.2.1 : 1075≠2*15^2+25^2)
private theorem exists_1076 (hpos : 0<1076) (h4 : ¬4∣1076) (hc : (∀ u v : ℕ, 0<u → 1076≠u^2+v^2 ∧ 1076≠2*u^2+v^2 ∧ 1076≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1076 w x y z :=
  absurd (by decide) h4
private theorem exists_1077 (hpos : 0<1077) (h4 : ¬4∣1077) (hc : (∀ u v : ℕ, 0<u → 1077≠u^2+v^2 ∧ 1077≠2*u^2+v^2 ∧ 1077≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1077 w x y z :=
  ⟨7, 30, 8, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨850, by norm_num⟩⟩⟩
private theorem exists_1078 (hpos : 0<1078) (h4 : ¬4∣1078) (hc : (∀ u v : ℕ, 0<u → 1078≠u^2+v^2 ∧ 1078≠2*u^2+v^2 ∧ 1078≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1078 w x y z :=
  have h := hc 21 14 (by decide)
  absurd rfl (h.2.1 : 1078≠2*21^2+14^2)
private theorem exists_1079 (hpos : 0<1079) (h4 : ¬4∣1079) (hc : (∀ u v : ℕ, 0<u → 1079≠u^2+v^2 ∧ 1079≠2*u^2+v^2 ∧ 1079≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1079 w x y z :=
  ⟨2, 21, 25, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1353, by norm_num⟩⟩⟩
private theorem exists_1080 (hpos : 0<1080) (h4 : ¬4∣1080) (hc : (∀ u v : ℕ, 0<u → 1080≠u^2+v^2 ∧ 1080≠2*u^2+v^2 ∧ 1080≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1080 w x y z :=
  absurd (by decide) h4
private theorem exists_1081 (hpos : 0<1081) (h4 : ¬4∣1081) (hc : (∀ u v : ℕ, 0<u → 1081≠u^2+v^2 ∧ 1081≠2*u^2+v^2 ∧ 1081≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1081 w x y z :=
  have h := hc 9 26 (by decide)
  absurd rfl (h.2.2 : 1081≠5*9^2+26^2)
private theorem exists_1082 (hpos : 0<1082) (h4 : ¬4∣1082) (hc : (∀ u v : ℕ, 0<u → 1082≠u^2+v^2 ∧ 1082≠2*u^2+v^2 ∧ 1082≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1082 w x y z :=
  have h := hc 11 31 (by decide)
  absurd rfl (h.1 : 1082≠1*11^2+31^2)
private theorem exists_1083 (hpos : 0<1083) (h4 : ¬4∣1083) (hc : (∀ u v : ℕ, 0<u → 1083≠u^2+v^2 ∧ 1083≠2*u^2+v^2 ∧ 1083≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1083 w x y z :=
  have h := hc 11 29 (by decide)
  absurd rfl (h.2.1 : 1083≠2*11^2+29^2)
private theorem exists_1084 (hpos : 0<1084) (h4 : ¬4∣1084) (hc : (∀ u v : ℕ, 0<u → 1084≠u^2+v^2 ∧ 1084≠2*u^2+v^2 ∧ 1084≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1084 w x y z :=
  absurd (by decide) h4
private theorem exists_1085 (hpos : 0<1085) (h4 : ¬4∣1085) (hc : (∀ u v : ℕ, 0<u → 1085≠u^2+v^2 ∧ 1085≠2*u^2+v^2 ∧ 1085≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1085 w x y z :=
  ⟨2, 12, 19, 24, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4116, by norm_num⟩⟩⟩
private theorem exists_1086 (hpos : 0<1086) (h4 : ¬4∣1086) (hc : (∀ u v : ℕ, 0<u → 1086≠u^2+v^2 ∧ 1086≠2*u^2+v^2 ∧ 1086≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1086 w x y z :=
  have h := hc 5 31 (by decide)
  absurd rfl (h.2.2 : 1086≠5*5^2+31^2)
private theorem exists_1087 (hpos : 0<1087) (h4 : ¬4∣1087) (hc : (∀ u v : ℕ, 0<u → 1087≠u^2+v^2 ∧ 1087≠2*u^2+v^2 ∧ 1087≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1087 w x y z :=
  ⟨2, 23, 5, 23, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1081, by norm_num⟩⟩⟩
private theorem exists_1088 (hpos : 0<1088) (h4 : ¬4∣1088) (hc : (∀ u v : ℕ, 0<u → 1088≠u^2+v^2 ∧ 1088≠2*u^2+v^2 ∧ 1088≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1088 w x y z :=
  absurd (by decide) h4
private theorem exists_1089 (hpos : 0<1089) (h4 : ¬4∣1089) (hc : (∀ u v : ℕ, 0<u → 1089≠u^2+v^2 ∧ 1089≠2*u^2+v^2 ∧ 1089≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1089 w x y z :=
  have h := hc 8 31 (by decide)
  absurd rfl (h.2.1 : 1089≠2*8^2+31^2)
private theorem exists_1090 (hpos : 0<1090) (h4 : ¬4∣1090) (hc : (∀ u v : ℕ, 0<u → 1090≠u^2+v^2 ∧ 1090≠2*u^2+v^2 ∧ 1090≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1090 w x y z :=
  have h := hc 1 33 (by decide)
  absurd rfl (h.1 : 1090≠1*1^2+33^2)
private theorem exists_1091 (hpos : 0<1091) (h4 : ¬4∣1091) (hc : (∀ u v : ℕ, 0<u → 1091≠u^2+v^2 ∧ 1091≠2*u^2+v^2 ∧ 1091≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1091 w x y z :=
  have h := hc 1 33 (by decide)
  absurd rfl (h.2.1 : 1091≠2*1^2+33^2)
private theorem exists_1092 (hpos : 0<1092) (h4 : ¬4∣1092) (hc : (∀ u v : ℕ, 0<u → 1092≠u^2+v^2 ∧ 1092≠2*u^2+v^2 ∧ 1092≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1092 w x y z :=
  absurd (by decide) h4
private theorem exists_1093 (hpos : 0<1093) (h4 : ¬4∣1093) (hc : (∀ u v : ℕ, 0<u → 1093≠u^2+v^2 ∧ 1093≠2*u^2+v^2 ∧ 1093≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1093 w x y z :=
  have h := hc 2 33 (by decide)
  absurd rfl (h.1 : 1093≠1*2^2+33^2)
private theorem exists_1094 (hpos : 0<1094) (h4 : ¬4∣1094) (hc : (∀ u v : ℕ, 0<u → 1094≠u^2+v^2 ∧ 1094≠2*u^2+v^2 ∧ 1094≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1094 w x y z :=
  have h := hc 1 33 (by decide)
  absurd rfl (h.2.2 : 1094≠5*1^2+33^2)
private theorem exists_1095 (hpos : 0<1095) (h4 : ¬4∣1095) (hc : (∀ u v : ℕ, 0<u → 1095≠u^2+v^2 ∧ 1095≠2*u^2+v^2 ∧ 1095≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1095 w x y z :=
  ⟨5, 13, 30, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨915, by norm_num⟩⟩⟩
private theorem exists_1096 (hpos : 0<1096) (h4 : ¬4∣1096) (hc : (∀ u v : ℕ, 0<u → 1096≠u^2+v^2 ∧ 1096≠2*u^2+v^2 ∧ 1096≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1096 w x y z :=
  absurd (by decide) h4
private theorem exists_1097 (hpos : 0<1097) (h4 : ¬4∣1097) (hc : (∀ u v : ℕ, 0<u → 1097≠u^2+v^2 ∧ 1097≠2*u^2+v^2 ∧ 1097≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1097 w x y z :=
  have h := hc 2 33 (by decide)
  absurd rfl (h.2.1 : 1097≠2*2^2+33^2)
private theorem exists_1098 (hpos : 0<1098) (h4 : ¬4∣1098) (hc : (∀ u v : ℕ, 0<u → 1098≠u^2+v^2 ∧ 1098≠2*u^2+v^2 ∧ 1098≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1098 w x y z :=
  have h := hc 3 33 (by decide)
  absurd rfl (h.1 : 1098≠1*3^2+33^2)
private theorem exists_1099 (hpos : 0<1099) (h4 : ¬4∣1099) (hc : (∀ u v : ℕ, 0<u → 1099≠u^2+v^2 ∧ 1099≠2*u^2+v^2 ∧ 1099≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1099 w x y z :=
  ⟨5, 32, 7, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨530, by norm_num⟩⟩⟩
private theorem exists_1100 (hpos : 0<1100) (h4 : ¬4∣1100) (hc : (∀ u v : ℕ, 0<u → 1100≠u^2+v^2 ∧ 1100≠2*u^2+v^2 ∧ 1100≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1100 w x y z :=
  absurd (by decide) h4
private theorem exists_1101 (hpos : 0<1101) (h4 : ¬4∣1101) (hc : (∀ u v : ℕ, 0<u → 1101≠u^2+v^2 ∧ 1101≠2*u^2+v^2 ∧ 1101≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1101 w x y z :=
  have h := hc 13 16 (by decide)
  absurd rfl (h.2.2 : 1101≠5*13^2+16^2)
private theorem exists_1102 (hpos : 0<1102) (h4 : ¬4∣1102) (hc : (∀ u v : ℕ, 0<u → 1102≠u^2+v^2 ∧ 1102≠2*u^2+v^2 ∧ 1102≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1102 w x y z :=
  ⟨2, 33, 3, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨231, by norm_num⟩⟩⟩
private theorem exists_1103 (hpos : 0<1103) (h4 : ¬4∣1103) (hc : (∀ u v : ℕ, 0<u → 1103≠u^2+v^2 ∧ 1103≠2*u^2+v^2 ∧ 1103≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1103 w x y z :=
  ⟨3, 23, 6, 23, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1311, by norm_num⟩⟩⟩
private theorem exists_1104 (hpos : 0<1104) (h4 : ¬4∣1104) (hc : (∀ u v : ℕ, 0<u → 1104≠u^2+v^2 ∧ 1104≠2*u^2+v^2 ∧ 1104≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1104 w x y z :=
  absurd (by decide) h4
private theorem exists_1105 (hpos : 0<1105) (h4 : ¬4∣1105) (hc : (∀ u v : ℕ, 0<u → 1105≠u^2+v^2 ∧ 1105≠2*u^2+v^2 ∧ 1105≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1105 w x y z :=
  have h := hc 4 33 (by decide)
  absurd rfl (h.1 : 1105≠1*4^2+33^2)
private theorem exists_1106 (hpos : 0<1106) (h4 : ¬4∣1106) (hc : (∀ u v : ℕ, 0<u → 1106≠u^2+v^2 ∧ 1106≠2*u^2+v^2 ∧ 1106≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1106 w x y z :=
  ⟨1, 33, 4, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨297, by norm_num⟩⟩⟩
private theorem exists_1107 (hpos : 0<1107) (h4 : ¬4∣1107) (hc : (∀ u v : ℕ, 0<u → 1107≠u^2+v^2 ∧ 1107≠2*u^2+v^2 ∧ 1107≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1107 w x y z :=
  have h := hc 3 33 (by decide)
  absurd rfl (h.2.1 : 1107≠2*3^2+33^2)
private theorem exists_1108 (hpos : 0<1108) (h4 : ¬4∣1108) (hc : (∀ u v : ℕ, 0<u → 1108≠u^2+v^2 ∧ 1108≠2*u^2+v^2 ∧ 1108≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1108 w x y z :=
  absurd (by decide) h4
private theorem exists_1109 (hpos : 0<1109) (h4 : ¬4∣1109) (hc : (∀ u v : ℕ, 0<u → 1109≠u^2+v^2 ∧ 1109≠2*u^2+v^2 ∧ 1109≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1109 w x y z :=
  have h := hc 2 33 (by decide)
  absurd rfl (h.2.2 : 1109≠5*2^2+33^2)
private theorem exists_1110 (hpos : 0<1110) (h4 : ¬4∣1110) (hc : (∀ u v : ℕ, 0<u → 1110≠u^2+v^2 ∧ 1110≠2*u^2+v^2 ∧ 1110≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1110 w x y z :=
  ⟨6, 23, 4, 23, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1058, by norm_num⟩⟩⟩
private theorem exists_1111 (hpos : 0<1111) (h4 : ¬4∣1111) (hc : (∀ u v : ℕ, 0<u → 1111≠u^2+v^2 ∧ 1111≠2*u^2+v^2 ∧ 1111≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1111 w x y z :=
  ⟨2, 11, 31, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1583, by norm_num⟩⟩⟩
private theorem exists_1112 (hpos : 0<1112) (h4 : ¬4∣1112) (hc : (∀ u v : ℕ, 0<u → 1112≠u^2+v^2 ∧ 1112≠2*u^2+v^2 ∧ 1112≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1112 w x y z :=
  absurd (by decide) h4
private theorem exists_1113 (hpos : 0<1113) (h4 : ¬4∣1113) (hc : (∀ u v : ℕ, 0<u → 1113≠u^2+v^2 ∧ 1113≠2*u^2+v^2 ∧ 1113≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1113 w x y z :=
  ⟨2, 9, 32, 2, by unfold P; exact ⟨by norm_num, by norm_num, ⟨862, by norm_num⟩⟩⟩
private theorem exists_1114 (hpos : 0<1114) (h4 : ¬4∣1114) (hc : (∀ u v : ℕ, 0<u → 1114≠u^2+v^2 ∧ 1114≠2*u^2+v^2 ∧ 1114≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1114 w x y z :=
  have h := hc 5 33 (by decide)
  absurd rfl (h.1 : 1114≠1*5^2+33^2)
private theorem exists_1115 (hpos : 0<1115) (h4 : ¬4∣1115) (hc : (∀ u v : ℕ, 0<u → 1115≠u^2+v^2 ∧ 1115≠2*u^2+v^2 ∧ 1115≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1115 w x y z :=
  ⟨7, 20, 21, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3010, by norm_num⟩⟩⟩
private theorem exists_1116 (hpos : 0<1116) (h4 : ¬4∣1116) (hc : (∀ u v : ℕ, 0<u → 1116≠u^2+v^2 ∧ 1116≠2*u^2+v^2 ∧ 1116≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1116 w x y z :=
  absurd (by decide) h4
private theorem exists_1117 (hpos : 0<1117) (h4 : ¬4∣1117) (hc : (∀ u v : ℕ, 0<u → 1117≠u^2+v^2 ∧ 1117≠2*u^2+v^2 ∧ 1117≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1117 w x y z :=
  have h := hc 21 26 (by decide)
  absurd rfl (h.1 : 1117≠1*21^2+26^2)
private theorem exists_1118 (hpos : 0<1118) (h4 : ¬4∣1118) (hc : (∀ u v : ℕ, 0<u → 1118≠u^2+v^2 ∧ 1118≠2*u^2+v^2 ∧ 1118≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1118 w x y z :=
  ⟨2, 21, 23, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2697, by norm_num⟩⟩⟩
private theorem exists_1119 (hpos : 0<1119) (h4 : ¬4∣1119) (hc : (∀ u v : ℕ, 0<u → 1119≠u^2+v^2 ∧ 1119≠2*u^2+v^2 ∧ 1119≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1119 w x y z :=
  ⟨5, 1, 2, 33, by unfold P; exact ⟨by norm_num, by norm_num, ⟨945, by norm_num⟩⟩⟩
private theorem exists_1120 (hpos : 0<1120) (h4 : ¬4∣1120) (hc : (∀ u v : ℕ, 0<u → 1120≠u^2+v^2 ∧ 1120≠2*u^2+v^2 ∧ 1120≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1120 w x y z :=
  absurd (by decide) h4
private theorem exists_1121 (hpos : 0<1121) (h4 : ¬4∣1121) (hc : (∀ u v : ℕ, 0<u → 1121≠u^2+v^2 ∧ 1121≠2*u^2+v^2 ∧ 1121≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1121 w x y z :=
  have h := hc 4 33 (by decide)
  absurd rfl (h.2.1 : 1121≠2*4^2+33^2)
private theorem exists_1122 (hpos : 0<1122) (h4 : ¬4∣1122) (hc : (∀ u v : ℕ, 0<u → 1122≠u^2+v^2 ∧ 1122≠2*u^2+v^2 ∧ 1122≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1122 w x y z :=
  have h := hc 7 32 (by decide)
  absurd rfl (h.2.1 : 1122≠2*7^2+32^2)
private theorem exists_1123 (hpos : 0<1123) (h4 : ¬4∣1123) (hc : (∀ u v : ℕ, 0<u → 1123≠u^2+v^2 ∧ 1123≠2*u^2+v^2 ∧ 1123≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1123 w x y z :=
  have h := hc 9 31 (by decide)
  absurd rfl (h.2.1 : 1123≠2*9^2+31^2)
private theorem exists_1124 (hpos : 0<1124) (h4 : ¬4∣1124) (hc : (∀ u v : ℕ, 0<u → 1124≠u^2+v^2 ∧ 1124≠2*u^2+v^2 ∧ 1124≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1124 w x y z :=
  absurd (by decide) h4
private theorem exists_1125 (hpos : 0<1125) (h4 : ¬4∣1125) (hc : (∀ u v : ℕ, 0<u → 1125≠u^2+v^2 ∧ 1125≠2*u^2+v^2 ∧ 1125≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1125 w x y z :=
  have h := hc 6 33 (by decide)
  absurd rfl (h.1 : 1125≠1*6^2+33^2)
private theorem exists_1126 (hpos : 0<1126) (h4 : ¬4∣1126) (hc : (∀ u v : ℕ, 0<u → 1126≠u^2+v^2 ∧ 1126≠2*u^2+v^2 ∧ 1126≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1126 w x y z :=
  have h := hc 15 26 (by decide)
  absurd rfl (h.2.1 : 1126≠2*15^2+26^2)
private theorem exists_1127 (hpos : 0<1127) (h4 : ¬4∣1127) (hc : (∀ u v : ℕ, 0<u → 1127≠u^2+v^2 ∧ 1127≠2*u^2+v^2 ∧ 1127≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1127 w x y z :=
  ⟨2, 13, 27, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3709, by norm_num⟩⟩⟩
private theorem exists_1128 (hpos : 0<1128) (h4 : ¬4∣1128) (hc : (∀ u v : ℕ, 0<u → 1128≠u^2+v^2 ∧ 1128≠2*u^2+v^2 ∧ 1128≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1128 w x y z :=
  absurd (by decide) h4
private theorem exists_1129 (hpos : 0<1129) (h4 : ¬4∣1129) (hc : (∀ u v : ℕ, 0<u → 1129≠u^2+v^2 ∧ 1129≠2*u^2+v^2 ∧ 1129≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1129 w x y z :=
  have h := hc 12 29 (by decide)
  absurd rfl (h.2.1 : 1129≠2*12^2+29^2)
private theorem exists_1130 (hpos : 0<1130) (h4 : ¬4∣1130) (hc : (∀ u v : ℕ, 0<u → 1130≠u^2+v^2 ∧ 1130≠2*u^2+v^2 ∧ 1130≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1130 w x y z :=
  have h := hc 13 31 (by decide)
  absurd rfl (h.1 : 1130≠1*13^2+31^2)
private theorem exists_1131 (hpos : 0<1131) (h4 : ¬4∣1131) (hc : (∀ u v : ℕ, 0<u → 1131≠u^2+v^2 ∧ 1131≠2*u^2+v^2 ∧ 1131≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1131 w x y z :=
  ⟨11, 12, 29, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1538, by norm_num⟩⟩⟩
private theorem exists_1132 (hpos : 0<1132) (h4 : ¬4∣1132) (hc : (∀ u v : ℕ, 0<u → 1132≠u^2+v^2 ∧ 1132≠2*u^2+v^2 ∧ 1132≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1132 w x y z :=
  absurd (by decide) h4
private theorem exists_1133 (hpos : 0<1133) (h4 : ¬4∣1133) (hc : (∀ u v : ℕ, 0<u → 1133≠u^2+v^2 ∧ 1133≠2*u^2+v^2 ∧ 1133≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1133 w x y z :=
  ⟨2, 27, 16, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1974, by norm_num⟩⟩⟩
private theorem exists_1134 (hpos : 0<1134) (h4 : ¬4∣1134) (hc : (∀ u v : ℕ, 0<u → 1134≠u^2+v^2 ∧ 1134≠2*u^2+v^2 ∧ 1134≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1134 w x y z :=
  have h := hc 3 33 (by decide)
  absurd rfl (h.2.2 : 1134≠5*3^2+33^2)
private theorem exists_1135 (hpos : 0<1135) (h4 : ¬4∣1135) (hc : (∀ u v : ℕ, 0<u → 1135≠u^2+v^2 ∧ 1135≠2*u^2+v^2 ∧ 1135≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1135 w x y z :=
  ⟨1, 23, 22, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2443, by norm_num⟩⟩⟩
private theorem exists_1136 (hpos : 0<1136) (h4 : ¬4∣1136) (hc : (∀ u v : ℕ, 0<u → 1136≠u^2+v^2 ∧ 1136≠2*u^2+v^2 ∧ 1136≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1136 w x y z :=
  absurd (by decide) h4
private theorem exists_1137 (hpos : 0<1137) (h4 : ¬4∣1137) (hc : (∀ u v : ℕ, 0<u → 1137≠u^2+v^2 ∧ 1137≠2*u^2+v^2 ∧ 1137≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1137 w x y z :=
  have h := hc 16 25 (by decide)
  absurd rfl (h.2.1 : 1137≠2*16^2+25^2)
private theorem exists_1138 (hpos : 0<1138) (h4 : ¬4∣1138) (hc : (∀ u v : ℕ, 0<u → 1138≠u^2+v^2 ∧ 1138≠2*u^2+v^2 ∧ 1138≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1138 w x y z :=
  have h := hc 7 33 (by decide)
  absurd rfl (h.1 : 1138≠1*7^2+33^2)
private theorem exists_1139 (hpos : 0<1139) (h4 : ¬4∣1139) (hc : (∀ u v : ℕ, 0<u → 1139≠u^2+v^2 ∧ 1139≠2*u^2+v^2 ∧ 1139≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1139 w x y z :=
  have h := hc 5 33 (by decide)
  absurd rfl (h.2.1 : 1139≠2*5^2+33^2)
private theorem exists_1140 (hpos : 0<1140) (h4 : ¬4∣1140) (hc : (∀ u v : ℕ, 0<u → 1140≠u^2+v^2 ∧ 1140≠2*u^2+v^2 ∧ 1140≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1140 w x y z :=
  absurd (by decide) h4
private theorem exists_1141 (hpos : 0<1141) (h4 : ¬4∣1141) (hc : (∀ u v : ℕ, 0<u → 1141≠u^2+v^2 ∧ 1141≠2*u^2+v^2 ∧ 1141≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1141 w x y z :=
  have h := hc 6 31 (by decide)
  absurd rfl (h.2.2 : 1141≠5*6^2+31^2)
private theorem exists_1142 (hpos : 0<1142) (h4 : ¬4∣1142) (hc : (∀ u v : ℕ, 0<u → 1142≠u^2+v^2 ∧ 1142≠2*u^2+v^2 ∧ 1142≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1142 w x y z :=
  have h := hc 11 30 (by decide)
  absurd rfl (h.2.1 : 1142≠2*11^2+30^2)
private theorem exists_1143 (hpos : 0<1143) (h4 : ¬4∣1143) (hc : (∀ u v : ℕ, 0<u → 1143≠u^2+v^2 ∧ 1143≠2*u^2+v^2 ∧ 1143≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1143 w x y z :=
  ⟨2, 25, 17, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2475, by norm_num⟩⟩⟩
private theorem exists_1144 (hpos : 0<1144) (h4 : ¬4∣1144) (hc : (∀ u v : ℕ, 0<u → 1144≠u^2+v^2 ∧ 1144≠2*u^2+v^2 ∧ 1144≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1144 w x y z :=
  absurd (by decide) h4
private theorem exists_1145 (hpos : 0<1145) (h4 : ¬4∣1145) (hc : (∀ u v : ℕ, 0<u → 1145≠u^2+v^2 ∧ 1145≠2*u^2+v^2 ∧ 1145≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1145 w x y z :=
  have h := hc 7 30 (by decide)
  absurd rfl (h.2.2 : 1145≠5*7^2+30^2)
private theorem exists_1146 (hpos : 0<1146) (h4 : ¬4∣1146) (hc : (∀ u v : ℕ, 0<u → 1146≠u^2+v^2 ∧ 1146≠2*u^2+v^2 ∧ 1146≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1146 w x y z :=
  ⟨1, 0, 19, 28, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4760, by norm_num⟩⟩⟩
private theorem exists_1147 (hpos : 0<1147) (h4 : ¬4∣1147) (hc : (∀ u v : ℕ, 0<u → 1147≠u^2+v^2 ∧ 1147≠2*u^2+v^2 ∧ 1147≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1147 w x y z :=
  ⟨1, 28, 1, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨202, by norm_num⟩⟩⟩
private theorem exists_1148 (hpos : 0<1148) (h4 : ¬4∣1148) (hc : (∀ u v : ℕ, 0<u → 1148≠u^2+v^2 ∧ 1148≠2*u^2+v^2 ∧ 1148≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1148 w x y z :=
  absurd (by decide) h4
private theorem exists_1149 (hpos : 0<1149) (h4 : ¬4∣1149) (hc : (∀ u v : ℕ, 0<u → 1149≠u^2+v^2 ∧ 1149≠2*u^2+v^2 ∧ 1149≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1149 w x y z :=
  have h := hc 5 32 (by decide)
  absurd rfl (h.2.2 : 1149≠5*5^2+32^2)
private theorem exists_1150 (hpos : 0<1150) (h4 : ¬4∣1150) (hc : (∀ u v : ℕ, 0<u → 1150≠u^2+v^2 ∧ 1150≠2*u^2+v^2 ∧ 1150≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1150 w x y z :=
  have h := hc 15 5 (by decide)
  absurd rfl (h.2.2 : 1150≠5*15^2+5^2)
private theorem exists_1151 (hpos : 0<1151) (h4 : ¬4∣1151) (hc : (∀ u v : ℕ, 0<u → 1151≠u^2+v^2 ∧ 1151≠2*u^2+v^2 ∧ 1151≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1151 w x y z :=
  ⟨14, 27, 1, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1023, by norm_num⟩⟩⟩
private theorem exists_1152 (hpos : 0<1152) (h4 : ¬4∣1152) (hc : (∀ u v : ℕ, 0<u → 1152≠u^2+v^2 ∧ 1152≠2*u^2+v^2 ∧ 1152≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1152 w x y z :=
  absurd (by decide) h4
private theorem exists_1153 (hpos : 0<1153) (h4 : ¬4∣1153) (hc : (∀ u v : ℕ, 0<u → 1153≠u^2+v^2 ∧ 1153≠2*u^2+v^2 ∧ 1153≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1153 w x y z :=
  have h := hc 8 33 (by decide)
  absurd rfl (h.1 : 1153≠1*8^2+33^2)
private theorem exists_1154 (hpos : 0<1154) (h4 : ¬4∣1154) (hc : (∀ u v : ℕ, 0<u → 1154≠u^2+v^2 ∧ 1154≠2*u^2+v^2 ∧ 1154≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1154 w x y z :=
  have h := hc 17 24 (by decide)
  absurd rfl (h.2.1 : 1154≠2*17^2+24^2)
private theorem exists_1155 (hpos : 0<1155) (h4 : ¬4∣1155) (hc : (∀ u v : ℕ, 0<u → 1155≠u^2+v^2 ∧ 1155≠2*u^2+v^2 ∧ 1155≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1155 w x y z :=
  ⟨3, 32, 1, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨214, by norm_num⟩⟩⟩
private theorem exists_1156 (hpos : 0<1156) (h4 : ¬4∣1156) (hc : (∀ u v : ℕ, 0<u → 1156≠u^2+v^2 ∧ 1156≠2*u^2+v^2 ∧ 1156≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1156 w x y z :=
  absurd (by decide) h4
private theorem exists_1157 (hpos : 0<1157) (h4 : ¬4∣1157) (hc : (∀ u v : ℕ, 0<u → 1157≠u^2+v^2 ∧ 1157≠2*u^2+v^2 ∧ 1157≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1157 w x y z :=
  have h := hc 1 34 (by decide)
  absurd rfl (h.1 : 1157≠1*1^2+34^2)
private theorem exists_1158 (hpos : 0<1158) (h4 : ¬4∣1158) (hc : (∀ u v : ℕ, 0<u → 1158≠u^2+v^2 ∧ 1158≠2*u^2+v^2 ∧ 1158≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1158 w x y z :=
  have h := hc 1 34 (by decide)
  absurd rfl (h.2.1 : 1158≠2*1^2+34^2)
private theorem exists_1159 (hpos : 0<1159) (h4 : ¬4∣1159) (hc : (∀ u v : ℕ, 0<u → 1159≠u^2+v^2 ∧ 1159≠2*u^2+v^2 ∧ 1159≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1159 w x y z :=
  ⟨1, 31, 14, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨979, by norm_num⟩⟩⟩
private theorem exists_1160 (hpos : 0<1160) (h4 : ¬4∣1160) (hc : (∀ u v : ℕ, 0<u → 1160≠u^2+v^2 ∧ 1160≠2*u^2+v^2 ∧ 1160≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1160 w x y z :=
  absurd (by decide) h4
private theorem exists_1161 (hpos : 0<1161) (h4 : ¬4∣1161) (hc : (∀ u v : ℕ, 0<u → 1161≠u^2+v^2 ∧ 1161≠2*u^2+v^2 ∧ 1161≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1161 w x y z :=
  have h := hc 1 34 (by decide)
  absurd rfl (h.2.2 : 1161≠5*1^2+34^2)
private theorem exists_1162 (hpos : 0<1162) (h4 : ¬4∣1162) (hc : (∀ u v : ℕ, 0<u → 1162≠u^2+v^2 ∧ 1162≠2*u^2+v^2 ∧ 1162≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1162 w x y z :=
  ⟨6, 6, 33, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨534, by norm_num⟩⟩⟩
private theorem exists_1163 (hpos : 0<1163) (h4 : ¬4∣1163) (hc : (∀ u v : ℕ, 0<u → 1163≠u^2+v^2 ∧ 1163≠2*u^2+v^2 ∧ 1163≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1163 w x y z :=
  have h := hc 19 21 (by decide)
  absurd rfl (h.2.1 : 1163≠2*19^2+21^2)
private theorem exists_1164 (hpos : 0<1164) (h4 : ¬4∣1164) (hc : (∀ u v : ℕ, 0<u → 1164≠u^2+v^2 ∧ 1164≠2*u^2+v^2 ∧ 1164≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1164 w x y z :=
  absurd (by decide) h4
private theorem exists_1165 (hpos : 0<1165) (h4 : ¬4∣1165) (hc : (∀ u v : ℕ, 0<u → 1165≠u^2+v^2 ∧ 1165≠2*u^2+v^2 ∧ 1165≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1165 w x y z :=
  have h := hc 3 34 (by decide)
  absurd rfl (h.1 : 1165≠1*3^2+34^2)
private theorem exists_1166 (hpos : 0<1166) (h4 : ¬4∣1166) (hc : (∀ u v : ℕ, 0<u → 1166≠u^2+v^2 ∧ 1166≠2*u^2+v^2 ∧ 1166≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1166 w x y z :=
  ⟨5, 15, 4, 30, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1275, by norm_num⟩⟩⟩
private theorem exists_1167 (hpos : 0<1167) (h4 : ¬4∣1167) (hc : (∀ u v : ℕ, 0<u → 1167≠u^2+v^2 ∧ 1167≠2*u^2+v^2 ∧ 1167≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1167 w x y z :=
  ⟨3, 31, 14, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨983, by norm_num⟩⟩⟩
private theorem exists_1168 (hpos : 0<1168) (h4 : ¬4∣1168) (hc : (∀ u v : ℕ, 0<u → 1168≠u^2+v^2 ∧ 1168≠2*u^2+v^2 ∧ 1168≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1168 w x y z :=
  absurd (by decide) h4
private theorem exists_1169 (hpos : 0<1169) (h4 : ¬4∣1169) (hc : (∀ u v : ℕ, 0<u → 1169≠u^2+v^2 ∧ 1169≠2*u^2+v^2 ∧ 1169≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1169 w x y z :=
  have h := hc 4 33 (by decide)
  absurd rfl (h.2.2 : 1169≠5*4^2+33^2)
private theorem exists_1170 (hpos : 0<1170) (h4 : ¬4∣1170) (hc : (∀ u v : ℕ, 0<u → 1170≠u^2+v^2 ∧ 1170≠2*u^2+v^2 ∧ 1170≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1170 w x y z :=
  have h := hc 9 33 (by decide)
  absurd rfl (h.1 : 1170≠1*9^2+33^2)
private theorem exists_1171 (hpos : 0<1171) (h4 : ¬4∣1171) (hc : (∀ u v : ℕ, 0<u → 1171≠u^2+v^2 ∧ 1171≠2*u^2+v^2 ∧ 1171≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1171 w x y z :=
  have h := hc 21 17 (by decide)
  absurd rfl (h.2.1 : 1171≠2*21^2+17^2)
private theorem exists_1172 (hpos : 0<1172) (h4 : ¬4∣1172) (hc : (∀ u v : ℕ, 0<u → 1172≠u^2+v^2 ∧ 1172≠2*u^2+v^2 ∧ 1172≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1172 w x y z :=
  absurd (by decide) h4
private theorem exists_1173 (hpos : 0<1173) (h4 : ¬4∣1173) (hc : (∀ u v : ℕ, 0<u → 1173≠u^2+v^2 ∧ 1173≠2*u^2+v^2 ∧ 1173≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1173 w x y z :=
  ⟨1, 2, 12, 32, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3438, by norm_num⟩⟩⟩
private theorem exists_1174 (hpos : 0<1174) (h4 : ¬4∣1174) (hc : (∀ u v : ℕ, 0<u → 1174≠u^2+v^2 ∧ 1174≠2*u^2+v^2 ∧ 1174≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1174 w x y z :=
  have h := hc 3 34 (by decide)
  absurd rfl (h.2.1 : 1174≠2*3^2+34^2)
private theorem exists_1175 (hpos : 0<1175) (h4 : ¬4∣1175) (hc : (∀ u v : ℕ, 0<u → 1175≠u^2+v^2 ∧ 1175≠2*u^2+v^2 ∧ 1175≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1175 w x y z :=
  ⟨2, 21, 17, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3297, by norm_num⟩⟩⟩
private theorem exists_1176 (hpos : 0<1176) (h4 : ¬4∣1176) (hc : (∀ u v : ℕ, 0<u → 1176≠u^2+v^2 ∧ 1176≠2*u^2+v^2 ∧ 1176≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1176 w x y z :=
  absurd (by decide) h4
private theorem exists_1177 (hpos : 0<1177) (h4 : ¬4∣1177) (hc : (∀ u v : ℕ, 0<u → 1177≠u^2+v^2 ∧ 1177≠2*u^2+v^2 ∧ 1177≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1177 w x y z :=
  have h := hc 18 23 (by decide)
  absurd rfl (h.2.1 : 1177≠2*18^2+23^2)
private theorem exists_1178 (hpos : 0<1178) (h4 : ¬4∣1178) (hc : (∀ u v : ℕ, 0<u → 1178≠u^2+v^2 ∧ 1178≠2*u^2+v^2 ∧ 1178≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1178 w x y z :=
  ⟨1, 32, 3, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨392, by norm_num⟩⟩⟩
private theorem exists_1179 (hpos : 0<1179) (h4 : ¬4∣1179) (hc : (∀ u v : ℕ, 0<u → 1179≠u^2+v^2 ∧ 1179≠2*u^2+v^2 ∧ 1179≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1179 w x y z :=
  have h := hc 13 29 (by decide)
  absurd rfl (h.2.1 : 1179≠2*13^2+29^2)
private theorem exists_1180 (hpos : 0<1180) (h4 : ¬4∣1180) (hc : (∀ u v : ℕ, 0<u → 1180≠u^2+v^2 ∧ 1180≠2*u^2+v^2 ∧ 1180≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1180 w x y z :=
  absurd (by decide) h4
private theorem exists_1181 (hpos : 0<1181) (h4 : ¬4∣1181) (hc : (∀ u v : ℕ, 0<u → 1181≠u^2+v^2 ∧ 1181≠2*u^2+v^2 ∧ 1181≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1181 w x y z :=
  have h := hc 5 34 (by decide)
  absurd rfl (h.1 : 1181≠1*5^2+34^2)
private theorem exists_1182 (hpos : 0<1182) (h4 : ¬4∣1182) (hc : (∀ u v : ℕ, 0<u → 1182≠u^2+v^2 ∧ 1182≠2*u^2+v^2 ∧ 1182≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1182 w x y z :=
  ⟨4, 18, 29, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1198, by norm_num⟩⟩⟩
private theorem exists_1183 (hpos : 0<1183) (h4 : ¬4∣1183) (hc : (∀ u v : ℕ, 0<u → 1183≠u^2+v^2 ∧ 1183≠2*u^2+v^2 ∧ 1183≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1183 w x y z :=
  ⟨3, 25, 18, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2625, by norm_num⟩⟩⟩
private theorem exists_1184 (hpos : 0<1184) (h4 : ¬4∣1184) (hc : (∀ u v : ℕ, 0<u → 1184≠u^2+v^2 ∧ 1184≠2*u^2+v^2 ∧ 1184≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1184 w x y z :=
  absurd (by decide) h4
private theorem exists_1185 (hpos : 0<1185) (h4 : ¬4∣1185) (hc : (∀ u v : ℕ, 0<u → 1185≠u^2+v^2 ∧ 1185≠2*u^2+v^2 ∧ 1185≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1185 w x y z :=
  ⟨2, 12, 29, 14, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3716, by norm_num⟩⟩⟩
private theorem exists_1186 (hpos : 0<1186) (h4 : ¬4∣1186) (hc : (∀ u v : ℕ, 0<u → 1186≠u^2+v^2 ∧ 1186≠2*u^2+v^2 ∧ 1186≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1186 w x y z :=
  have h := hc 9 32 (by decide)
  absurd rfl (h.2.1 : 1186≠2*9^2+32^2)
private theorem exists_1187 (hpos : 0<1187) (h4 : ¬4∣1187) (hc : (∀ u v : ℕ, 0<u → 1187≠u^2+v^2 ∧ 1187≠2*u^2+v^2 ∧ 1187≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1187 w x y z :=
  have h := hc 7 33 (by decide)
  absurd rfl (h.2.1 : 1187≠2*7^2+33^2)
private theorem exists_1188 (hpos : 0<1188) (h4 : ¬4∣1188) (hc : (∀ u v : ℕ, 0<u → 1188≠u^2+v^2 ∧ 1188≠2*u^2+v^2 ∧ 1188≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1188 w x y z :=
  absurd (by decide) h4
private theorem exists_1189 (hpos : 0<1189) (h4 : ¬4∣1189) (hc : (∀ u v : ℕ, 0<u → 1189≠u^2+v^2 ∧ 1189≠2*u^2+v^2 ∧ 1189≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1189 w x y z :=
  have h := hc 9 28 (by decide)
  absurd rfl (h.2.2 : 1189≠5*9^2+28^2)
private theorem exists_1190 (hpos : 0<1190) (h4 : ¬4∣1190) (hc : (∀ u v : ℕ, 0<u → 1190≠u^2+v^2 ∧ 1190≠2*u^2+v^2 ∧ 1190≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1190 w x y z :=
  ⟨2, 9, 31, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3387, by norm_num⟩⟩⟩
private theorem exists_1191 (hpos : 0<1191) (h4 : ¬4∣1191) (hc : (∀ u v : ℕ, 0<u → 1191≠u^2+v^2 ∧ 1191≠2*u^2+v^2 ∧ 1191≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1191 w x y z :=
  ⟨6, 5, 29, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨4445, by norm_num⟩⟩⟩
private theorem exists_1192 (hpos : 0<1192) (h4 : ¬4∣1192) (hc : (∀ u v : ℕ, 0<u → 1192≠u^2+v^2 ∧ 1192≠2*u^2+v^2 ∧ 1192≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1192 w x y z :=
  absurd (by decide) h4
private theorem exists_1193 (hpos : 0<1193) (h4 : ¬4∣1193) (hc : (∀ u v : ℕ, 0<u → 1193≠u^2+v^2 ∧ 1193≠2*u^2+v^2 ∧ 1193≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1193 w x y z :=
  have h := hc 13 32 (by decide)
  absurd rfl (h.1 : 1193≠1*13^2+32^2)
private theorem exists_1194 (hpos : 0<1194) (h4 : ¬4∣1194) (hc : (∀ u v : ℕ, 0<u → 1194≠u^2+v^2 ∧ 1194≠2*u^2+v^2 ∧ 1194≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1194 w x y z :=
  ⟨1, 32, 5, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨648, by norm_num⟩⟩⟩
private theorem exists_1195 (hpos : 0<1195) (h4 : ¬4∣1195) (hc : (∀ u v : ℕ, 0<u → 1195≠u^2+v^2 ∧ 1195≠2*u^2+v^2 ∧ 1195≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1195 w x y z :=
  ⟨1, 32, 13, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨938, by norm_num⟩⟩⟩
private theorem exists_1196 (hpos : 0<1196) (h4 : ¬4∣1196) (hc : (∀ u v : ℕ, 0<u → 1196≠u^2+v^2 ∧ 1196≠2*u^2+v^2 ∧ 1196≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1196 w x y z :=
  absurd (by decide) h4
private theorem exists_1197 (hpos : 0<1197) (h4 : ¬4∣1197) (hc : (∀ u v : ℕ, 0<u → 1197≠u^2+v^2 ∧ 1197≠2*u^2+v^2 ∧ 1197≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1197 w x y z :=
  ⟨2, 20, 8, 27, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1980, by norm_num⟩⟩⟩
private theorem exists_1198 (hpos : 0<1198) (h4 : ¬4∣1198) (hc : (∀ u v : ℕ, 0<u → 1198≠u^2+v^2 ∧ 1198≠2*u^2+v^2 ∧ 1198≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1198 w x y z :=
  ⟨3, 33, 8, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨741, by norm_num⟩⟩⟩
private theorem exists_1199 (hpos : 0<1199) (h4 : ¬4∣1199) (hc : (∀ u v : ℕ, 0<u → 1199≠u^2+v^2 ∧ 1199≠2*u^2+v^2 ∧ 1199≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1199 w x y z :=
  ⟨2, 31, 15, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1117, by norm_num⟩⟩⟩
private theorem exists_1200 (hpos : 0<1200) (h4 : ¬4∣1200) (hc : (∀ u v : ℕ, 0<u → 1200≠u^2+v^2 ∧ 1200≠2*u^2+v^2 ∧ 1200≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 1200 w x y z :=
  absurd (by decide) h4

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_1051 h0 h1 h2
  · exact exists_1052 h0 h1 h2
  · exact exists_1053 h0 h1 h2
  · exact exists_1054 h0 h1 h2
  · exact exists_1055 h0 h1 h2
  · exact exists_1056 h0 h1 h2
  · exact exists_1057 h0 h1 h2
  · exact exists_1058 h0 h1 h2
  · exact exists_1059 h0 h1 h2
  · exact exists_1060 h0 h1 h2
  · exact exists_1061 h0 h1 h2
  · exact exists_1062 h0 h1 h2
  · exact exists_1063 h0 h1 h2
  · exact exists_1064 h0 h1 h2
  · exact exists_1065 h0 h1 h2
  · exact exists_1066 h0 h1 h2
  · exact exists_1067 h0 h1 h2
  · exact exists_1068 h0 h1 h2
  · exact exists_1069 h0 h1 h2
  · exact exists_1070 h0 h1 h2
  · exact exists_1071 h0 h1 h2
  · exact exists_1072 h0 h1 h2
  · exact exists_1073 h0 h1 h2
  · exact exists_1074 h0 h1 h2
  · exact exists_1075 h0 h1 h2
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_1076 h0 h1 h2
  · exact exists_1077 h0 h1 h2
  · exact exists_1078 h0 h1 h2
  · exact exists_1079 h0 h1 h2
  · exact exists_1080 h0 h1 h2
  · exact exists_1081 h0 h1 h2
  · exact exists_1082 h0 h1 h2
  · exact exists_1083 h0 h1 h2
  · exact exists_1084 h0 h1 h2
  · exact exists_1085 h0 h1 h2
  · exact exists_1086 h0 h1 h2
  · exact exists_1087 h0 h1 h2
  · exact exists_1088 h0 h1 h2
  · exact exists_1089 h0 h1 h2
  · exact exists_1090 h0 h1 h2
  · exact exists_1091 h0 h1 h2
  · exact exists_1092 h0 h1 h2
  · exact exists_1093 h0 h1 h2
  · exact exists_1094 h0 h1 h2
  · exact exists_1095 h0 h1 h2
  · exact exists_1096 h0 h1 h2
  · exact exists_1097 h0 h1 h2
  · exact exists_1098 h0 h1 h2
  · exact exists_1099 h0 h1 h2
  · exact exists_1100 h0 h1 h2
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_1101 h0 h1 h2
  · exact exists_1102 h0 h1 h2
  · exact exists_1103 h0 h1 h2
  · exact exists_1104 h0 h1 h2
  · exact exists_1105 h0 h1 h2
  · exact exists_1106 h0 h1 h2
  · exact exists_1107 h0 h1 h2
  · exact exists_1108 h0 h1 h2
  · exact exists_1109 h0 h1 h2
  · exact exists_1110 h0 h1 h2
  · exact exists_1111 h0 h1 h2
  · exact exists_1112 h0 h1 h2
  · exact exists_1113 h0 h1 h2
  · exact exists_1114 h0 h1 h2
  · exact exists_1115 h0 h1 h2
  · exact exists_1116 h0 h1 h2
  · exact exists_1117 h0 h1 h2
  · exact exists_1118 h0 h1 h2
  · exact exists_1119 h0 h1 h2
  · exact exists_1120 h0 h1 h2
  · exact exists_1121 h0 h1 h2
  · exact exists_1122 h0 h1 h2
  · exact exists_1123 h0 h1 h2
  · exact exists_1124 h0 h1 h2
  · exact exists_1125 h0 h1 h2
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_1126 h0 h1 h2
  · exact exists_1127 h0 h1 h2
  · exact exists_1128 h0 h1 h2
  · exact exists_1129 h0 h1 h2
  · exact exists_1130 h0 h1 h2
  · exact exists_1131 h0 h1 h2
  · exact exists_1132 h0 h1 h2
  · exact exists_1133 h0 h1 h2
  · exact exists_1134 h0 h1 h2
  · exact exists_1135 h0 h1 h2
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0 h1 h2
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0 h1 h2
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0 h1 h2
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0 h1 h2
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0 h1 h2
  exact block_1176_1200 n h1176 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 1200 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
