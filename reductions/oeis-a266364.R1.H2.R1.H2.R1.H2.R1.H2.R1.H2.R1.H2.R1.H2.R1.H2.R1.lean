import OMAReductions.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 (hpos : 0 < 1051) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1051)) (h69984 : 1051 % 69984 ≠ 0) (h8 : 1051 % 8 ≠ 0) (h26 : 1051 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1051:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hpos : 0 < 1052) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1052)) (h69984 : 1052 % 69984 ≠ 0) (h8 : 1052 % 8 ≠ 0) (h26 : 1052 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1052:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨114, 22, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hpos : 0 < 1053) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1053)) (h69984 : 1053 % 69984 ≠ 0) (h8 : 1053 % 8 ≠ 0) (h26 : 1053 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1053:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (hpos : 0 < 1054) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1054)) (h69984 : 1054 % 69984 ≠ 0) (h8 : 1054 % 8 ≠ 0) (h26 : 1054 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1054:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (hpos : 0 < 1055) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1055)) (h69984 : 1055 % 69984 ≠ 0) (h8 : 1055 % 8 ≠ 0) (h26 : 1055 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1055:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hpos : 0 < 1056) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1056)) (h69984 : 1056 % 69984 ≠ 0) (h8 : 1056 % 8 ≠ 0) (h26 : 1056 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1056:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1057 (hpos : 0 < 1057) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1057)) (h69984 : 1057 % 69984 ≠ 0) (h8 : 1057 % 8 ≠ 0) (h26 : 1057 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1057:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hpos : 0 < 1058) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1058)) (h69984 : 1058 % 69984 ≠ 0) (h8 : 1058 % 8 ≠ 0) (h26 : 1058 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1058:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hpos : 0 < 1059) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1059)) (h69984 : 1059 % 69984 ≠ 0) (h8 : 1059 % 8 ≠ 0) (h26 : 1059 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1059:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨122, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (hpos : 0 < 1060) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1060)) (h69984 : 1060 % 69984 ≠ 0) (h8 : 1060 % 8 ≠ 0) (h26 : 1060 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1060:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨199, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (hpos : 0 < 1061) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1061)) (h69984 : 1061 % 69984 ≠ 0) (h8 : 1061 % 8 ≠ 0) (h26 : 1061 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1061:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1062 (hpos : 0 < 1062) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1062)) (h69984 : 1062 % 69984 ≠ 0) (h8 : 1062 % 8 ≠ 0) (h26 : 1062 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1062:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨102, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (hpos : 0 < 1063) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1063)) (h69984 : 1063 % 69984 ≠ 0) (h8 : 1063 % 8 ≠ 0) (h26 : 1063 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1063:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hpos : 0 < 1064) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1064)) (h69984 : 1064 % 69984 ≠ 0) (h8 : 1064 % 8 ≠ 0) (h26 : 1064 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1064:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1065 (hpos : 0 < 1065) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1065)) (h69984 : 1065 % 69984 ≠ 0) (h8 : 1065 % 8 ≠ 0) (h26 : 1065 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1065:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (hpos : 0 < 1066) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1066)) (h69984 : 1066 % 69984 ≠ 0) (h8 : 1066 % 8 ≠ 0) (h26 : 1066 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1066:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨856, 29, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hpos : 0 < 1067) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1067)) (h69984 : 1067 % 69984 ≠ 0) (h8 : 1067 % 8 ≠ 0) (h26 : 1067 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1067:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hpos : 0 < 1068) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1068)) (h69984 : 1068 % 69984 ≠ 0) (h8 : 1068 % 8 ≠ 0) (h26 : 1068 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1068:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hpos : 0 < 1069) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1069)) (h69984 : 1069 % 69984 ≠ 0) (h8 : 1069 % 8 ≠ 0) (h26 : 1069 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1069:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hpos : 0 < 1070) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1070)) (h69984 : 1070 % 69984 ≠ 0) (h8 : 1070 % 8 ≠ 0) (h26 : 1070 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1070:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨112, 17, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hpos : 0 < 1071) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1071)) (h69984 : 1071 % 69984 ≠ 0) (h8 : 1071 % 8 ≠ 0) (h26 : 1071 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1071:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨152, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (hpos : 0 < 1072) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1072)) (h69984 : 1072 % 69984 ≠ 0) (h8 : 1072 % 8 ≠ 0) (h26 : 1072 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1072:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1073 (hpos : 0 < 1073) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1073)) (h69984 : 1073 % 69984 ≠ 0) (h8 : 1073 % 8 ≠ 0) (h26 : 1073 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1073:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨263, 40, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hpos : 0 < 1074) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1074)) (h69984 : 1074 % 69984 ≠ 0) (h8 : 1074 % 8 ≠ 0) (h26 : 1074 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1074:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (hpos : 0 < 1075) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1075)) (h69984 : 1075 % 69984 ≠ 0) (h8 : 1075 % 8 ≠ 0) (h26 : 1075 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1075:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (hpos : 0 < 1076) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1076)) (h69984 : 1076 % 69984 ≠ 0) (h8 : 1076 % 8 ≠ 0) (h26 : 1076 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1076:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hpos : 0 < 1077) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1077)) (h69984 : 1077 % 69984 ≠ 0) (h8 : 1077 % 8 ≠ 0) (h26 : 1077 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1077:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨796, 67, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hpos : 0 < 1078) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1078)) (h69984 : 1078 % 69984 ≠ 0) (h8 : 1078 % 8 ≠ 0) (h26 : 1078 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1078:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hpos : 0 < 1079) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1079)) (h69984 : 1079 % 69984 ≠ 0) (h8 : 1079 % 8 ≠ 0) (h26 : 1079 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1079:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (hpos : 0 < 1080) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1080)) (h69984 : 1080 % 69984 ≠ 0) (h8 : 1080 % 8 ≠ 0) (h26 : 1080 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1080:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1081 (hpos : 0 < 1081) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1081)) (h69984 : 1081 % 69984 ≠ 0) (h8 : 1081 % 8 ≠ 0) (h26 : 1081 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1081:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hpos : 0 < 1082) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1082)) (h69984 : 1082 % 69984 ≠ 0) (h8 : 1082 % 8 ≠ 0) (h26 : 1082 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1082:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hpos : 0 < 1083) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1083)) (h69984 : 1083 % 69984 ≠ 0) (h8 : 1083 % 8 ≠ 0) (h26 : 1083 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1083:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨238, 30, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (hpos : 0 < 1084) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1084)) (h69984 : 1084 % 69984 ≠ 0) (h8 : 1084 % 8 ≠ 0) (h26 : 1084 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1084:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (hpos : 0 < 1085) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1085)) (h69984 : 1085 % 69984 ≠ 0) (h8 : 1085 % 8 ≠ 0) (h26 : 1085 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1085:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hpos : 0 < 1086) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1086)) (h69984 : 1086 % 69984 ≠ 0) (h8 : 1086 % 8 ≠ 0) (h26 : 1086 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1086:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (hpos : 0 < 1087) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1087)) (h69984 : 1087 % 69984 ≠ 0) (h8 : 1087 % 8 ≠ 0) (h26 : 1087 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1087:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1088 (hpos : 0 < 1088) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1088)) (h69984 : 1088 % 69984 ≠ 0) (h8 : 1088 % 8 ≠ 0) (h26 : 1088 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1088:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1089 (hpos : 0 < 1089) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1089)) (h69984 : 1089 % 69984 ≠ 0) (h8 : 1089 % 8 ≠ 0) (h26 : 1089 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1089:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨51, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hpos : 0 < 1090) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1090)) (h69984 : 1090 % 69984 ≠ 0) (h8 : 1090 % 8 ≠ 0) (h26 : 1090 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1090:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hpos : 0 < 1091) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1091)) (h69984 : 1091 % 69984 ≠ 0) (h8 : 1091 % 8 ≠ 0) (h26 : 1091 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1091:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hpos : 0 < 1092) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1092)) (h69984 : 1092 % 69984 ≠ 0) (h8 : 1092 % 8 ≠ 0) (h26 : 1092 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1092:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨103, 21, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (hpos : 0 < 1093) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1093)) (h69984 : 1093 % 69984 ≠ 0) (h8 : 1093 % 8 ≠ 0) (h26 : 1093 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1093:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨285, 43, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hpos : 0 < 1094) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1094)) (h69984 : 1094 % 69984 ≠ 0) (h8 : 1094 % 8 ≠ 0) (h26 : 1094 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1094:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (hpos : 0 < 1095) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1095)) (h69984 : 1095 % 69984 ≠ 0) (h8 : 1095 % 8 ≠ 0) (h26 : 1095 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1095:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (hpos : 0 < 1096) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1096)) (h69984 : 1096 % 69984 ≠ 0) (h8 : 1096 % 8 ≠ 0) (h26 : 1096 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1096:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1097 (hpos : 0 < 1097) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1097)) (h69984 : 1097 % 69984 ≠ 0) (h8 : 1097 % 8 ≠ 0) (h26 : 1097 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1097:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hpos : 0 < 1098) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1098)) (h69984 : 1098 % 69984 ≠ 0) (h8 : 1098 % 8 ≠ 0) (h26 : 1098 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1098:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨67, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hpos : 0 < 1099) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1099)) (h69984 : 1099 % 69984 ≠ 0) (h8 : 1099 % 8 ≠ 0) (h26 : 1099 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1099:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hpos : 0 < 1100) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1100)) (h69984 : 1100 % 69984 ≠ 0) (h8 : 1100 % 8 ≠ 0) (h26 : 1100 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1100:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (hpos : 0 < 1101) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1101)) (h69984 : 1101 % 69984 ≠ 0) (h8 : 1101 % 8 ≠ 0) (h26 : 1101 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1101:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨254, 39, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (hpos : 0 < 1102) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1102)) (h69984 : 1102 % 69984 ≠ 0) (h8 : 1102 % 8 ≠ 0) (h26 : 1102 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1102:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨345, 43, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hpos : 0 < 1103) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1103)) (h69984 : 1103 % 69984 ≠ 0) (h8 : 1103 % 8 ≠ 0) (h26 : 1103 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1103:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨86, 13, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hpos : 0 < 1104) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1104)) (h69984 : 1104 % 69984 ≠ 0) (h8 : 1104 % 8 ≠ 0) (h26 : 1104 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1104:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1105 (hpos : 0 < 1105) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1105)) (h69984 : 1105 % 69984 ≠ 0) (h8 : 1105 % 8 ≠ 0) (h26 : 1105 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1105:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hpos : 0 < 1106) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1106)) (h69984 : 1106 % 69984 ≠ 0) (h8 : 1106 % 8 ≠ 0) (h26 : 1106 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1106:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨107, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hpos : 0 < 1107) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1107)) (h69984 : 1107 % 69984 ≠ 0) (h8 : 1107 % 8 ≠ 0) (h26 : 1107 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1107:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hpos : 0 < 1108) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1108)) (h69984 : 1108 % 69984 ≠ 0) (h8 : 1108 % 8 ≠ 0) (h26 : 1108 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1108:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hpos : 0 < 1109) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1109)) (h69984 : 1109 % 69984 ≠ 0) (h8 : 1109 % 8 ≠ 0) (h26 : 1109 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1109:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨369, 51, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hpos : 0 < 1110) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1110)) (h69984 : 1110 % 69984 ≠ 0) (h8 : 1110 % 8 ≠ 0) (h26 : 1110 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1110:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨126, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (hpos : 0 < 1111) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1111)) (h69984 : 1111 % 69984 ≠ 0) (h8 : 1111 % 8 ≠ 0) (h26 : 1111 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1111:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (hpos : 0 < 1112) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1112)) (h69984 : 1112 % 69984 ≠ 0) (h8 : 1112 % 8 ≠ 0) (h26 : 1112 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1112:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1113 (hpos : 0 < 1113) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1113)) (h69984 : 1113 % 69984 ≠ 0) (h8 : 1113 % 8 ≠ 0) (h26 : 1113 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1113:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1114 (hpos : 0 < 1114) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1114)) (h69984 : 1114 % 69984 ≠ 0) (h8 : 1114 % 8 ≠ 0) (h26 : 1114 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1114:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨314, 41, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (hpos : 0 < 1115) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1115)) (h69984 : 1115 % 69984 ≠ 0) (h8 : 1115 % 8 ≠ 0) (h26 : 1115 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1115:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (hpos : 0 < 1116) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1116)) (h69984 : 1116 % 69984 ≠ 0) (h8 : 1116 % 8 ≠ 0) (h26 : 1116 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1116:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨246, 39, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (hpos : 0 < 1117) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1117)) (h69984 : 1117 % 69984 ≠ 0) (h8 : 1117 % 8 ≠ 0) (h26 : 1117 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1117:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hpos : 0 < 1118) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1118)) (h69984 : 1118 % 69984 ≠ 0) (h8 : 1118 % 8 ≠ 0) (h26 : 1118 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1118:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨134, 13, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hpos : 0 < 1119) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1119)) (h69984 : 1119 % 69984 ≠ 0) (h8 : 1119 % 8 ≠ 0) (h26 : 1119 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1119:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (hpos : 0 < 1120) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1120)) (h69984 : 1120 % 69984 ≠ 0) (h8 : 1120 % 8 ≠ 0) (h26 : 1120 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1120:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1121 (hpos : 0 < 1121) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1121)) (h69984 : 1121 % 69984 ≠ 0) (h8 : 1121 % 8 ≠ 0) (h26 : 1121 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1121:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨199, 4, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hpos : 0 < 1122) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1122)) (h69984 : 1122 % 69984 ≠ 0) (h8 : 1122 % 8 ≠ 0) (h26 : 1122 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1122:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨149, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hpos : 0 < 1123) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1123)) (h69984 : 1123 % 69984 ≠ 0) (h8 : 1123 % 8 ≠ 0) (h26 : 1123 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1123:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨247, 21, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hpos : 0 < 1124) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1124)) (h69984 : 1124 % 69984 ≠ 0) (h8 : 1124 % 8 ≠ 0) (h26 : 1124 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1124:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hpos : 0 < 1125) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1125)) (h69984 : 1125 % 69984 ≠ 0) (h8 : 1125 % 8 ≠ 0) (h26 : 1125 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1125:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨323, 27, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hpos : 0 < 1126) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1126)) (h69984 : 1126 % 69984 ≠ 0) (h8 : 1126 % 8 ≠ 0) (h26 : 1126 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1126:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hpos : 0 < 1127) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1127)) (h69984 : 1127 % 69984 ≠ 0) (h8 : 1127 % 8 ≠ 0) (h26 : 1127 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1127:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨102, 21, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hpos : 0 < 1128) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1128)) (h69984 : 1128 % 69984 ≠ 0) (h8 : 1128 % 8 ≠ 0) (h26 : 1128 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1128:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1129 (hpos : 0 < 1129) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1129)) (h69984 : 1129 % 69984 ≠ 0) (h8 : 1129 % 8 ≠ 0) (h26 : 1129 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1129:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨115, 20, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hpos : 0 < 1130) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1130)) (h69984 : 1130 % 69984 ≠ 0) (h8 : 1130 % 8 ≠ 0) (h26 : 1130 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1130:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨69, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (hpos : 0 < 1131) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1131)) (h69984 : 1131 % 69984 ≠ 0) (h8 : 1131 % 8 ≠ 0) (h26 : 1131 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1131:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (hpos : 0 < 1132) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1132)) (h69984 : 1132 % 69984 ≠ 0) (h8 : 1132 % 8 ≠ 0) (h26 : 1132 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1132:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hpos : 0 < 1133) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1133)) (h69984 : 1133 % 69984 ≠ 0) (h8 : 1133 % 8 ≠ 0) (h26 : 1133 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1133:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨95, 11, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hpos : 0 < 1134) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1134)) (h69984 : 1134 % 69984 ≠ 0) (h8 : 1134 % 8 ≠ 0) (h26 : 1134 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1134:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨81, 11, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (hpos : 0 < 1135) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1135)) (h69984 : 1135 % 69984 ≠ 0) (h8 : 1135 % 8 ≠ 0) (h26 : 1135 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1135:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨60, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hpos : 0 < 1136) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1136)) (h69984 : 1136 % 69984 ≠ 0) (h8 : 1136 % 8 ≠ 0) (h26 : 1136 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1136:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1137 (hpos : 0 < 1137) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1137)) (h69984 : 1137 % 69984 ≠ 0) (h8 : 1137 % 8 ≠ 0) (h26 : 1137 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1137:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hpos : 0 < 1138) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1138)) (h69984 : 1138 % 69984 ≠ 0) (h8 : 1138 % 8 ≠ 0) (h26 : 1138 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1138:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hpos : 0 < 1139) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1139)) (h69984 : 1139 % 69984 ≠ 0) (h8 : 1139 % 8 ≠ 0) (h26 : 1139 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1139:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1140 (hpos : 0 < 1140) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1140)) (h69984 : 1140 % 69984 ≠ 0) (h8 : 1140 % 8 ≠ 0) (h26 : 1140 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1140:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hpos : 0 < 1141) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1141)) (h69984 : 1141 % 69984 ≠ 0) (h8 : 1141 % 8 ≠ 0) (h26 : 1141 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1141:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨148, 3, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (hpos : 0 < 1142) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1142)) (h69984 : 1142 % 69984 ≠ 0) (h8 : 1142 % 8 ≠ 0) (h26 : 1142 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1142:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨102, 21, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hpos : 0 < 1143) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1143)) (h69984 : 1143 % 69984 ≠ 0) (h8 : 1143 % 8 ≠ 0) (h26 : 1143 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1143:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (hpos : 0 < 1144) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1144)) (h69984 : 1144 % 69984 ≠ 0) (h8 : 1144 % 8 ≠ 0) (h26 : 1144 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1144:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1145 (hpos : 0 < 1145) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1145)) (h69984 : 1145 % 69984 ≠ 0) (h8 : 1145 % 8 ≠ 0) (h26 : 1145 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1145:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (hpos : 0 < 1146) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1146)) (h69984 : 1146 % 69984 ≠ 0) (h8 : 1146 % 8 ≠ 0) (h26 : 1146 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1146:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (hpos : 0 < 1147) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1147)) (h69984 : 1147 % 69984 ≠ 0) (h8 : 1147 % 8 ≠ 0) (h26 : 1147 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1147:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hpos : 0 < 1148) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1148)) (h69984 : 1148 % 69984 ≠ 0) (h8 : 1148 % 8 ≠ 0) (h26 : 1148 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1148:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hpos : 0 < 1149) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1149)) (h69984 : 1149 % 69984 ≠ 0) (h8 : 1149 % 8 ≠ 0) (h26 : 1149 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1149:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2408, 139, 42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hpos : 0 < 1150) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1150)) (h69984 : 1150 % 69984 ≠ 0) (h8 : 1150 % 8 ≠ 0) (h26 : 1150 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1150:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨92, 17, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (hpos : 0 < 1151) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1151)) (h69984 : 1151 % 69984 ≠ 0) (h8 : 1151 % 8 ≠ 0) (h26 : 1151 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1151:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hpos : 0 < 1152) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1152)) (h69984 : 1152 % 69984 ≠ 0) (h8 : 1152 % 8 ≠ 0) (h26 : 1152 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1152:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1153 (hpos : 0 < 1153) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1153)) (h69984 : 1153 % 69984 ≠ 0) (h8 : 1153 % 8 ≠ 0) (h26 : 1153 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1153:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hpos : 0 < 1154) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1154)) (h69984 : 1154 % 69984 ≠ 0) (h8 : 1154 % 8 ≠ 0) (h26 : 1154 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1154:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hpos : 0 < 1155) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1155)) (h69984 : 1155 % 69984 ≠ 0) (h8 : 1155 % 8 ≠ 0) (h26 : 1155 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1155:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hpos : 0 < 1156) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1156)) (h69984 : 1156 % 69984 ≠ 0) (h8 : 1156 % 8 ≠ 0) (h26 : 1156 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1156:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hpos : 0 < 1157) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1157)) (h69984 : 1157 % 69984 ≠ 0) (h8 : 1157 % 8 ≠ 0) (h26 : 1157 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1157:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨326, 47, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (hpos : 0 < 1158) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1158)) (h69984 : 1158 % 69984 ≠ 0) (h8 : 1158 % 8 ≠ 0) (h26 : 1158 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1158:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨199, 3, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (hpos : 0 < 1159) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1159)) (h69984 : 1159 % 69984 ≠ 0) (h8 : 1159 % 8 ≠ 0) (h26 : 1159 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1159:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨291, 1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (hpos : 0 < 1160) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1160)) (h69984 : 1160 % 69984 ≠ 0) (h8 : 1160 % 8 ≠ 0) (h26 : 1160 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1160:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1161 (hpos : 0 < 1161) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1161)) (h69984 : 1161 % 69984 ≠ 0) (h8 : 1161 % 8 ≠ 0) (h26 : 1161 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1161:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hpos : 0 < 1162) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1162)) (h69984 : 1162 % 69984 ≠ 0) (h8 : 1162 % 8 ≠ 0) (h26 : 1162 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1162:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hpos : 0 < 1163) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1163)) (h69984 : 1163 % 69984 ≠ 0) (h8 : 1163 % 8 ≠ 0) (h26 : 1163 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1163:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hpos : 0 < 1164) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1164)) (h69984 : 1164 % 69984 ≠ 0) (h8 : 1164 % 8 ≠ 0) (h26 : 1164 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1164:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (hpos : 0 < 1165) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1165)) (h69984 : 1165 % 69984 ≠ 0) (h8 : 1165 % 8 ≠ 0) (h26 : 1165 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1165:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1166 (hpos : 0 < 1166) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1166)) (h69984 : 1166 % 69984 ≠ 0) (h8 : 1166 % 8 ≠ 0) (h26 : 1166 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1166:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hpos : 0 < 1167) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1167)) (h69984 : 1167 % 69984 ≠ 0) (h8 : 1167 % 8 ≠ 0) (h26 : 1167 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1167:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (hpos : 0 < 1168) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1168)) (h69984 : 1168 % 69984 ≠ 0) (h8 : 1168 % 8 ≠ 0) (h26 : 1168 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1168:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1169 (hpos : 0 < 1169) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1169)) (h69984 : 1169 % 69984 ≠ 0) (h8 : 1169 % 8 ≠ 0) (h26 : 1169 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1169:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨73, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hpos : 0 < 1170) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1170)) (h69984 : 1170 % 69984 ≠ 0) (h8 : 1170 % 8 ≠ 0) (h26 : 1170 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1170:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (hpos : 0 < 1171) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1171)) (h69984 : 1171 % 69984 ≠ 0) (h8 : 1171 % 8 ≠ 0) (h26 : 1171 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1171:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hpos : 0 < 1172) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1172)) (h69984 : 1172 % 69984 ≠ 0) (h8 : 1172 % 8 ≠ 0) (h26 : 1172 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1172:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (hpos : 0 < 1173) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1173)) (h69984 : 1173 % 69984 ≠ 0) (h8 : 1173 % 8 ≠ 0) (h26 : 1173 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1173:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨627, 11, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (hpos : 0 < 1174) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1174)) (h69984 : 1174 % 69984 ≠ 0) (h8 : 1174 % 8 ≠ 0) (h26 : 1174 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1174:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨92, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hpos : 0 < 1175) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1175)) (h69984 : 1175 % 69984 ≠ 0) (h8 : 1175 % 8 ≠ 0) (h26 : 1175 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1175:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (hpos : 0 < 1176) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1176)) (h69984 : 1176 % 69984 ≠ 0) (h8 : 1176 % 8 ≠ 0) (h26 : 1176 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1176:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1177 (hpos : 0 < 1177) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1177)) (h69984 : 1177 % 69984 ≠ 0) (h8 : 1177 % 8 ≠ 0) (h26 : 1177 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1177:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (hpos : 0 < 1178) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1178)) (h69984 : 1178 % 69984 ≠ 0) (h8 : 1178 % 8 ≠ 0) (h26 : 1178 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1178:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨76, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hpos : 0 < 1179) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1179)) (h69984 : 1179 % 69984 ≠ 0) (h8 : 1179 % 8 ≠ 0) (h26 : 1179 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1179:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨314, 46, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hpos : 0 < 1180) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1180)) (h69984 : 1180 % 69984 ≠ 0) (h8 : 1180 % 8 ≠ 0) (h26 : 1180 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1180:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (hpos : 0 < 1181) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1181)) (h69984 : 1181 % 69984 ≠ 0) (h8 : 1181 % 8 ≠ 0) (h26 : 1181 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1181:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨246, 39, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hpos : 0 < 1182) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1182)) (h69984 : 1182 % 69984 ≠ 0) (h8 : 1182 % 8 ≠ 0) (h26 : 1182 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1182:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (hpos : 0 < 1183) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1183)) (h69984 : 1183 % 69984 ≠ 0) (h8 : 1183 % 8 ≠ 0) (h26 : 1183 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1183:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨64, 8, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hpos : 0 < 1184) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1184)) (h69984 : 1184 % 69984 ≠ 0) (h8 : 1184 % 8 ≠ 0) (h26 : 1184 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1184:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1185 (hpos : 0 < 1185) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1185)) (h69984 : 1185 % 69984 ≠ 0) (h8 : 1185 % 8 ≠ 0) (h26 : 1185 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1185:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (hpos : 0 < 1186) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1186)) (h69984 : 1186 % 69984 ≠ 0) (h8 : 1186 % 8 ≠ 0) (h26 : 1186 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1186:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hpos : 0 < 1187) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1187)) (h69984 : 1187 % 69984 ≠ 0) (h8 : 1187 % 8 ≠ 0) (h26 : 1187 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1187:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hpos : 0 < 1188) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1188)) (h69984 : 1188 % 69984 ≠ 0) (h8 : 1188 % 8 ≠ 0) (h26 : 1188 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1188:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (hpos : 0 < 1189) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1189)) (h69984 : 1189 % 69984 ≠ 0) (h8 : 1189 % 8 ≠ 0) (h26 : 1189 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1189:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨51, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (hpos : 0 < 1190) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1190)) (h69984 : 1190 % 69984 ≠ 0) (h8 : 1190 % 8 ≠ 0) (h26 : 1190 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1190:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨699, 75, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hpos : 0 < 1191) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1191)) (h69984 : 1191 % 69984 ≠ 0) (h8 : 1191 % 8 ≠ 0) (h26 : 1191 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1191:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_1192 (hpos : 0 < 1192) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1192)) (h69984 : 1192 % 69984 ≠ 0) (h8 : 1192 % 8 ≠ 0) (h26 : 1192 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1192:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_1193 (hpos : 0 < 1193) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1193)) (h69984 : 1193 % 69984 ≠ 0) (h8 : 1193 % 8 ≠ 0) (h26 : 1193 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1193:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hpos : 0 < 1194) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1194)) (h69984 : 1194 % 69984 ≠ 0) (h8 : 1194 % 8 ≠ 0) (h26 : 1194 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1194:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨130, 25, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (hpos : 0 < 1195) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1195)) (h69984 : 1195 % 69984 ≠ 0) (h8 : 1195 % 8 ≠ 0) (h26 : 1195 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1195:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (hpos : 0 < 1196) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1196)) (h69984 : 1196 % 69984 ≠ 0) (h8 : 1196 % 8 ≠ 0) (h26 : 1196 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1196:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hpos : 0 < 1197) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1197)) (h69984 : 1197 % 69984 ≠ 0) (h8 : 1197 % 8 ≠ 0) (h26 : 1197 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1197:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hpos : 0 < 1198) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1198)) (h69984 : 1198 % 69984 ≠ 0) (h8 : 1198 % 8 ≠ 0) (h26 : 1198 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1198:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨60, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (hpos : 0 < 1199) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1199)) (h69984 : 1199 % 69984 ≠ 0) (h8 : 1199 % 8 ≠ 0) (h26 : 1199 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1199:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨132, 24, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hpos : 0 < 1200) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1200)) (h69984 : 1200 % 69984 ≠ 0) (h8 : 1200 % 8 ≠ 0) (h26 : 1200 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1200:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1051 h0 h1 h2 h3 h4
  · exact exists_1052 h0 h1 h2 h3 h4
  · exact exists_1053 h0 h1 h2 h3 h4
  · exact exists_1054 h0 h1 h2 h3 h4
  · exact exists_1055 h0 h1 h2 h3 h4
  · exact exists_1056 h0 h1 h2 h3 h4
  · exact exists_1057 h0 h1 h2 h3 h4
  · exact exists_1058 h0 h1 h2 h3 h4
  · exact exists_1059 h0 h1 h2 h3 h4
  · exact exists_1060 h0 h1 h2 h3 h4
  · exact exists_1061 h0 h1 h2 h3 h4
  · exact exists_1062 h0 h1 h2 h3 h4
  · exact exists_1063 h0 h1 h2 h3 h4
  · exact exists_1064 h0 h1 h2 h3 h4
  · exact exists_1065 h0 h1 h2 h3 h4
  · exact exists_1066 h0 h1 h2 h3 h4
  · exact exists_1067 h0 h1 h2 h3 h4
  · exact exists_1068 h0 h1 h2 h3 h4
  · exact exists_1069 h0 h1 h2 h3 h4
  · exact exists_1070 h0 h1 h2 h3 h4
  · exact exists_1071 h0 h1 h2 h3 h4
  · exact exists_1072 h0 h1 h2 h3 h4
  · exact exists_1073 h0 h1 h2 h3 h4
  · exact exists_1074 h0 h1 h2 h3 h4
  · exact exists_1075 h0 h1 h2 h3 h4
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1076 h0 h1 h2 h3 h4
  · exact exists_1077 h0 h1 h2 h3 h4
  · exact exists_1078 h0 h1 h2 h3 h4
  · exact exists_1079 h0 h1 h2 h3 h4
  · exact exists_1080 h0 h1 h2 h3 h4
  · exact exists_1081 h0 h1 h2 h3 h4
  · exact exists_1082 h0 h1 h2 h3 h4
  · exact exists_1083 h0 h1 h2 h3 h4
  · exact exists_1084 h0 h1 h2 h3 h4
  · exact exists_1085 h0 h1 h2 h3 h4
  · exact exists_1086 h0 h1 h2 h3 h4
  · exact exists_1087 h0 h1 h2 h3 h4
  · exact exists_1088 h0 h1 h2 h3 h4
  · exact exists_1089 h0 h1 h2 h3 h4
  · exact exists_1090 h0 h1 h2 h3 h4
  · exact exists_1091 h0 h1 h2 h3 h4
  · exact exists_1092 h0 h1 h2 h3 h4
  · exact exists_1093 h0 h1 h2 h3 h4
  · exact exists_1094 h0 h1 h2 h3 h4
  · exact exists_1095 h0 h1 h2 h3 h4
  · exact exists_1096 h0 h1 h2 h3 h4
  · exact exists_1097 h0 h1 h2 h3 h4
  · exact exists_1098 h0 h1 h2 h3 h4
  · exact exists_1099 h0 h1 h2 h3 h4
  · exact exists_1100 h0 h1 h2 h3 h4
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1101 h0 h1 h2 h3 h4
  · exact exists_1102 h0 h1 h2 h3 h4
  · exact exists_1103 h0 h1 h2 h3 h4
  · exact exists_1104 h0 h1 h2 h3 h4
  · exact exists_1105 h0 h1 h2 h3 h4
  · exact exists_1106 h0 h1 h2 h3 h4
  · exact exists_1107 h0 h1 h2 h3 h4
  · exact exists_1108 h0 h1 h2 h3 h4
  · exact exists_1109 h0 h1 h2 h3 h4
  · exact exists_1110 h0 h1 h2 h3 h4
  · exact exists_1111 h0 h1 h2 h3 h4
  · exact exists_1112 h0 h1 h2 h3 h4
  · exact exists_1113 h0 h1 h2 h3 h4
  · exact exists_1114 h0 h1 h2 h3 h4
  · exact exists_1115 h0 h1 h2 h3 h4
  · exact exists_1116 h0 h1 h2 h3 h4
  · exact exists_1117 h0 h1 h2 h3 h4
  · exact exists_1118 h0 h1 h2 h3 h4
  · exact exists_1119 h0 h1 h2 h3 h4
  · exact exists_1120 h0 h1 h2 h3 h4
  · exact exists_1121 h0 h1 h2 h3 h4
  · exact exists_1122 h0 h1 h2 h3 h4
  · exact exists_1123 h0 h1 h2 h3 h4
  · exact exists_1124 h0 h1 h2 h3 h4
  · exact exists_1125 h0 h1 h2 h3 h4
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1126 h0 h1 h2 h3 h4
  · exact exists_1127 h0 h1 h2 h3 h4
  · exact exists_1128 h0 h1 h2 h3 h4
  · exact exists_1129 h0 h1 h2 h3 h4
  · exact exists_1130 h0 h1 h2 h3 h4
  · exact exists_1131 h0 h1 h2 h3 h4
  · exact exists_1132 h0 h1 h2 h3 h4
  · exact exists_1133 h0 h1 h2 h3 h4
  · exact exists_1134 h0 h1 h2 h3 h4
  · exact exists_1135 h0 h1 h2 h3 h4
  · exact exists_1136 h0 h1 h2 h3 h4
  · exact exists_1137 h0 h1 h2 h3 h4
  · exact exists_1138 h0 h1 h2 h3 h4
  · exact exists_1139 h0 h1 h2 h3 h4
  · exact exists_1140 h0 h1 h2 h3 h4
  · exact exists_1141 h0 h1 h2 h3 h4
  · exact exists_1142 h0 h1 h2 h3 h4
  · exact exists_1143 h0 h1 h2 h3 h4
  · exact exists_1144 h0 h1 h2 h3 h4
  · exact exists_1145 h0 h1 h2 h3 h4
  · exact exists_1146 h0 h1 h2 h3 h4
  · exact exists_1147 h0 h1 h2 h3 h4
  · exact exists_1148 h0 h1 h2 h3 h4
  · exact exists_1149 h0 h1 h2 h3 h4
  · exact exists_1150 h0 h1 h2 h3 h4
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1151 h0 h1 h2 h3 h4
  · exact exists_1152 h0 h1 h2 h3 h4
  · exact exists_1153 h0 h1 h2 h3 h4
  · exact exists_1154 h0 h1 h2 h3 h4
  · exact exists_1155 h0 h1 h2 h3 h4
  · exact exists_1156 h0 h1 h2 h3 h4
  · exact exists_1157 h0 h1 h2 h3 h4
  · exact exists_1158 h0 h1 h2 h3 h4
  · exact exists_1159 h0 h1 h2 h3 h4
  · exact exists_1160 h0 h1 h2 h3 h4
  · exact exists_1161 h0 h1 h2 h3 h4
  · exact exists_1162 h0 h1 h2 h3 h4
  · exact exists_1163 h0 h1 h2 h3 h4
  · exact exists_1164 h0 h1 h2 h3 h4
  · exact exists_1165 h0 h1 h2 h3 h4
  · exact exists_1166 h0 h1 h2 h3 h4
  · exact exists_1167 h0 h1 h2 h3 h4
  · exact exists_1168 h0 h1 h2 h3 h4
  · exact exists_1169 h0 h1 h2 h3 h4
  · exact exists_1170 h0 h1 h2 h3 h4
  · exact exists_1171 h0 h1 h2 h3 h4
  · exact exists_1172 h0 h1 h2 h3 h4
  · exact exists_1173 h0 h1 h2 h3 h4
  · exact exists_1174 h0 h1 h2 h3 h4
  · exact exists_1175 h0 h1 h2 h3 h4
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1176 h0 h1 h2 h3 h4
  · exact exists_1177 h0 h1 h2 h3 h4
  · exact exists_1178 h0 h1 h2 h3 h4
  · exact exists_1179 h0 h1 h2 h3 h4
  · exact exists_1180 h0 h1 h2 h3 h4
  · exact exists_1181 h0 h1 h2 h3 h4
  · exact exists_1182 h0 h1 h2 h3 h4
  · exact exists_1183 h0 h1 h2 h3 h4
  · exact exists_1184 h0 h1 h2 h3 h4
  · exact exists_1185 h0 h1 h2 h3 h4
  · exact exists_1186 h0 h1 h2 h3 h4
  · exact exists_1187 h0 h1 h2 h3 h4
  · exact exists_1188 h0 h1 h2 h3 h4
  · exact exists_1189 h0 h1 h2 h3 h4
  · exact exists_1190 h0 h1 h2 h3 h4
  · exact exists_1191 h0 h1 h2 h3 h4
  · exact exists_1192 h0 h1 h2 h3 h4
  · exact exists_1193 h0 h1 h2 h3 h4
  · exact exists_1194 h0 h1 h2 h3 h4
  · exact exists_1195 h0 h1 h2 h3 h4
  · exact exists_1196 h0 h1 h2 h3 h4
  · exact exists_1197 h0 h1 h2 h3 h4
  · exact exists_1198 h0 h1 h2 h3 h4
  · exact exists_1199 h0 h1 h2 h3 h4
  · exact exists_1200 h0 h1 h2 h3 h4

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0 h1 h2 h3 h4
  exact block_1176_1200 n h1176 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 1200 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0 a1 a2 a3 a4
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
