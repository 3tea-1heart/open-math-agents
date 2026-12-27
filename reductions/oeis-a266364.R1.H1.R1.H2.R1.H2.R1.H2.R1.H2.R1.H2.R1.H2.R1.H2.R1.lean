import OMAReductions.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 (hpos : 0 < 1051) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1051)) (h69984 : 1051 % 69984 ≠ 0) (h64 : 1051 % 64 ≠ 0) (h22a : 1051 % 22 ≠ 1) (h22b : 1051 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1051:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hpos : 0 < 1052) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1052)) (h69984 : 1052 % 69984 ≠ 0) (h64 : 1052 % 64 ≠ 0) (h22a : 1052 % 22 ≠ 1) (h22b : 1052 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1052:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨294, 28, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hpos : 0 < 1053) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1053)) (h69984 : 1053 % 69984 ≠ 0) (h64 : 1053 % 64 ≠ 0) (h22a : 1053 % 22 ≠ 1) (h22b : 1053 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1053:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1054 (hpos : 0 < 1054) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1054)) (h69984 : 1054 % 69984 ≠ 0) (h64 : 1054 % 64 ≠ 0) (h22a : 1054 % 22 ≠ 1) (h22b : 1054 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1054:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨111, 15, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (hpos : 0 < 1055) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1055)) (h69984 : 1055 % 69984 ≠ 0) (h64 : 1055 % 64 ≠ 0) (h22a : 1055 % 22 ≠ 1) (h22b : 1055 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1055:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hpos : 0 < 1056) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1056)) (h69984 : 1056 % 69984 ≠ 0) (h64 : 1056 % 64 ≠ 0) (h22a : 1056 % 22 ≠ 1) (h22b : 1056 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1056:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (hpos : 0 < 1057) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1057)) (h69984 : 1057 % 69984 ≠ 0) (h64 : 1057 % 64 ≠ 0) (h22a : 1057 % 22 ≠ 1) (h22b : 1057 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1057:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1058 (hpos : 0 < 1058) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1058)) (h69984 : 1058 % 69984 ≠ 0) (h64 : 1058 % 64 ≠ 0) (h22a : 1058 % 22 ≠ 1) (h22b : 1058 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1058:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hpos : 0 < 1059) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1059)) (h69984 : 1059 % 69984 ≠ 0) (h64 : 1059 % 64 ≠ 0) (h22a : 1059 % 22 ≠ 1) (h22b : 1059 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1059:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (hpos : 0 < 1060) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1060)) (h69984 : 1060 % 69984 ≠ 0) (h64 : 1060 % 64 ≠ 0) (h22a : 1060 % 22 ≠ 1) (h22b : 1060 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1060:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (hpos : 0 < 1061) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1061)) (h69984 : 1061 % 69984 ≠ 0) (h64 : 1061 % 64 ≠ 0) (h22a : 1061 % 22 ≠ 1) (h22b : 1061 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1061:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hpos : 0 < 1062) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1062)) (h69984 : 1062 % 69984 ≠ 0) (h64 : 1062 % 64 ≠ 0) (h22a : 1062 % 22 ≠ 1) (h22b : 1062 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1062:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨499, 63, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (hpos : 0 < 1063) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1063)) (h69984 : 1063 % 69984 ≠ 0) (h64 : 1063 % 64 ≠ 0) (h22a : 1063 % 22 ≠ 1) (h22b : 1063 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1063:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hpos : 0 < 1064) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1064)) (h69984 : 1064 % 69984 ≠ 0) (h64 : 1064 % 64 ≠ 0) (h22a : 1064 % 22 ≠ 1) (h22b : 1064 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1064:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hpos : 0 < 1065) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1065)) (h69984 : 1065 % 69984 ≠ 0) (h64 : 1065 % 64 ≠ 0) (h22a : 1065 % 22 ≠ 1) (h22b : 1065 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1065:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (hpos : 0 < 1066) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1066)) (h69984 : 1066 % 69984 ≠ 0) (h64 : 1066 % 64 ≠ 0) (h22a : 1066 % 22 ≠ 1) (h22b : 1066 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1066:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨168, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hpos : 0 < 1067) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1067)) (h69984 : 1067 % 69984 ≠ 0) (h64 : 1067 % 64 ≠ 0) (h22a : 1067 % 22 ≠ 1) (h22b : 1067 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1067:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hpos : 0 < 1068) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1068)) (h69984 : 1068 % 69984 ≠ 0) (h64 : 1068 % 64 ≠ 0) (h22a : 1068 % 22 ≠ 1) (h22b : 1068 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1068:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hpos : 0 < 1069) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1069)) (h69984 : 1069 % 69984 ≠ 0) (h64 : 1069 % 64 ≠ 0) (h22a : 1069 % 22 ≠ 1) (h22b : 1069 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1069:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨166, 4, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hpos : 0 < 1070) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1070)) (h69984 : 1070 % 69984 ≠ 0) (h64 : 1070 % 64 ≠ 0) (h22a : 1070 % 22 ≠ 1) (h22b : 1070 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1070:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨62, 17, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hpos : 0 < 1071) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1071)) (h69984 : 1071 % 69984 ≠ 0) (h64 : 1071 % 64 ≠ 0) (h22a : 1071 % 22 ≠ 1) (h22b : 1071 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1071:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (hpos : 0 < 1072) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1072)) (h69984 : 1072 % 69984 ≠ 0) (h64 : 1072 % 64 ≠ 0) (h22a : 1072 % 22 ≠ 1) (h22b : 1072 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1072:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hpos : 0 < 1073) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1073)) (h69984 : 1073 % 69984 ≠ 0) (h64 : 1073 % 64 ≠ 0) (h22a : 1073 % 22 ≠ 1) (h22b : 1073 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1073:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hpos : 0 < 1074) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1074)) (h69984 : 1074 % 69984 ≠ 0) (h64 : 1074 % 64 ≠ 0) (h22a : 1074 % 22 ≠ 1) (h22b : 1074 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1074:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨180, 17, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (hpos : 0 < 1075) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1075)) (h69984 : 1075 % 69984 ≠ 0) (h64 : 1075 % 64 ≠ 0) (h22a : 1075 % 22 ≠ 1) (h22b : 1075 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1075:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1076 (hpos : 0 < 1076) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1076)) (h69984 : 1076 % 69984 ≠ 0) (h64 : 1076 % 64 ≠ 0) (h22a : 1076 % 22 ≠ 1) (h22b : 1076 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1076:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hpos : 0 < 1077) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1077)) (h69984 : 1077 % 69984 ≠ 0) (h64 : 1077 % 64 ≠ 0) (h22a : 1077 % 22 ≠ 1) (h22b : 1077 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1077:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hpos : 0 < 1078) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1078)) (h69984 : 1078 % 69984 ≠ 0) (h64 : 1078 % 64 ≠ 0) (h22a : 1078 % 22 ≠ 1) (h22b : 1078 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1078:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨307, 31, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hpos : 0 < 1079) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1079)) (h69984 : 1079 % 69984 ≠ 0) (h64 : 1079 % 64 ≠ 0) (h22a : 1079 % 22 ≠ 1) (h22b : 1079 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1079:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1080 (hpos : 0 < 1080) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1080)) (h69984 : 1080 % 69984 ≠ 0) (h64 : 1080 % 64 ≠ 0) (h22a : 1080 % 22 ≠ 1) (h22b : 1080 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1080:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hpos : 0 < 1081) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1081)) (h69984 : 1081 % 69984 ≠ 0) (h64 : 1081 % 64 ≠ 0) (h22a : 1081 % 22 ≠ 1) (h22b : 1081 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1081:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨424, 46, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hpos : 0 < 1082) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1082)) (h69984 : 1082 % 69984 ≠ 0) (h64 : 1082 % 64 ≠ 0) (h22a : 1082 % 22 ≠ 1) (h22b : 1082 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1082:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hpos : 0 < 1083) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1083)) (h69984 : 1083 % 69984 ≠ 0) (h64 : 1083 % 64 ≠ 0) (h22a : 1083 % 22 ≠ 1) (h22b : 1083 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1083:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5488, 51, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (hpos : 0 < 1084) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1084)) (h69984 : 1084 % 69984 ≠ 0) (h64 : 1084 % 64 ≠ 0) (h22a : 1084 % 22 ≠ 1) (h22b : 1084 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1084:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (hpos : 0 < 1085) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1085)) (h69984 : 1085 % 69984 ≠ 0) (h64 : 1085 % 64 ≠ 0) (h22a : 1085 % 22 ≠ 1) (h22b : 1085 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1085:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hpos : 0 < 1086) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1086)) (h69984 : 1086 % 69984 ≠ 0) (h64 : 1086 % 64 ≠ 0) (h22a : 1086 % 22 ≠ 1) (h22b : 1086 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1086:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (hpos : 0 < 1087) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1087)) (h69984 : 1087 % 69984 ≠ 0) (h64 : 1087 % 64 ≠ 0) (h22a : 1087 % 22 ≠ 1) (h22b : 1087 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1087:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hpos : 0 < 1088) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1088)) (h69984 : 1088 % 69984 ≠ 0) (h64 : 1088 % 64 ≠ 0) (h22a : 1088 % 22 ≠ 1) (h22b : 1088 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1088:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_1089 (hpos : 0 < 1089) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1089)) (h69984 : 1089 % 69984 ≠ 0) (h64 : 1089 % 64 ≠ 0) (h22a : 1089 % 22 ≠ 1) (h22b : 1089 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1089:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨193, 33, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hpos : 0 < 1090) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1090)) (h69984 : 1090 % 69984 ≠ 0) (h64 : 1090 % 64 ≠ 0) (h22a : 1090 % 22 ≠ 1) (h22b : 1090 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1090:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1150, 109, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hpos : 0 < 1091) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1091)) (h69984 : 1091 % 69984 ≠ 0) (h64 : 1091 % 64 ≠ 0) (h22a : 1091 % 22 ≠ 1) (h22b : 1091 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1091:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hpos : 0 < 1092) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1092)) (h69984 : 1092 % 69984 ≠ 0) (h64 : 1092 % 64 ≠ 0) (h22a : 1092 % 22 ≠ 1) (h22b : 1092 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1092:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 13, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (hpos : 0 < 1093) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1093)) (h69984 : 1093 % 69984 ≠ 0) (h64 : 1093 % 64 ≠ 0) (h22a : 1093 % 22 ≠ 1) (h22b : 1093 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1093:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hpos : 0 < 1094) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1094)) (h69984 : 1094 % 69984 ≠ 0) (h64 : 1094 % 64 ≠ 0) (h22a : 1094 % 22 ≠ 1) (h22b : 1094 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1094:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨281, 39, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (hpos : 0 < 1095) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1095)) (h69984 : 1095 % 69984 ≠ 0) (h64 : 1095 % 64 ≠ 0) (h22a : 1095 % 22 ≠ 1) (h22b : 1095 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1095:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨161, 30, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (hpos : 0 < 1096) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1096)) (h69984 : 1096 % 69984 ≠ 0) (h64 : 1096 % 64 ≠ 0) (h22a : 1096 % 22 ≠ 1) (h22b : 1096 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1096:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hpos : 0 < 1097) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1097)) (h69984 : 1097 % 69984 ≠ 0) (h64 : 1097 % 64 ≠ 0) (h22a : 1097 % 22 ≠ 1) (h22b : 1097 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1097:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1098 (hpos : 0 < 1098) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1098)) (h69984 : 1098 % 69984 ≠ 0) (h64 : 1098 % 64 ≠ 0) (h22a : 1098 % 22 ≠ 1) (h22b : 1098 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1098:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hpos : 0 < 1099) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1099)) (h69984 : 1099 % 69984 ≠ 0) (h64 : 1099 % 64 ≠ 0) (h22a : 1099 % 22 ≠ 1) (h22b : 1099 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1099:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨76, 19, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hpos : 0 < 1100) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1100)) (h69984 : 1100 % 69984 ≠ 0) (h64 : 1100 % 64 ≠ 0) (h22a : 1100 % 22 ≠ 1) (h22b : 1100 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1100:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨94, 15, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (hpos : 0 < 1101) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1101)) (h69984 : 1101 % 69984 ≠ 0) (h64 : 1101 % 64 ≠ 0) (h22a : 1101 % 22 ≠ 1) (h22b : 1101 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1101:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1102 (hpos : 0 < 1102) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1102)) (h69984 : 1102 % 69984 ≠ 0) (h64 : 1102 % 64 ≠ 0) (h22a : 1102 % 22 ≠ 1) (h22b : 1102 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1102:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨224, 37, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hpos : 0 < 1103) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1103)) (h69984 : 1103 % 69984 ≠ 0) (h64 : 1103 % 64 ≠ 0) (h22a : 1103 % 22 ≠ 1) (h22b : 1103 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1103:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hpos : 0 < 1104) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1104)) (h69984 : 1104 % 69984 ≠ 0) (h64 : 1104 % 64 ≠ 0) (h22a : 1104 % 22 ≠ 1) (h22b : 1104 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1104:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (hpos : 0 < 1105) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1105)) (h69984 : 1105 % 69984 ≠ 0) (h64 : 1105 % 64 ≠ 0) (h22a : 1105 % 22 ≠ 1) (h22b : 1105 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1105:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hpos : 0 < 1106) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1106)) (h69984 : 1106 % 69984 ≠ 0) (h64 : 1106 % 64 ≠ 0) (h22a : 1106 % 22 ≠ 1) (h22b : 1106 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1106:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hpos : 0 < 1107) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1107)) (h69984 : 1107 % 69984 ≠ 0) (h64 : 1107 % 64 ≠ 0) (h22a : 1107 % 22 ≠ 1) (h22b : 1107 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1107:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hpos : 0 < 1108) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1108)) (h69984 : 1108 % 69984 ≠ 0) (h64 : 1108 % 64 ≠ 0) (h22a : 1108 % 22 ≠ 1) (h22b : 1108 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1108:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hpos : 0 < 1109) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1109)) (h69984 : 1109 % 69984 ≠ 0) (h64 : 1109 % 64 ≠ 0) (h22a : 1109 % 22 ≠ 1) (h22b : 1109 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1109:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hpos : 0 < 1110) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1110)) (h69984 : 1110 % 69984 ≠ 0) (h64 : 1110 % 64 ≠ 0) (h22a : 1110 % 22 ≠ 1) (h22b : 1110 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1110:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (hpos : 0 < 1111) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1111)) (h69984 : 1111 % 69984 ≠ 0) (h64 : 1111 % 64 ≠ 0) (h22a : 1111 % 22 ≠ 1) (h22b : 1111 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1111:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨250, 35, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (hpos : 0 < 1112) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1112)) (h69984 : 1112 % 69984 ≠ 0) (h64 : 1112 % 64 ≠ 0) (h22a : 1112 % 22 ≠ 1) (h22b : 1112 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1112:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (hpos : 0 < 1113) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1113)) (h69984 : 1113 % 69984 ≠ 0) (h64 : 1113 % 64 ≠ 0) (h22a : 1113 % 22 ≠ 1) (h22b : 1113 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1113:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (hpos : 0 < 1114) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1114)) (h69984 : 1114 % 69984 ≠ 0) (h64 : 1114 % 64 ≠ 0) (h22a : 1114 % 22 ≠ 1) (h22b : 1114 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1114:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4532, 73, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (hpos : 0 < 1115) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1115)) (h69984 : 1115 % 69984 ≠ 0) (h64 : 1115 % 64 ≠ 0) (h22a : 1115 % 22 ≠ 1) (h22b : 1115 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1115:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (hpos : 0 < 1116) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1116)) (h69984 : 1116 % 69984 ≠ 0) (h64 : 1116 % 64 ≠ 0) (h22a : 1116 % 22 ≠ 1) (h22b : 1116 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1116:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨130, 15, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (hpos : 0 < 1117) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1117)) (h69984 : 1117 % 69984 ≠ 0) (h64 : 1117 % 64 ≠ 0) (h22a : 1117 % 22 ≠ 1) (h22b : 1117 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1117:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hpos : 0 < 1118) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1118)) (h69984 : 1118 % 69984 ≠ 0) (h64 : 1118 % 64 ≠ 0) (h22a : 1118 % 22 ≠ 1) (h22b : 1118 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1118:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨72409, 1727, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hpos : 0 < 1119) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1119)) (h69984 : 1119 % 69984 ≠ 0) (h64 : 1119 % 64 ≠ 0) (h22a : 1119 % 22 ≠ 1) (h22b : 1119 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1119:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1120 (hpos : 0 < 1120) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1120)) (h69984 : 1120 % 69984 ≠ 0) (h64 : 1120 % 64 ≠ 0) (h22a : 1120 % 22 ≠ 1) (h22b : 1120 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1120:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨195, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (hpos : 0 < 1121) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1121)) (h69984 : 1121 % 69984 ≠ 0) (h64 : 1121 % 64 ≠ 0) (h22a : 1121 % 22 ≠ 1) (h22b : 1121 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1121:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hpos : 0 < 1122) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1122)) (h69984 : 1122 % 69984 ≠ 0) (h64 : 1122 % 64 ≠ 0) (h22a : 1122 % 22 ≠ 1) (h22b : 1122 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1122:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hpos : 0 < 1123) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1123)) (h69984 : 1123 % 69984 ≠ 0) (h64 : 1123 % 64 ≠ 0) (h22a : 1123 % 22 ≠ 1) (h22b : 1123 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1123:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1124 (hpos : 0 < 1124) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1124)) (h69984 : 1124 % 69984 ≠ 0) (h64 : 1124 % 64 ≠ 0) (h22a : 1124 % 22 ≠ 1) (h22b : 1124 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1124:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hpos : 0 < 1125) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1125)) (h69984 : 1125 % 69984 ≠ 0) (h64 : 1125 % 64 ≠ 0) (h22a : 1125 % 22 ≠ 1) (h22b : 1125 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1125:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hpos : 0 < 1126) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1126)) (h69984 : 1126 % 69984 ≠ 0) (h64 : 1126 % 64 ≠ 0) (h22a : 1126 % 22 ≠ 1) (h22b : 1126 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1126:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨130, 25, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hpos : 0 < 1127) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1127)) (h69984 : 1127 % 69984 ≠ 0) (h64 : 1127 % 64 ≠ 0) (h22a : 1127 % 22 ≠ 1) (h22b : 1127 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1127:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hpos : 0 < 1128) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1128)) (h69984 : 1128 % 69984 ≠ 0) (h64 : 1128 % 64 ≠ 0) (h22a : 1128 % 22 ≠ 1) (h22b : 1128 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1128:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (hpos : 0 < 1129) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1129)) (h69984 : 1129 % 69984 ≠ 0) (h64 : 1129 % 64 ≠ 0) (h22a : 1129 % 22 ≠ 1) (h22b : 1129 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1129:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hpos : 0 < 1130) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1130)) (h69984 : 1130 % 69984 ≠ 0) (h64 : 1130 % 64 ≠ 0) (h22a : 1130 % 22 ≠ 1) (h22b : 1130 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1130:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨101, 11, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (hpos : 0 < 1131) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1131)) (h69984 : 1131 % 69984 ≠ 0) (h64 : 1131 % 64 ≠ 0) (h22a : 1131 % 22 ≠ 1) (h22b : 1131 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1131:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (hpos : 0 < 1132) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1132)) (h69984 : 1132 % 69984 ≠ 0) (h64 : 1132 % 64 ≠ 0) (h22a : 1132 % 22 ≠ 1) (h22b : 1132 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1132:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hpos : 0 < 1133) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1133)) (h69984 : 1133 % 69984 ≠ 0) (h64 : 1133 % 64 ≠ 0) (h22a : 1133 % 22 ≠ 1) (h22b : 1133 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1133:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hpos : 0 < 1134) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1134)) (h69984 : 1134 % 69984 ≠ 0) (h64 : 1134 % 64 ≠ 0) (h22a : 1134 % 22 ≠ 1) (h22b : 1134 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1134:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨123, 23, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (hpos : 0 < 1135) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1135)) (h69984 : 1135 % 69984 ≠ 0) (h64 : 1135 % 64 ≠ 0) (h22a : 1135 % 22 ≠ 1) (h22b : 1135 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1135:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hpos : 0 < 1136) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1136)) (h69984 : 1136 % 69984 ≠ 0) (h64 : 1136 % 64 ≠ 0) (h22a : 1136 % 22 ≠ 1) (h22b : 1136 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1136:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hpos : 0 < 1137) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1137)) (h69984 : 1137 % 69984 ≠ 0) (h64 : 1137 % 64 ≠ 0) (h22a : 1137 % 22 ≠ 1) (h22b : 1137 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1137:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨140, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hpos : 0 < 1138) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1138)) (h69984 : 1138 % 69984 ≠ 0) (h64 : 1138 % 64 ≠ 0) (h22a : 1138 % 22 ≠ 1) (h22b : 1138 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1138:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨363, 51, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hpos : 0 < 1139) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1139)) (h69984 : 1139 % 69984 ≠ 0) (h64 : 1139 % 64 ≠ 0) (h22a : 1139 % 22 ≠ 1) (h22b : 1139 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1139:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨263, 27, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (hpos : 0 < 1140) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1140)) (h69984 : 1140 % 69984 ≠ 0) (h64 : 1140 % 64 ≠ 0) (h22a : 1140 % 22 ≠ 1) (h22b : 1140 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1140:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hpos : 0 < 1141) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1141)) (h69984 : 1141 % 69984 ≠ 0) (h64 : 1141 % 64 ≠ 0) (h22a : 1141 % 22 ≠ 1) (h22b : 1141 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1141:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1142 (hpos : 0 < 1142) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1142)) (h69984 : 1142 % 69984 ≠ 0) (h64 : 1142 % 64 ≠ 0) (h22a : 1142 % 22 ≠ 1) (h22b : 1142 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1142:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨111, 23, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hpos : 0 < 1143) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1143)) (h69984 : 1143 % 69984 ≠ 0) (h64 : 1143 % 64 ≠ 0) (h22a : 1143 % 22 ≠ 1) (h22b : 1143 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1143:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (hpos : 0 < 1144) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1144)) (h69984 : 1144 % 69984 ≠ 0) (h64 : 1144 % 64 ≠ 0) (h22a : 1144 % 22 ≠ 1) (h22b : 1144 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1144:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (hpos : 0 < 1145) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1145)) (h69984 : 1145 % 69984 ≠ 0) (h64 : 1145 % 64 ≠ 0) (h22a : 1145 % 22 ≠ 1) (h22b : 1145 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1145:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1146 (hpos : 0 < 1146) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1146)) (h69984 : 1146 % 69984 ≠ 0) (h64 : 1146 % 64 ≠ 0) (h22a : 1146 % 22 ≠ 1) (h22b : 1146 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1146:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (hpos : 0 < 1147) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1147)) (h69984 : 1147 % 69984 ≠ 0) (h64 : 1147 % 64 ≠ 0) (h22a : 1147 % 22 ≠ 1) (h22b : 1147 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1147:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨170, 31, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hpos : 0 < 1148) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1148)) (h69984 : 1148 % 69984 ≠ 0) (h64 : 1148 % 64 ≠ 0) (h22a : 1148 % 22 ≠ 1) (h22b : 1148 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1148:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨97, 21, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hpos : 0 < 1149) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1149)) (h69984 : 1149 % 69984 ≠ 0) (h64 : 1149 % 64 ≠ 0) (h22a : 1149 % 22 ≠ 1) (h22b : 1149 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1149:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 8, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hpos : 0 < 1150) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1150)) (h69984 : 1150 % 69984 ≠ 0) (h64 : 1150 % 64 ≠ 0) (h22a : 1150 % 22 ≠ 1) (h22b : 1150 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1150:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨62, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (hpos : 0 < 1151) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1151)) (h69984 : 1151 % 69984 ≠ 0) (h64 : 1151 % 64 ≠ 0) (h22a : 1151 % 22 ≠ 1) (h22b : 1151 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1151:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hpos : 0 < 1152) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1152)) (h69984 : 1152 % 69984 ≠ 0) (h64 : 1152 % 64 ≠ 0) (h22a : 1152 % 22 ≠ 1) (h22b : 1152 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1152:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_1153 (hpos : 0 < 1153) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1153)) (h69984 : 1153 % 69984 ≠ 0) (h64 : 1153 % 64 ≠ 0) (h22a : 1153 % 22 ≠ 1) (h22b : 1153 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1153:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hpos : 0 < 1154) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1154)) (h69984 : 1154 % 69984 ≠ 0) (h64 : 1154 % 64 ≠ 0) (h22a : 1154 % 22 ≠ 1) (h22b : 1154 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1154:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hpos : 0 < 1155) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1155)) (h69984 : 1155 % 69984 ≠ 0) (h64 : 1155 % 64 ≠ 0) (h22a : 1155 % 22 ≠ 1) (h22b : 1155 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1155:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hpos : 0 < 1156) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1156)) (h69984 : 1156 % 69984 ≠ 0) (h64 : 1156 % 64 ≠ 0) (h22a : 1156 % 22 ≠ 1) (h22b : 1156 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1156:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hpos : 0 < 1157) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1157)) (h69984 : 1157 % 69984 ≠ 0) (h64 : 1157 % 64 ≠ 0) (h22a : 1157 % 22 ≠ 1) (h22b : 1157 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1157:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (hpos : 0 < 1158) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1158)) (h69984 : 1158 % 69984 ≠ 0) (h64 : 1158 % 64 ≠ 0) (h22a : 1158 % 22 ≠ 1) (h22b : 1158 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1158:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (hpos : 0 < 1159) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1159)) (h69984 : 1159 % 69984 ≠ 0) (h64 : 1159 % 64 ≠ 0) (h22a : 1159 % 22 ≠ 1) (h22b : 1159 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1159:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨323, 8, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (hpos : 0 < 1160) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1160)) (h69984 : 1160 % 69984 ≠ 0) (h64 : 1160 % 64 ≠ 0) (h22a : 1160 % 22 ≠ 1) (h22b : 1160 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1160:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (hpos : 0 < 1161) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1161)) (h69984 : 1161 % 69984 ≠ 0) (h64 : 1161 % 64 ≠ 0) (h22a : 1161 % 22 ≠ 1) (h22b : 1161 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1161:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨80, 10, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hpos : 0 < 1162) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1162)) (h69984 : 1162 % 69984 ≠ 0) (h64 : 1162 % 64 ≠ 0) (h22a : 1162 % 22 ≠ 1) (h22b : 1162 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1162:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨90, 21, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hpos : 0 < 1163) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1163)) (h69984 : 1163 % 69984 ≠ 0) (h64 : 1163 % 64 ≠ 0) (h22a : 1163 % 22 ≠ 1) (h22b : 1163 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1163:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1164 (hpos : 0 < 1164) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1164)) (h69984 : 1164 % 69984 ≠ 0) (h64 : 1164 % 64 ≠ 0) (h22a : 1164 % 22 ≠ 1) (h22b : 1164 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1164:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (hpos : 0 < 1165) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1165)) (h69984 : 1165 % 69984 ≠ 0) (h64 : 1165 % 64 ≠ 0) (h22a : 1165 % 22 ≠ 1) (h22b : 1165 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1165:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (hpos : 0 < 1166) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1166)) (h69984 : 1166 % 69984 ≠ 0) (h64 : 1166 % 64 ≠ 0) (h22a : 1166 % 22 ≠ 1) (h22b : 1166 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1166:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14884, 581, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hpos : 0 < 1167) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1167)) (h69984 : 1167 % 69984 ≠ 0) (h64 : 1167 % 64 ≠ 0) (h22a : 1167 % 22 ≠ 1) (h22b : 1167 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1167:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1168 (hpos : 0 < 1168) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1168)) (h69984 : 1168 % 69984 ≠ 0) (h64 : 1168 % 64 ≠ 0) (h22a : 1168 % 22 ≠ 1) (h22b : 1168 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1168:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hpos : 0 < 1169) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1169)) (h69984 : 1169 % 69984 ≠ 0) (h64 : 1169 % 64 ≠ 0) (h22a : 1169 % 22 ≠ 1) (h22b : 1169 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1169:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hpos : 0 < 1170) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1170)) (h69984 : 1170 % 69984 ≠ 0) (h64 : 1170 % 64 ≠ 0) (h22a : 1170 % 22 ≠ 1) (h22b : 1170 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1170:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨137, 27, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (hpos : 0 < 1171) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1171)) (h69984 : 1171 % 69984 ≠ 0) (h64 : 1171 % 64 ≠ 0) (h22a : 1171 % 22 ≠ 1) (h22b : 1171 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1171:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨281, 43, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hpos : 0 < 1172) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1172)) (h69984 : 1172 % 69984 ≠ 0) (h64 : 1172 % 64 ≠ 0) (h22a : 1172 % 22 ≠ 1) (h22b : 1172 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1172:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (hpos : 0 < 1173) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1173)) (h69984 : 1173 % 69984 ≠ 0) (h64 : 1173 % 64 ≠ 0) (h22a : 1173 % 22 ≠ 1) (h22b : 1173 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1173:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (hpos : 0 < 1174) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1174)) (h69984 : 1174 % 69984 ≠ 0) (h64 : 1174 % 64 ≠ 0) (h22a : 1174 % 22 ≠ 1) (h22b : 1174 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1174:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hpos : 0 < 1175) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1175)) (h69984 : 1175 % 69984 ≠ 0) (h64 : 1175 % 64 ≠ 0) (h22a : 1175 % 22 ≠ 1) (h22b : 1175 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1175:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (hpos : 0 < 1176) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1176)) (h69984 : 1176 % 69984 ≠ 0) (h64 : 1176 % 64 ≠ 0) (h22a : 1176 % 22 ≠ 1) (h22b : 1176 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1176:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (hpos : 0 < 1177) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1177)) (h69984 : 1177 % 69984 ≠ 0) (h64 : 1177 % 64 ≠ 0) (h22a : 1177 % 22 ≠ 1) (h22b : 1177 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1177:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (hpos : 0 < 1178) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1178)) (h69984 : 1178 % 69984 ≠ 0) (h64 : 1178 % 64 ≠ 0) (h22a : 1178 % 22 ≠ 1) (h22b : 1178 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1178:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hpos : 0 < 1179) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1179)) (h69984 : 1179 % 69984 ≠ 0) (h64 : 1179 % 64 ≠ 0) (h22a : 1179 % 22 ≠ 1) (h22b : 1179 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1179:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hpos : 0 < 1180) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1180)) (h69984 : 1180 % 69984 ≠ 0) (h64 : 1180 % 64 ≠ 0) (h22a : 1180 % 22 ≠ 1) (h22b : 1180 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1180:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨166, 20, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (hpos : 0 < 1181) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1181)) (h69984 : 1181 % 69984 ≠ 0) (h64 : 1181 % 64 ≠ 0) (h22a : 1181 % 22 ≠ 1) (h22b : 1181 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1181:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hpos : 0 < 1182) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1182)) (h69984 : 1182 % 69984 ≠ 0) (h64 : 1182 % 64 ≠ 0) (h22a : 1182 % 22 ≠ 1) (h22b : 1182 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1182:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (hpos : 0 < 1183) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1183)) (h69984 : 1183 % 69984 ≠ 0) (h64 : 1183 % 64 ≠ 0) (h22a : 1183 % 22 ≠ 1) (h22b : 1183 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1183:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hpos : 0 < 1184) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1184)) (h69984 : 1184 % 69984 ≠ 0) (h64 : 1184 % 64 ≠ 0) (h22a : 1184 % 22 ≠ 1) (h22b : 1184 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1184:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (hpos : 0 < 1185) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1185)) (h69984 : 1185 % 69984 ≠ 0) (h64 : 1185 % 64 ≠ 0) (h22a : 1185 % 22 ≠ 1) (h22b : 1185 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1185:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_1186 (hpos : 0 < 1186) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1186)) (h69984 : 1186 % 69984 ≠ 0) (h64 : 1186 % 64 ≠ 0) (h22a : 1186 % 22 ≠ 1) (h22b : 1186 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1186:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨77, 19, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hpos : 0 < 1187) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1187)) (h69984 : 1187 % 69984 ≠ 0) (h64 : 1187 % 64 ≠ 0) (h22a : 1187 % 22 ≠ 1) (h22b : 1187 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1187:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hpos : 0 < 1188) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1188)) (h69984 : 1188 % 69984 ≠ 0) (h64 : 1188 % 64 ≠ 0) (h22a : 1188 % 22 ≠ 1) (h22b : 1188 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1188:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (hpos : 0 < 1189) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1189)) (h69984 : 1189 % 69984 ≠ 0) (h64 : 1189 % 64 ≠ 0) (h22a : 1189 % 22 ≠ 1) (h22b : 1189 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1189:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_1190 (hpos : 0 < 1190) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1190)) (h69984 : 1190 % 69984 ≠ 0) (h64 : 1190 % 64 ≠ 0) (h22a : 1190 % 22 ≠ 1) (h22b : 1190 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1190:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hpos : 0 < 1191) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1191)) (h69984 : 1191 % 69984 ≠ 0) (h64 : 1191 % 64 ≠ 0) (h22a : 1191 % 22 ≠ 1) (h22b : 1191 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1191:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (hpos : 0 < 1192) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1192)) (h69984 : 1192 % 69984 ≠ 0) (h64 : 1192 % 64 ≠ 0) (h22a : 1192 % 22 ≠ 1) (h22b : 1192 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1192:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (hpos : 0 < 1193) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1193)) (h69984 : 1193 % 69984 ≠ 0) (h64 : 1193 % 64 ≠ 0) (h22a : 1193 % 22 ≠ 1) (h22b : 1193 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1193:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 17, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hpos : 0 < 1194) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1194)) (h69984 : 1194 % 69984 ≠ 0) (h64 : 1194 % 64 ≠ 0) (h22a : 1194 % 22 ≠ 1) (h22b : 1194 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1194:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (hpos : 0 < 1195) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1195)) (h69984 : 1195 % 69984 ≠ 0) (h64 : 1195 % 64 ≠ 0) (h22a : 1195 % 22 ≠ 1) (h22b : 1195 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1195:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨185, 19, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (hpos : 0 < 1196) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1196)) (h69984 : 1196 % 69984 ≠ 0) (h64 : 1196 % 64 ≠ 0) (h22a : 1196 % 22 ≠ 1) (h22b : 1196 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1196:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hpos : 0 < 1197) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1197)) (h69984 : 1197 % 69984 ≠ 0) (h64 : 1197 % 64 ≠ 0) (h22a : 1197 % 22 ≠ 1) (h22b : 1197 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1197:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hpos : 0 < 1198) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1198)) (h69984 : 1198 % 69984 ≠ 0) (h64 : 1198 % 64 ≠ 0) (h22a : 1198 % 22 ≠ 1) (h22b : 1198 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1198:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (hpos : 0 < 1199) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1199)) (h69984 : 1199 % 69984 ≠ 0) (h64 : 1199 % 64 ≠ 0) (h22a : 1199 % 22 ≠ 1) (h22b : 1199 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1199:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨77, 18, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hpos : 0 < 1200) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1200)) (h69984 : 1200 % 69984 ≠ 0) (h64 : 1200 % 64 ≠ 0) (h22a : 1200 % 22 ≠ 1) (h22b : 1200 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1200:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1051 h0 h1 h2 h3 h4 h5
  · exact exists_1052 h0 h1 h2 h3 h4 h5
  · exact exists_1053 h0 h1 h2 h3 h4 h5
  · exact exists_1054 h0 h1 h2 h3 h4 h5
  · exact exists_1055 h0 h1 h2 h3 h4 h5
  · exact exists_1056 h0 h1 h2 h3 h4 h5
  · exact exists_1057 h0 h1 h2 h3 h4 h5
  · exact exists_1058 h0 h1 h2 h3 h4 h5
  · exact exists_1059 h0 h1 h2 h3 h4 h5
  · exact exists_1060 h0 h1 h2 h3 h4 h5
  · exact exists_1061 h0 h1 h2 h3 h4 h5
  · exact exists_1062 h0 h1 h2 h3 h4 h5
  · exact exists_1063 h0 h1 h2 h3 h4 h5
  · exact exists_1064 h0 h1 h2 h3 h4 h5
  · exact exists_1065 h0 h1 h2 h3 h4 h5
  · exact exists_1066 h0 h1 h2 h3 h4 h5
  · exact exists_1067 h0 h1 h2 h3 h4 h5
  · exact exists_1068 h0 h1 h2 h3 h4 h5
  · exact exists_1069 h0 h1 h2 h3 h4 h5
  · exact exists_1070 h0 h1 h2 h3 h4 h5
  · exact exists_1071 h0 h1 h2 h3 h4 h5
  · exact exists_1072 h0 h1 h2 h3 h4 h5
  · exact exists_1073 h0 h1 h2 h3 h4 h5
  · exact exists_1074 h0 h1 h2 h3 h4 h5
  · exact exists_1075 h0 h1 h2 h3 h4 h5
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1076 h0 h1 h2 h3 h4 h5
  · exact exists_1077 h0 h1 h2 h3 h4 h5
  · exact exists_1078 h0 h1 h2 h3 h4 h5
  · exact exists_1079 h0 h1 h2 h3 h4 h5
  · exact exists_1080 h0 h1 h2 h3 h4 h5
  · exact exists_1081 h0 h1 h2 h3 h4 h5
  · exact exists_1082 h0 h1 h2 h3 h4 h5
  · exact exists_1083 h0 h1 h2 h3 h4 h5
  · exact exists_1084 h0 h1 h2 h3 h4 h5
  · exact exists_1085 h0 h1 h2 h3 h4 h5
  · exact exists_1086 h0 h1 h2 h3 h4 h5
  · exact exists_1087 h0 h1 h2 h3 h4 h5
  · exact exists_1088 h0 h1 h2 h3 h4 h5
  · exact exists_1089 h0 h1 h2 h3 h4 h5
  · exact exists_1090 h0 h1 h2 h3 h4 h5
  · exact exists_1091 h0 h1 h2 h3 h4 h5
  · exact exists_1092 h0 h1 h2 h3 h4 h5
  · exact exists_1093 h0 h1 h2 h3 h4 h5
  · exact exists_1094 h0 h1 h2 h3 h4 h5
  · exact exists_1095 h0 h1 h2 h3 h4 h5
  · exact exists_1096 h0 h1 h2 h3 h4 h5
  · exact exists_1097 h0 h1 h2 h3 h4 h5
  · exact exists_1098 h0 h1 h2 h3 h4 h5
  · exact exists_1099 h0 h1 h2 h3 h4 h5
  · exact exists_1100 h0 h1 h2 h3 h4 h5
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1101 h0 h1 h2 h3 h4 h5
  · exact exists_1102 h0 h1 h2 h3 h4 h5
  · exact exists_1103 h0 h1 h2 h3 h4 h5
  · exact exists_1104 h0 h1 h2 h3 h4 h5
  · exact exists_1105 h0 h1 h2 h3 h4 h5
  · exact exists_1106 h0 h1 h2 h3 h4 h5
  · exact exists_1107 h0 h1 h2 h3 h4 h5
  · exact exists_1108 h0 h1 h2 h3 h4 h5
  · exact exists_1109 h0 h1 h2 h3 h4 h5
  · exact exists_1110 h0 h1 h2 h3 h4 h5
  · exact exists_1111 h0 h1 h2 h3 h4 h5
  · exact exists_1112 h0 h1 h2 h3 h4 h5
  · exact exists_1113 h0 h1 h2 h3 h4 h5
  · exact exists_1114 h0 h1 h2 h3 h4 h5
  · exact exists_1115 h0 h1 h2 h3 h4 h5
  · exact exists_1116 h0 h1 h2 h3 h4 h5
  · exact exists_1117 h0 h1 h2 h3 h4 h5
  · exact exists_1118 h0 h1 h2 h3 h4 h5
  · exact exists_1119 h0 h1 h2 h3 h4 h5
  · exact exists_1120 h0 h1 h2 h3 h4 h5
  · exact exists_1121 h0 h1 h2 h3 h4 h5
  · exact exists_1122 h0 h1 h2 h3 h4 h5
  · exact exists_1123 h0 h1 h2 h3 h4 h5
  · exact exists_1124 h0 h1 h2 h3 h4 h5
  · exact exists_1125 h0 h1 h2 h3 h4 h5
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1126 h0 h1 h2 h3 h4 h5
  · exact exists_1127 h0 h1 h2 h3 h4 h5
  · exact exists_1128 h0 h1 h2 h3 h4 h5
  · exact exists_1129 h0 h1 h2 h3 h4 h5
  · exact exists_1130 h0 h1 h2 h3 h4 h5
  · exact exists_1131 h0 h1 h2 h3 h4 h5
  · exact exists_1132 h0 h1 h2 h3 h4 h5
  · exact exists_1133 h0 h1 h2 h3 h4 h5
  · exact exists_1134 h0 h1 h2 h3 h4 h5
  · exact exists_1135 h0 h1 h2 h3 h4 h5
  · exact exists_1136 h0 h1 h2 h3 h4 h5
  · exact exists_1137 h0 h1 h2 h3 h4 h5
  · exact exists_1138 h0 h1 h2 h3 h4 h5
  · exact exists_1139 h0 h1 h2 h3 h4 h5
  · exact exists_1140 h0 h1 h2 h3 h4 h5
  · exact exists_1141 h0 h1 h2 h3 h4 h5
  · exact exists_1142 h0 h1 h2 h3 h4 h5
  · exact exists_1143 h0 h1 h2 h3 h4 h5
  · exact exists_1144 h0 h1 h2 h3 h4 h5
  · exact exists_1145 h0 h1 h2 h3 h4 h5
  · exact exists_1146 h0 h1 h2 h3 h4 h5
  · exact exists_1147 h0 h1 h2 h3 h4 h5
  · exact exists_1148 h0 h1 h2 h3 h4 h5
  · exact exists_1149 h0 h1 h2 h3 h4 h5
  · exact exists_1150 h0 h1 h2 h3 h4 h5
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1151 h0 h1 h2 h3 h4 h5
  · exact exists_1152 h0 h1 h2 h3 h4 h5
  · exact exists_1153 h0 h1 h2 h3 h4 h5
  · exact exists_1154 h0 h1 h2 h3 h4 h5
  · exact exists_1155 h0 h1 h2 h3 h4 h5
  · exact exists_1156 h0 h1 h2 h3 h4 h5
  · exact exists_1157 h0 h1 h2 h3 h4 h5
  · exact exists_1158 h0 h1 h2 h3 h4 h5
  · exact exists_1159 h0 h1 h2 h3 h4 h5
  · exact exists_1160 h0 h1 h2 h3 h4 h5
  · exact exists_1161 h0 h1 h2 h3 h4 h5
  · exact exists_1162 h0 h1 h2 h3 h4 h5
  · exact exists_1163 h0 h1 h2 h3 h4 h5
  · exact exists_1164 h0 h1 h2 h3 h4 h5
  · exact exists_1165 h0 h1 h2 h3 h4 h5
  · exact exists_1166 h0 h1 h2 h3 h4 h5
  · exact exists_1167 h0 h1 h2 h3 h4 h5
  · exact exists_1168 h0 h1 h2 h3 h4 h5
  · exact exists_1169 h0 h1 h2 h3 h4 h5
  · exact exists_1170 h0 h1 h2 h3 h4 h5
  · exact exists_1171 h0 h1 h2 h3 h4 h5
  · exact exists_1172 h0 h1 h2 h3 h4 h5
  · exact exists_1173 h0 h1 h2 h3 h4 h5
  · exact exists_1174 h0 h1 h2 h3 h4 h5
  · exact exists_1175 h0 h1 h2 h3 h4 h5
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1176 h0 h1 h2 h3 h4 h5
  · exact exists_1177 h0 h1 h2 h3 h4 h5
  · exact exists_1178 h0 h1 h2 h3 h4 h5
  · exact exists_1179 h0 h1 h2 h3 h4 h5
  · exact exists_1180 h0 h1 h2 h3 h4 h5
  · exact exists_1181 h0 h1 h2 h3 h4 h5
  · exact exists_1182 h0 h1 h2 h3 h4 h5
  · exact exists_1183 h0 h1 h2 h3 h4 h5
  · exact exists_1184 h0 h1 h2 h3 h4 h5
  · exact exists_1185 h0 h1 h2 h3 h4 h5
  · exact exists_1186 h0 h1 h2 h3 h4 h5
  · exact exists_1187 h0 h1 h2 h3 h4 h5
  · exact exists_1188 h0 h1 h2 h3 h4 h5
  · exact exists_1189 h0 h1 h2 h3 h4 h5
  · exact exists_1190 h0 h1 h2 h3 h4 h5
  · exact exists_1191 h0 h1 h2 h3 h4 h5
  · exact exists_1192 h0 h1 h2 h3 h4 h5
  · exact exists_1193 h0 h1 h2 h3 h4 h5
  · exact exists_1194 h0 h1 h2 h3 h4 h5
  · exact exists_1195 h0 h1 h2 h3 h4 h5
  · exact exists_1196 h0 h1 h2 h3 h4 h5
  · exact exists_1197 h0 h1 h2 h3 h4 h5
  · exact exists_1198 h0 h1 h2 h3 h4 h5
  · exact exists_1199 h0 h1 h2 h3 h4 h5
  · exact exists_1200 h0 h1 h2 h3 h4 h5

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0 h1 h2 h3 h4 h5
  exact block_1176_1200 n h1176 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 1200 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4 a5
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
