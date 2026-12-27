import OMAReductions.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230040.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230040

private theorem exists_1051 : ∃ x y z : ℕ, x + y + z = 1051 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1045, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1052 : ∃ x y z : ℕ, x + y + z = 1052 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1044, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1053 : ∃ x y z : ℕ, x + y + z = 1053 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1045, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1054 : ∃ x y z : ℕ, x + y + z = 1054 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1044, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1055 : ∃ x y z : ℕ, x + y + z = 1055 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1045, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1056 : ∃ x y z : ℕ, x + y + z = 1056 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1057 : ∃ x y z : ℕ, x + y + z = 1057 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1058 : ∃ x y z : ℕ, x + y + z = 1058 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1059 : ∃ x y z : ℕ, x + y + z = 1059 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1060 : ∃ x y z : ℕ, x + y + z = 1060 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1061 : ∃ x y z : ℕ, x + y + z = 1061 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1062 : ∃ x y z : ℕ, x + y + z = 1062 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1063 : ∃ x y z : ℕ, x + y + z = 1063 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1064 : ∃ x y z : ℕ, x + y + z = 1064 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1065 : ∃ x y z : ℕ, x + y + z = 1065 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1066 : ∃ x y z : ℕ, x + y + z = 1066 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 340, 725, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1067 : ∃ x y z : ℕ, x + y + z = 1067 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 1044, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1068 : ∃ x y z : ℕ, x + y + z = 1068 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 1045, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1069 : ∃ x y z : ℕ, x + y + z = 1069 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1070 : ∃ x y z : ℕ, x + y + z = 1070 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1071 : ∃ x y z : ℕ, x + y + z = 1071 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1072 : ∃ x y z : ℕ, x + y + z = 1072 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 1029, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1073 : ∃ x y z : ℕ, x + y + z = 1073 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 120, 952, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1074 : ∃ x y z : ℕ, x + y + z = 1074 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1075 : ∃ x y z : ℕ, x + y + z = 1075 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1076 : ∃ x y z : ℕ, x + y + z = 1076 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1045, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1077 : ∃ x y z : ℕ, x + y + z = 1077 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1078 : ∃ x y z : ℕ, x + y + z = 1078 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1079 : ∃ x y z : ℕ, x + y + z = 1079 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 1029, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1080 : ∃ x y z : ℕ, x + y + z = 1080 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1081 : ∃ x y z : ℕ, x + y + z = 1081 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1082 : ∃ x y z : ℕ, x + y + z = 1082 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 72, 1009, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1083 : ∃ x y z : ℕ, x + y + z = 1083 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1084 : ∃ x y z : ℕ, x + y + z = 1084 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1082, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1085 : ∃ x y z : ℕ, x + y + z = 1085 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1082, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1086 : ∃ x y z : ℕ, x + y + z = 1086 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1087 : ∃ x y z : ℕ, x + y + z = 1087 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1082, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1088 : ∃ x y z : ℕ, x + y + z = 1088 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1082, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1089 : ∃ x y z : ℕ, x + y + z = 1089 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1087, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1090 : ∃ x y z : ℕ, x + y + z = 1090 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1087, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1091 : ∃ x y z : ℕ, x + y + z = 1091 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1092 : ∃ x y z : ℕ, x + y + z = 1092 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1087, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1093 : ∃ x y z : ℕ, x + y + z = 1093 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1087, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1094 : ∃ x y z : ℕ, x + y + z = 1094 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1095 : ∃ x y z : ℕ, x + y + z = 1095 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1096 : ∃ x y z : ℕ, x + y + z = 1096 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1097 : ∃ x y z : ℕ, x + y + z = 1097 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1098 : ∃ x y z : ℕ, x + y + z = 1098 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1099 : ∃ x y z : ℕ, x + y + z = 1099 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1100 : ∃ x y z : ℕ, x + y + z = 1100 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1101 : ∃ x y z : ℕ, x + y + z = 1101 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 260, 840, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1102 : ∃ x y z : ℕ, x + y + z = 1102 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1103 : ∃ x y z : ℕ, x + y + z = 1103 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1104 : ∃ x y z : ℕ, x + y + z = 1104 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1105 : ∃ x y z : ℕ, x + y + z = 1105 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1106 : ∃ x y z : ℕ, x + y + z = 1106 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1107 : ∃ x y z : ℕ, x + y + z = 1107 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1108 : ∃ x y z : ℕ, x + y + z = 1108 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1109 : ∃ x y z : ℕ, x + y + z = 1109 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1110 : ∃ x y z : ℕ, x + y + z = 1110 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1111 : ∃ x y z : ℕ, x + y + z = 1111 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 135, 975, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1112 : ∃ x y z : ℕ, x + y + z = 1112 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1113 : ∃ x y z : ℕ, x + y + z = 1113 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1114 : ∃ x y z : ℕ, x + y + z = 1114 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1115 : ∃ x y z : ℕ, x + y + z = 1115 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1116 : ∃ x y z : ℕ, x + y + z = 1116 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1117 : ∃ x y z : ℕ, x + y + z = 1117 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1118 : ∃ x y z : ℕ, x + y + z = 1118 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1087, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1119 : ∃ x y z : ℕ, x + y + z = 1119 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 74, 1044, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1120 : ∃ x y z : ℕ, x + y + z = 1120 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1121 : ∃ x y z : ℕ, x + y + z = 1121 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 240, 880, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1122 : ∃ x y z : ℕ, x + y + z = 1122 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1123 : ∃ x y z : ℕ, x + y + z = 1123 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1124 : ∃ x y z : ℕ, x + y + z = 1124 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1125 : ∃ x y z : ℕ, x + y + z = 1125 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1126 : ∃ x y z : ℕ, x + y + z = 1126 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1127 : ∃ x y z : ℕ, x + y + z = 1127 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1128 : ∃ x y z : ℕ, x + y + z = 1128 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1129 : ∃ x y z : ℕ, x + y + z = 1129 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1130 : ∃ x y z : ℕ, x + y + z = 1130 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1131 : ∃ x y z : ℕ, x + y + z = 1131 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 1045, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1132 : ∃ x y z : ℕ, x + y + z = 1132 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1133 : ∃ x y z : ℕ, x + y + z = 1133 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1134 : ∃ x y z : ℕ, x + y + z = 1134 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 39, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1135 : ∃ x y z : ℕ, x + y + z = 1135 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1136 : ∃ x y z : ℕ, x + y + z = 1136 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1137 : ∃ x y z : ℕ, x + y + z = 1137 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1138 : ∃ x y z : ℕ, x + y + z = 1138 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1139 : ∃ x y z : ℕ, x + y + z = 1139 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 109, 1029, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1140 : ∃ x y z : ℕ, x + y + z = 1140 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1141 : ∃ x y z : ℕ, x + y + z = 1141 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 1055, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1142 : ∃ x y z : ℕ, x + y + z = 1142 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1143 : ∃ x y z : ℕ, x + y + z = 1143 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1144 : ∃ x y z : ℕ, x + y + z = 1144 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 1094, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1145 : ∃ x y z : ℕ, x + y + z = 1145 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 47, 1097, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1146 : ∃ x y z : ℕ, x + y + z = 1146 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1147 : ∃ x y z : ℕ, x + y + z = 1147 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1148 : ∃ x y z : ℕ, x + y + z = 1148 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 1087, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1149 : ∃ x y z : ℕ, x + y + z = 1149 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 264, 884, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1150 : ∃ x y z : ℕ, x + y + z = 1150 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1151 : ∃ x y z : ℕ, x + y + z = 1151 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 175, 975, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1152 : ∃ x y z : ℕ, x + y + z = 1152 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1153 : ∃ x y z : ℕ, x + y + z = 1153 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1154 : ∃ x y z : ℕ, x + y + z = 1154 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 99, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1155 : ∃ x y z : ℕ, x + y + z = 1155 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1156 : ∃ x y z : ℕ, x + y + z = 1156 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1157 : ∃ x y z : ℕ, x + y + z = 1157 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1158 : ∃ x y z : ℕ, x + y + z = 1158 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1159 : ∃ x y z : ℕ, x + y + z = 1159 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 114, 1044, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1160 : ∃ x y z : ℕ, x + y + z = 1160 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1161 : ∃ x y z : ℕ, x + y + z = 1161 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 1075, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1162 : ∃ x y z : ℕ, x + y + z = 1162 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 74, 1087, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1163 : ∃ x y z : ℕ, x + y + z = 1163 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1164 : ∃ x y z : ℕ, x + y + z = 1164 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 109, 1054, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1165 : ∃ x y z : ℕ, x + y + z = 1165 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1166 : ∃ x y z : ℕ, x + y + z = 1166 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1164, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1167 : ∃ x y z : ℕ, x + y + z = 1167 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1164, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1168 : ∃ x y z : ℕ, x + y + z = 1168 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1169 : ∃ x y z : ℕ, x + y + z = 1169 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1164, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1170 : ∃ x y z : ℕ, x + y + z = 1170 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1164, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1171 : ∃ x y z : ℕ, x + y + z = 1171 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨2, 322, 847, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1172 : ∃ x y z : ℕ, x + y + z = 1172 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1164, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1173 : ∃ x y z : ℕ, x + y + z = 1173 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1174 : ∃ x y z : ℕ, x + y + z = 1174 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1164, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1175 : ∃ x y z : ℕ, x + y + z = 1175 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 47, 1127, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1176 : ∃ x y z : ℕ, x + y + z = 1176 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1174, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1177 : ∃ x y z : ℕ, x + y + z = 1177 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1174, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1178 : ∃ x y z : ℕ, x + y + z = 1178 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 85, 1092, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1179 : ∃ x y z : ℕ, x + y + z = 1179 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1174, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1180 : ∃ x y z : ℕ, x + y + z = 1180 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1174, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1181 : ∃ x y z : ℕ, x + y + z = 1181 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1182 : ∃ x y z : ℕ, x + y + z = 1182 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1180, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1183 : ∃ x y z : ℕ, x + y + z = 1183 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1180, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1184 : ∃ x y z : ℕ, x + y + z = 1184 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 1174, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1185 : ∃ x y z : ℕ, x + y + z = 1185 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1180, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1186 : ∃ x y z : ℕ, x + y + z = 1186 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1187 : ∃ x y z : ℕ, x + y + z = 1187 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1188 : ∃ x y z : ℕ, x + y + z = 1188 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1180, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1189 : ∃ x y z : ℕ, x + y + z = 1189 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1187, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1190 : ∃ x y z : ℕ, x + y + z = 1190 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1187, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1191 : ∃ x y z : ℕ, x + y + z = 1191 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 1150, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1192 : ∃ x y z : ℕ, x + y + z = 1192 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1187, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1193 : ∃ x y z : ℕ, x + y + z = 1193 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1187, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1194 : ∃ x y z : ℕ, x + y + z = 1194 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 1192, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1195 : ∃ x y z : ℕ, x + y + z = 1195 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 1192, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1196 : ∃ x y z : ℕ, x + y + z = 1196 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 1180, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1197 : ∃ x y z : ℕ, x + y + z = 1197 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 1192, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1198 : ∃ x y z : ℕ, x + y + z = 1198 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 1192, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1199 : ∃ x y z : ℕ, x + y + z = 1199 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 1184, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1200 : ∃ x y z : ℕ, x + y + z = 1200 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 1192, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  interval_cases n
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  exact block_1176_1200 n h1176 hN h0

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

def H2 : Prop := ∀ n : ℕ, 1200 < n → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
