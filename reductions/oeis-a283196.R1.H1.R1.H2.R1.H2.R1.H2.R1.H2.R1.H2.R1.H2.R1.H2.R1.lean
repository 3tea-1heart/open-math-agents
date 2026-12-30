import OMAReductions.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283196.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1051 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1052 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1052 :=
  ⟨(9 : ℤ), (7 : ℤ), (-9 : ℤ), (29 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1053 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1053 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1054 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1054 :=
  ⟨(-3 : ℤ), (6 : ℤ), (15 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1055 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1055 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1056 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1056 :=
  ⟨(-4 : ℤ), (8 : ℤ), (24 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1057 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1057 :=
  ⟨(-6 : ℤ), (16 : ℤ), (21 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1058 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1058 :=
  ⟨(-9 : ℤ), (18 : ℤ), (22 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1059 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1059 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1060 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1060 :=
  ⟨(-8 : ℤ), (16 : ℤ), (16 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1061 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1061 :=
  ⟨(-6 : ℤ), (12 : ℤ), (16 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1062 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1062 :=
  ⟨(-10 : ℤ), (20 : ℤ), (21 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1063 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1063 :=
  ⟨(-10 : ℤ), (21 : ℤ), (21 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1064 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1064 :=
  ⟨(-6 : ℤ), (12 : ℤ), (28 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1065 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1065 :=
  ⟨(-9 : ℤ), (22 : ℤ), (22 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1066 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1066 :=
  ⟨(-8 : ℤ), (16 : ℤ), (25 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1067 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1067 :=
  ⟨(-3 : ℤ), (7 : ℤ), (15 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1068 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1068 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (31 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1069 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1069 :=
  ⟨(-10 : ℤ), (20 : ℤ), (20 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1070 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1070 :=
  ⟨(-9 : ℤ), (19 : ℤ), (22 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1071 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1071 :=
  ⟨(-7 : ℤ), (18 : ℤ), (23 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1072 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1072 :=
  ⟨(4 : ℤ), (-4 : ℤ), (-4 : ℤ), (32 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1073 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1073 :=
  ⟨(-4 : ℤ), (9 : ℤ), (24 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1074 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1074 :=
  ⟨(-9 : ℤ), (22 : ℤ), (22 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1075 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1075 :=
  ⟨(-7 : ℤ), (15 : ℤ), (15 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1076 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1076 :=
  ⟨(-1 : ℤ), (11 : ℤ), (27 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1077 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1077 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1078 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1078 :=
  ⟨(-8 : ℤ), (17 : ℤ), (25 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1079 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1079 :=
  ⟨(-3 : ℤ), (15 : ℤ), (22 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1080 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1080 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1081 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1081 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1082 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1082 :=
  ⟨(-10 : ℤ), (21 : ℤ), (21 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1083 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1083 :=
  ⟨(-8 : ℤ), (17 : ℤ), (17 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1084 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1084 :=
  ⟨(-3 : ℤ), (15 : ℤ), (15 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1085 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1085 :=
  ⟨(-10 : ℤ), (20 : ℤ), (21 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1086 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1086 :=
  ⟨(-6 : ℤ), (13 : ℤ), (16 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1087 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1087 :=
  ⟨(-6 : ℤ), (13 : ℤ), (21 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1088 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1088 :=
  ⟨(-4 : ℤ), (12 : ℤ), (12 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1089 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1089 :=
  ⟨(-8 : ℤ), (16 : ℤ), (25 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1090 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1090 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1091 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1091 :=
  ⟨(0 : ℤ), (1 : ℤ), (1 : ℤ), (33 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1092 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1092 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1093 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1093 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1094 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1094 :=
  ⟨(-6 : ℤ), (16 : ℤ), (21 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1095 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1095 :=
  ⟨(-9 : ℤ), (19 : ℤ), (22 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1096 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1096 :=
  ⟨(-10 : ℤ), (20 : ℤ), (20 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1097 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1097 :=
  ⟨(-7 : ℤ), (18 : ℤ), (18 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1098 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1098 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1099 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1099 :=
  ⟨(-8 : ℤ), (17 : ℤ), (25 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1100 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1100 :=
  ⟨(-1 : ℤ), (3 : ℤ), (27 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1101 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1101 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1102 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1102 :=
  ⟨(-2 : ℤ), (13 : ℤ), (20 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1103 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1103 :=
  ⟨(-10 : ℤ), (21 : ℤ), (21 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1104 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1104 :=
  ⟨(8 : ℤ), (0 : ℤ), (-16 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1105 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1105 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1106 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1106 :=
  ⟨(-4 : ℤ), (17 : ℤ), (24 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1107 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1107 :=
  ⟨(-1 : ℤ), (11 : ℤ), (27 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1108 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1108 :=
  ⟨(-7 : ℤ), (23 : ℤ), (23 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1109 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1109 :=
  ⟨(-3 : ℤ), (10 : ℤ), (10 : ℤ), (30 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1110 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1110 :=
  ⟨(-10 : ℤ), (20 : ℤ), (21 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1111 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1111 :=
  ⟨(-7 : ℤ), (23 : ℤ), (23 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1112 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1112 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1113 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1113 :=
  ⟨(-9 : ℤ), (22 : ℤ), (22 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1114 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1114 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1115 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1115 :=
  ⟨(-4 : ℤ), (9 : ℤ), (17 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1116 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1116 :=
  ⟨(-7 : ℤ), (23 : ℤ), (23 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1117 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1117 :=
  ⟨(-7 : ℤ), (14 : ℤ), (14 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1118 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1118 :=
  ⟨(-10 : ℤ), (21 : ℤ), (24 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1119 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1119 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (31 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1120 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1120 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1121 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1121 :=
  ⟨(-10 : ℤ), (21 : ℤ), (24 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1122 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1122 :=
  ⟨(-9 : ℤ), (19 : ℤ), (22 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1123 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1123 :=
  ⟨(-7 : ℤ), (23 : ℤ), (23 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1124 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1124 :=
  ⟨(-7 : ℤ), (15 : ℤ), (15 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1125 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1125 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1126 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1126 :=
  ⟨(-10 : ℤ), (21 : ℤ), (21 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1127 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1127 :=
  ⟨(-9 : ℤ), (18 : ℤ), (19 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1128 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1128 :=
  ⟨(-2 : ℤ), (20 : ℤ), (20 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1129 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1129 :=
  ⟨(-9 : ℤ), (18 : ℤ), (18 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1130 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1130 :=
  ⟨(-9 : ℤ), (22 : ℤ), (22 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1131 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1131 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (32 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1132 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1132 :=
  ⟨(-7 : ℤ), (23 : ℤ), (23 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1133 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1133 :=
  ⟨(-10 : ℤ), (21 : ℤ), (24 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1134 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1134 :=
  ⟨(-2 : ℤ), (4 : ℤ), (5 : ℤ), (33 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1135 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1135 :=
  ⟨(-11 : ℤ), (22 : ℤ), (23 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1136 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1136 :=
  ⟨(-4 : ℤ), (12 : ℤ), (24 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1137 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1137 :=
  ⟨(-10 : ℤ), (20 : ℤ), (21 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1138 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1138 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1139 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1139 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (31 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1140 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1140 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1141 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1141 :=
  ⟨(-8 : ℤ), (16 : ℤ), (25 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1142 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1142 :=
  ⟨(-10 : ℤ), (21 : ℤ), (24 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1143 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1143 :=
  ⟨(-11 : ℤ), (22 : ℤ), (23 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1144 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1144 :=
  ⟨(-2 : ℤ), (8 : ℤ), (20 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1145 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1145 :=
  ⟨(-9 : ℤ), (18 : ℤ), (22 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1146 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1146 :=
  ⟨(-7 : ℤ), (14 : ℤ), (15 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1147 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1147 :=
  ⟨(-8 : ℤ), (17 : ℤ), (25 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1148 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1148 :=
  ⟨(3 : ℤ), (-5 : ℤ), (-5 : ℤ), (33 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1149 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1149 :=
  ⟨(-9 : ℤ), (22 : ℤ), (22 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1150 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1150 :=
  ⟨(-11 : ℤ), (22 : ℤ), (23 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1151 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1151 :=
  ⟨(-10 : ℤ), (21 : ℤ), (21 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1152 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1152 :=
  ⟨(-8 : ℤ), (16 : ℤ), (16 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1153 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1153 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1154 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1154 :=
  ⟨(-7 : ℤ), (14 : ℤ), (30 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1155 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1155 :=
  ⟨(-1 : ℤ), (3 : ℤ), (11 : ℤ), (32 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1156 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1156 :=
  ⟨(-10 : ℤ), (20 : ℤ), (20 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1157 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1157 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1158 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1158 :=
  ⟨(-7 : ℤ), (18 : ℤ), (23 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1159 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1159 :=
  ⟨(-11 : ℤ), (22 : ℤ), (23 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1160 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1160 :=
  ⟨(-6 : ℤ), (12 : ℤ), (28 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1161 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1161 :=
  ⟨(-8 : ℤ), (16 : ℤ), (20 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1162 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1162 :=
  ⟨(-5 : ℤ), (10 : ℤ), (14 : ℤ), (29 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1163 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1163 :=
  ⟨(3 : ℤ), (3 : ℤ), (19 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1164 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1164 :=
  ⟨(-9 : ℤ), (19 : ℤ), (19 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1165 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1165 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (29 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1166 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1166 :=
  ⟨(-10 : ℤ), (20 : ℤ), (21 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1167 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1167 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (30 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1168 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1168 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (32 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1169 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1169 :=
  ⟨(-4 : ℤ), (24 : ℤ), (24 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1170 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1170 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1171 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1171 :=
  ⟨(-8 : ℤ), (17 : ℤ), (17 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1172 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1172 :=
  ⟨(-9 : ℤ), (19 : ℤ), (27 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1173 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1173 :=
  ⟨(-6 : ℤ), (16 : ℤ), (16 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1174 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1174 :=
  ⟨(-8 : ℤ), (17 : ℤ), (25 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1175 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1175 :=
  ⟨(-9 : ℤ), (19 : ℤ), (27 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1176 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1176 :=
  ⟨(-10 : ℤ), (20 : ℤ), (24 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1177 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1177 :=
  ⟨(-4 : ℤ), (12 : ℤ), (24 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1178 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1178 :=
  ⟨(-10 : ℤ), (21 : ℤ), (21 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1179 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1179 :=
  ⟨(3 : ℤ), (-5 : ℤ), (19 : ℤ), (28 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1180 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1180 :=
  ⟨(-11 : ℤ), (23 : ℤ), (23 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1181 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1181 :=
  ⟨(-10 : ℤ), (21 : ℤ), (24 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1182 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1182 :=
  ⟨(-9 : ℤ), (19 : ℤ), (22 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1183 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1183 :=
  ⟨(-11 : ℤ), (22 : ℤ), (23 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1184 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1184 :=
  ⟨(-4 : ℤ), (24 : ℤ), (24 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1185 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1185 :=
  ⟨(-8 : ℤ), (16 : ℤ), (17 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1186 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1186 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (31 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1187 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1187 :=
  ⟨(-9 : ℤ), (19 : ℤ), (27 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1188 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1188 :=
  ⟨(-11 : ℤ), (23 : ℤ), (23 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1189 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1189 :=
  ⟨(-11 : ℤ), (22 : ℤ), (22 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1190 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1190 :=
  ⟨(-7 : ℤ), (15 : ℤ), (30 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1191 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1191 :=
  ⟨(-7 : ℤ), (18 : ℤ), (23 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1192 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1192 :=
  ⟨(-2 : ℤ), (4 : ℤ), (4 : ℤ), (34 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_1193 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1193 :=
  ⟨(-9 : ℤ), (22 : ℤ), (22 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1194 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1194 :=
  ⟨(-8 : ℤ), (17 : ℤ), (20 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1195 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1195 :=
  ⟨(-11 : ℤ), (23 : ℤ), (23 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1196 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1196 :=
  ⟨(-9 : ℤ), (19 : ℤ), (27 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1197 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1197 :=
  ⟨(-10 : ℤ), (20 : ℤ), (21 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1198 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1198 :=
  ⟨(-11 : ℤ), (22 : ℤ), (23 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1199 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1199 :=
  ⟨(-7 : ℤ), (14 : ℤ), (15 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1200 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1200 :=
  ⟨(12 : ℤ), (-20 : ℤ), (-20 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176)
  exact block_1176_1200 n h1176 hN

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1200 < n → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
