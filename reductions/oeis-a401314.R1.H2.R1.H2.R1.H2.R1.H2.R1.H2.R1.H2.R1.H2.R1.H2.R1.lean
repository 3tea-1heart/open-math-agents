import OMAReductions.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_2051 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2051) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4102 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2052 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2052) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4104 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2053 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2053) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4106 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2054 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2054) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4108 = 4390) (by decide : step^[15] 4390 = 782)) (by decide : step^[15] 782 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2055 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2055) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4110 = 7) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2056 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2056) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4112 = 1098) (by decide : step^[15] 1098 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2057 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2057) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4114 = 91) (by decide : step^[15] 91 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2058 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2058) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4116 = 52762) (by decide : step^[15] 52762 = 4697)) (by decide : step^[15] 4697 = 10042)) (by decide : step^[15] 10042 = 5366)) (by decide : step^[15] 5366 = 119)) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2059 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2059) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4118 = 7) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2060 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2060) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4120 = 1102) (by decide : step^[15] 1102 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2061 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2061) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4122 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2062 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2062) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4124 = 1102) (by decide : step^[15] 1102 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2063 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2063) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4126 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2064 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2064) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4128 = 1103) (by decide : step^[15] 1103 = 56590)) (by decide : step^[15] 56590 = 15110)) (by decide : step^[15] 15110 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2065 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2065) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4130 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2066 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2066) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4132 = 8828) (by decide : step^[15] 8828 = 9430)) (by decide : step^[15] 9430 = 5038)) (by decide : step^[15] 5038 = 5386)) (by decide : step^[15] 5386 = 722)) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2067 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2067) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4134 = 368) (by decide : step^[15] 368 = 4738)) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2068 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2068) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4136 = 368) (by decide : step^[15] 368 = 4738)) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2069 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2069) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4138 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2070 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2070) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4140 = 4426) (by decide : step^[15] 4426 = 4738)) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2071 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2071) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4142 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2072 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2072) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4144 = 4427) (by decide : step^[15] 4427 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2073 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2073) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4146 = 2218) (by decide : step^[9] 2218 = 2))⟩
private theorem exists_2074 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2074) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4148 = 184) (by decide : step^[9] 184 = 2))⟩
private theorem exists_2075 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2075) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4150 = 4434) (by decide : step^[15] 4434 = 9476)) (by decide : step^[15] 9476 = 5062)) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2076 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2076) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4152 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2077 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2077) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4154 = 185) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2078 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2078) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4156 = 53278) (by decide : step^[15] 53278 = 4742)) (by decide : step^[15] 4742 = 5074)) (by decide : step^[15] 5074 = 5422)) (by decide : step^[15] 5422 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_2079 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2079) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4158 = 4442) (by decide : step^[15] 4442 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2080 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2080) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4160 = 2222) (by decide : step^[15] 2222 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2081 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2081) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4162 = 185) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2082 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2082) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4164 = 53378) (by decide : step^[15] 53378 = 28510)) (by decide : step^[15] 28510 = 2537)) (by decide : step^[15] 2537 = 5422)) (by decide : step^[15] 5422 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_2083 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2083) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4166 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2084 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2084) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4168 = 4454) (by decide : step^[15] 4454 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2085 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2085) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4170 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2086 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2086) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4172 = 2230) (by decide : step^[15] 2230 = 2384)) (by decide : step^[15] 2384 = 318)) (by decide : step^[15] 318 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2087 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2087) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4174 = 4462) (by decide : step^[15] 4462 = 9538)) (by decide : step^[15] 9538 = 1274)) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2088 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2088) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4176 = 26770) (by decide : step^[15] 26770 = 2382)) (by decide : step^[15] 2382 = 2546)) (by decide : step^[15] 2546 = 113)) (by decide : step^[5] 113 = 2))⟩
private theorem exists_2089 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2089) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4178 = 2232) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_2090 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2090) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4180 = 107162) (by decide : step^[15] 107162 = 9537)) (by decide : step^[15] 9537 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2091 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2091) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4182 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2092 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2092) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4184 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2093 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2093) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4186 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2094 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2094) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4188 = 2237) (by decide : step^[15] 2237 = 597)) (by decide : step^[15] 597 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2095 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2095) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4190 = 2238) (by decide : step^[15] 2238 = 4786)) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2096 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2096) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4192 = 2240) (by decide : step^[15] 2240 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_2097 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2097) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4194 = 93) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2098 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2098) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4196 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2099 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2099) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4198 = 374) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2100 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2100) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4200 = 93) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2101 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2101) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4202 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2102 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2102) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4204 = 374) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2103 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2103) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4206 = 8990) (by decide : step^[15] 8990 = 800)) (by decide : step^[15] 800 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2104 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2104) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4208 = 107890) (by decide : step^[15] 107890 = 2400)) (by decide : step^[15] 2400 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2105 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2105) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4210 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2106 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2106) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4212 = 4499) (by decide : step^[15] 4499 = 9611)) (by decide : step^[15] 9611 = 855)) (by decide : step^[15] 855 = 914)) (by decide : step^[15] 914 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2107 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2107) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4214 = 2254) (by decide : step^[15] 2254 = 2409)) (by decide : step^[15] 2409 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2108 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2108) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4216 = 188) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2109 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2109) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4218 = 754) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2110 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2110) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4220 = 4508) (by decide : step^[15] 4508 = 602)) (by decide : step^[8] 602 = 2))⟩
private theorem exists_2111 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2111) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4222 = 9022) (by decide : step^[15] 9022 = 9636)) (by decide : step^[15] 9636 = 10294)) (by decide : step^[15] 10294 = 10995)) (by decide : step^[15] 10995 = 11742)) (by decide : step^[15] 11742 = 25082)) (by decide : step^[15] 25082 = 2232)) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_2112 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2112) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4224 = 564) (by decide : step^[15] 564 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_2113 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2113) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4226 = 2266) (by decide : step^[15] 2266 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2114 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2114) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4228 = 2258) (by decide : step^[15] 2258 = 100)) (by decide : step^[9] 100 = 2))⟩
private theorem exists_2115 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2115) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4230 = 377) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2116 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2116) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4232 = 377) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2117 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2117) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4234 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2118 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2118) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4236 = 4526) (by decide : step^[15] 4526 = 201)) (by decide : step^[10] 201 = 2))⟩
private theorem exists_2119 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2119) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4238 = 2264) (by decide : step^[15] 2264 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_2120 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2120) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4240 = 4534) (by decide : step^[15] 4534 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_2121 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2121) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4242 = 9070) (by decide : step^[15] 9070 = 807)) (by decide : step^[15] 807 = 3454)) (by decide : step^[15] 3454 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_2122 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2122) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4244 = 4533) (by decide : step^[15] 4533 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2123 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2123) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4246 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2124 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2124) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4248 = 23) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2125 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2125) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4250 = 190) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2126 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2126) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4252 = 1135) (by decide : step^[15] 1135 = 2426)) (by decide : step^[15] 2426 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_2127 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2127) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4254 = 189) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2128 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2128) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4256 = 47) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2129 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2129) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4258 = 190) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2130 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2130) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4260 = 189) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2131 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2131) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4262 = 379) (by decide : step^[15] 379 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2132 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2132) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4264 = 379) (by decide : step^[15] 379 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2133 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2133) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4266 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2134 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2134) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4268 = 1140) (by decide : step^[15] 1140 = 609)) (by decide : step^[15] 609 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2135 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2135) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4270 = 95) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2136 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2136) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4272 = 570) (by decide : step^[15] 570 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2137 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2137) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4274 = 95) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2138 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2138) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4276 = 4570) (by decide : step^[15] 4570 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2139 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2139) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4278 = 4571) (by decide : step^[15] 4571 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_2140 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2140) = 2 :=
  ⟨13, by decide⟩
private theorem exists_2141 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2141) = 2 :=
  ⟨14, by decide⟩
private theorem exists_2142 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2142) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4284 = 109834) (by decide : step^[15] 109834 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2143 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2143) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4286 = 381) (by decide : step^[15] 381 = 2450)) (by decide : step^[15] 2450 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2144 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2144) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4288 = 95) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2145 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2145) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4290 = 2294) (by decide : step^[15] 2294 = 614)) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2146 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2146) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4292 = 2292) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2147 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2147) = 2 :=
  ⟨14, by decide⟩
private theorem exists_2148 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2148) = 2 :=
  ⟨13, by decide⟩
private theorem exists_2149 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2149) = 2 :=
  ⟨14, by decide⟩
private theorem exists_2150 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2150) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4300 = 191) (by decide : step^[15] 191 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2151 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2151) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4302 = 4596) (by decide : step^[15] 4596 = 117826)) (by decide : step^[15] 117826 = 2621)) (by decide : step^[15] 2621 = 1400)) (by decide : step^[15] 1400 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2152 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2152) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4304 = 1149) (by decide : step^[15] 1149 = 29482)) (by decide : step^[15] 29482 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2153 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2153) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4306 = 383) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_2154 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2154) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4308 = 9203) (by decide : step^[15] 9203 = 4914)) (by decide : step^[15] 4914 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2155 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2155) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4310 = 2303) (by decide : step^[15] 2303 = 236194)) (by decide : step^[15] 236194 = 504466)) (by decide : step^[15] 504466 = 134678)) (by decide : step^[15] 134678 = 71914)) (by decide : step^[15] 71914 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_2156 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2156) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4312 = 1154) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2157 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2157) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4314 = 384) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_2158 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2158) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4316 = 1154) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2159 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2159) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4318 = 4613) (by decide : step^[15] 4613 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2160 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2160) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4320 = 4616) (by decide : step^[15] 4616 = 2470)) (by decide : step^[15] 2470 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2161 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2161) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4322 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2162 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2162) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4324 = 578) (by decide : step^[15] 578 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2163 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2163) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4326 = 96) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2164 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2164) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4328 = 96) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2165 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2165) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4330 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2166 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2166) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4332 = 96) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2167 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2167) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4334 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2168 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2168) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4336 = 96) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2169 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2169) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4338 = 2318) (by decide : step^[15] 2318 = 2482)) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2170 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2170) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4340 = 2318) (by decide : step^[15] 2318 = 2482)) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2171 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2171) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4342 = 4642) (by decide : step^[15] 4642 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2172 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2172) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4344 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2173 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2173) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4346 = 193) (by decide : step^[15] 193 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2174 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2174) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4348 = 580) (by decide : step^[15] 580 = 14902)) (by decide : step^[15] 14902 = 31832)) (by decide : step^[15] 31832 = 4250)) (by decide : step^[15] 4250 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2175 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2175) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4350 = 9294) (by decide : step^[15] 9294 = 827)) (by decide : step^[15] 827 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_2176 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2176) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4352 = 581) (by decide : step^[15] 581 = 311)) (by decide : step^[15] 311 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2177 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2177) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4354 = 48) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2178 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2178) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4356 = 48) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2179 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2179) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4358 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2180 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2180) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4360 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2181 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2181) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4362 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2182 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2182) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4364 = 194) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2183 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2183) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4366 = 194) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2184 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2184) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4368 = 194) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2185 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2185) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4370 = 4670) (by decide : step^[15] 4670 = 4990)) (by decide : step^[15] 4990 = 10661)) (by decide : step^[15] 10661 = 474)) (by decide : step^[15] 474 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_2186 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2186) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4372 = 56042) (by decide : step^[15] 56042 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2187 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2187) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4374 = 4678) (by decide : step^[15] 4678 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2188 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2188) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4376 = 4678) (by decide : step^[15] 4678 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2189 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2189) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4378 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2190 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2190) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4380 = 28078) (by decide : step^[15] 28078 = 1250)) (by decide : step^[15] 1250 = 2))⟩
private theorem exists_2191 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2191) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4382 = 2342) (by decide : step^[15] 2342 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2192 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2192) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4384 = 1174) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2193 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2193) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4386 = 195) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2194 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2194) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4388 = 390) (by decide : step^[15] 390 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2195 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2195) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4390 = 782) (by decide : step^[15] 782 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2196 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2196) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4392 = 2346) (by decide : step^[15] 2346 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2197 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2197) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4394 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2198 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2198) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4396 = 4697) (by decide : step^[15] 4697 = 10042)) (by decide : step^[15] 10042 = 5366)) (by decide : step^[15] 5366 = 119)) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2199 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2199) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4398 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2200 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2200) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4400 = 1175) (by decide : step^[15] 1175 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩

private theorem block_2051_2075 (n : ℕ) (hlo : 2051 ≤ n) (hhi : n ≤ 2075) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
private theorem block_2076_2100 (n : ℕ) (hlo : 2076 ≤ n) (hhi : n ≤ 2100) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
private theorem block_2101_2125 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2125) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
  · exact exists_2119
  · exact exists_2120
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
private theorem block_2126_2150 (n : ℕ) (hlo : 2126 ≤ n) (hhi : n ≤ 2150) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150
private theorem block_2151_2175 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2175) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
  · exact exists_2174
  · exact exists_2175
private theorem block_2176_2200 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n ≤ 2200) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
  · exact exists_2199
  · exact exists_2200

private theorem of_range (n : ℕ) (hlo : 2051 ≤ n) (hN : n ≤ 2200) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  rcases Nat.lt_or_ge n 2076 with h2076 | h2076
  · exact block_2051_2075 n hlo (Nat.lt_succ_iff.mp h2076)
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact block_2076_2100 n h2076 (Nat.lt_succ_iff.mp h2101)
  rcases Nat.lt_or_ge n 2126 with h2126 | h2126
  · exact block_2101_2125 n h2101 (Nat.lt_succ_iff.mp h2126)
  rcases Nat.lt_or_ge n 2151 with h2151 | h2151
  · exact block_2126_2150 n h2126 (Nat.lt_succ_iff.mp h2151)
  rcases Nat.lt_or_ge n 2176 with h2176 | h2176
  · exact block_2151_2175 n h2151 (Nat.lt_succ_iff.mp h2176)
  exact block_2176_2200 n h2176 hN

def H1 : Prop := ∀ n : ℕ, 2050 < n → n ≤ 2200 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 2200 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
