import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a182481.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4200 (cases in [4051, 4200]). -/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4051 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4051 - 1) ∧ Nat.Prime (6 * k * 4051 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4052 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4052 - 1) ∧ Nat.Prime (6 * k * 4052 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4053 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4053 - 1) ∧ Nat.Prime (6 * k * 4053 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4054 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4054 - 1) ∧ Nat.Prime (6 * k * 4054 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4055 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4055 - 1) ∧ Nat.Prime (6 * k * 4055 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4056 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4056 - 1) ∧ Nat.Prime (6 * k * 4056 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4057 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4057 - 1) ∧ Nat.Prime (6 * k * 4057 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4058 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4058 - 1) ∧ Nat.Prime (6 * k * 4058 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4059 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4059 - 1) ∧ Nat.Prime (6 * k * 4059 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4060 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4060 - 1) ∧ Nat.Prime (6 * k * 4060 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4061 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4061 - 1) ∧ Nat.Prime (6 * k * 4061 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4062 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4062 - 1) ∧ Nat.Prime (6 * k * 4062 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4063 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4063 - 1) ∧ Nat.Prime (6 * k * 4063 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4064 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4064 - 1) ∧ Nat.Prime (6 * k * 4064 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4065 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4065 - 1) ∧ Nat.Prime (6 * k * 4065 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4066 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4066 - 1) ∧ Nat.Prime (6 * k * 4066 + 1) :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4067 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4067 - 1) ∧ Nat.Prime (6 * k * 4067 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4068 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4068 - 1) ∧ Nat.Prime (6 * k * 4068 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4069 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4069 - 1) ∧ Nat.Prime (6 * k * 4069 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4070 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4070 - 1) ∧ Nat.Prime (6 * k * 4070 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4071 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4071 - 1) ∧ Nat.Prime (6 * k * 4071 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4072 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4072 - 1) ∧ Nat.Prime (6 * k * 4072 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4073 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4073 - 1) ∧ Nat.Prime (6 * k * 4073 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4074 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4074 - 1) ∧ Nat.Prime (6 * k * 4074 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4075 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4075 - 1) ∧ Nat.Prime (6 * k * 4075 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4076 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4076 - 1) ∧ Nat.Prime (6 * k * 4076 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4077 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4077 - 1) ∧ Nat.Prime (6 * k * 4077 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4078 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4078 - 1) ∧ Nat.Prime (6 * k * 4078 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4079 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4079 - 1) ∧ Nat.Prime (6 * k * 4079 + 1) :=
  ⟨140, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4080 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4080 - 1) ∧ Nat.Prime (6 * k * 4080 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4081 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4081 - 1) ∧ Nat.Prime (6 * k * 4081 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4082 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4082 - 1) ∧ Nat.Prime (6 * k * 4082 + 1) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4083 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4083 - 1) ∧ Nat.Prime (6 * k * 4083 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4084 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4084 - 1) ∧ Nat.Prime (6 * k * 4084 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4085 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4085 - 1) ∧ Nat.Prime (6 * k * 4085 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4086 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4086 - 1) ∧ Nat.Prime (6 * k * 4086 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4087 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4087 - 1) ∧ Nat.Prime (6 * k * 4087 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4088 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4088 - 1) ∧ Nat.Prime (6 * k * 4088 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4089 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4089 - 1) ∧ Nat.Prime (6 * k * 4089 + 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4090 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4090 - 1) ∧ Nat.Prime (6 * k * 4090 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4091 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4091 - 1) ∧ Nat.Prime (6 * k * 4091 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4092 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4092 - 1) ∧ Nat.Prime (6 * k * 4092 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4093 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4093 - 1) ∧ Nat.Prime (6 * k * 4093 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4094 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4094 - 1) ∧ Nat.Prime (6 * k * 4094 + 1) :=
  ⟨72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4095 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4095 - 1) ∧ Nat.Prime (6 * k * 4095 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4096 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4096 - 1) ∧ Nat.Prime (6 * k * 4096 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4097 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4097 - 1) ∧ Nat.Prime (6 * k * 4097 + 1) :=
  ⟨110, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4098 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4098 - 1) ∧ Nat.Prime (6 * k * 4098 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4099 - 1) ∧ Nat.Prime (6 * k * 4099 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4100 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4100 - 1) ∧ Nat.Prime (6 * k * 4100 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4101 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4101 - 1) ∧ Nat.Prime (6 * k * 4101 + 1) :=
  ⟨68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4102 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4102 - 1) ∧ Nat.Prime (6 * k * 4102 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4103 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4103 - 1) ∧ Nat.Prime (6 * k * 4103 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4104 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4104 - 1) ∧ Nat.Prime (6 * k * 4104 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4105 - 1) ∧ Nat.Prime (6 * k * 4105 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4106 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4106 - 1) ∧ Nat.Prime (6 * k * 4106 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4107 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4107 - 1) ∧ Nat.Prime (6 * k * 4107 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4108 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4108 - 1) ∧ Nat.Prime (6 * k * 4108 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4109 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4109 - 1) ∧ Nat.Prime (6 * k * 4109 + 1) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4110 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4110 - 1) ∧ Nat.Prime (6 * k * 4110 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4111 - 1) ∧ Nat.Prime (6 * k * 4111 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4112 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4112 - 1) ∧ Nat.Prime (6 * k * 4112 + 1) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4113 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4113 - 1) ∧ Nat.Prime (6 * k * 4113 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4114 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4114 - 1) ∧ Nat.Prime (6 * k * 4114 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4115 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4115 - 1) ∧ Nat.Prime (6 * k * 4115 + 1) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4116 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4116 - 1) ∧ Nat.Prime (6 * k * 4116 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4117 - 1) ∧ Nat.Prime (6 * k * 4117 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4118 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4118 - 1) ∧ Nat.Prime (6 * k * 4118 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4119 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4119 - 1) ∧ Nat.Prime (6 * k * 4119 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4120 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4120 - 1) ∧ Nat.Prime (6 * k * 4120 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4121 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4121 - 1) ∧ Nat.Prime (6 * k * 4121 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4122 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4122 - 1) ∧ Nat.Prime (6 * k * 4122 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4123 - 1) ∧ Nat.Prime (6 * k * 4123 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4124 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4124 - 1) ∧ Nat.Prime (6 * k * 4124 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4125 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4125 - 1) ∧ Nat.Prime (6 * k * 4125 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4126 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4126 - 1) ∧ Nat.Prime (6 * k * 4126 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4127 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4127 - 1) ∧ Nat.Prime (6 * k * 4127 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4128 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4128 - 1) ∧ Nat.Prime (6 * k * 4128 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4129 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4129 - 1) ∧ Nat.Prime (6 * k * 4129 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4130 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4130 - 1) ∧ Nat.Prime (6 * k * 4130 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4131 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4131 - 1) ∧ Nat.Prime (6 * k * 4131 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4132 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4132 - 1) ∧ Nat.Prime (6 * k * 4132 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4133 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4133 - 1) ∧ Nat.Prime (6 * k * 4133 + 1) :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4134 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4134 - 1) ∧ Nat.Prime (6 * k * 4134 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4135 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4135 - 1) ∧ Nat.Prime (6 * k * 4135 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4136 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4136 - 1) ∧ Nat.Prime (6 * k * 4136 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4137 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4137 - 1) ∧ Nat.Prime (6 * k * 4137 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4138 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4138 - 1) ∧ Nat.Prime (6 * k * 4138 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4139 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4139 - 1) ∧ Nat.Prime (6 * k * 4139 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4140 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4140 - 1) ∧ Nat.Prime (6 * k * 4140 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4141 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4141 - 1) ∧ Nat.Prime (6 * k * 4141 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4142 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4142 - 1) ∧ Nat.Prime (6 * k * 4142 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4143 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4143 - 1) ∧ Nat.Prime (6 * k * 4143 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4144 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4144 - 1) ∧ Nat.Prime (6 * k * 4144 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4145 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4145 - 1) ∧ Nat.Prime (6 * k * 4145 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4146 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4146 - 1) ∧ Nat.Prime (6 * k * 4146 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4147 - 1) ∧ Nat.Prime (6 * k * 4147 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4148 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4148 - 1) ∧ Nat.Prime (6 * k * 4148 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4149 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4149 - 1) ∧ Nat.Prime (6 * k * 4149 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4150 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4150 - 1) ∧ Nat.Prime (6 * k * 4150 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4151 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4151 - 1) ∧ Nat.Prime (6 * k * 4151 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4152 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4152 - 1) ∧ Nat.Prime (6 * k * 4152 + 1) :=
  ⟨74, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4153 - 1) ∧ Nat.Prime (6 * k * 4153 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4154 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4154 - 1) ∧ Nat.Prime (6 * k * 4154 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4155 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4155 - 1) ∧ Nat.Prime (6 * k * 4155 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4156 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4156 - 1) ∧ Nat.Prime (6 * k * 4156 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4157 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4157 - 1) ∧ Nat.Prime (6 * k * 4157 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4158 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4158 - 1) ∧ Nat.Prime (6 * k * 4158 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4159 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4159 - 1) ∧ Nat.Prime (6 * k * 4159 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4160 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4160 - 1) ∧ Nat.Prime (6 * k * 4160 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4161 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4161 - 1) ∧ Nat.Prime (6 * k * 4161 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4162 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4162 - 1) ∧ Nat.Prime (6 * k * 4162 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4163 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4163 - 1) ∧ Nat.Prime (6 * k * 4163 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4164 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4164 - 1) ∧ Nat.Prime (6 * k * 4164 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4165 - 1) ∧ Nat.Prime (6 * k * 4165 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4166 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4166 - 1) ∧ Nat.Prime (6 * k * 4166 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4167 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4167 - 1) ∧ Nat.Prime (6 * k * 4167 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4168 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4168 - 1) ∧ Nat.Prime (6 * k * 4168 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4169 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4169 - 1) ∧ Nat.Prime (6 * k * 4169 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4170 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4170 - 1) ∧ Nat.Prime (6 * k * 4170 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4171 - 1) ∧ Nat.Prime (6 * k * 4171 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4172 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4172 - 1) ∧ Nat.Prime (6 * k * 4172 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4173 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4173 - 1) ∧ Nat.Prime (6 * k * 4173 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4174 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4174 - 1) ∧ Nat.Prime (6 * k * 4174 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4175 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4175 - 1) ∧ Nat.Prime (6 * k * 4175 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4176 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4176 - 1) ∧ Nat.Prime (6 * k * 4176 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4177 - 1) ∧ Nat.Prime (6 * k * 4177 + 1) :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4178 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4178 - 1) ∧ Nat.Prime (6 * k * 4178 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4179 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4179 - 1) ∧ Nat.Prime (6 * k * 4179 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4180 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4180 - 1) ∧ Nat.Prime (6 * k * 4180 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4181 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4181 - 1) ∧ Nat.Prime (6 * k * 4181 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4182 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4182 - 1) ∧ Nat.Prime (6 * k * 4182 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4183 - 1) ∧ Nat.Prime (6 * k * 4183 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4184 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4184 - 1) ∧ Nat.Prime (6 * k * 4184 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4185 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4185 - 1) ∧ Nat.Prime (6 * k * 4185 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4186 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4186 - 1) ∧ Nat.Prime (6 * k * 4186 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4187 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4187 - 1) ∧ Nat.Prime (6 * k * 4187 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4188 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4188 - 1) ∧ Nat.Prime (6 * k * 4188 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4189 - 1) ∧ Nat.Prime (6 * k * 4189 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4190 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4190 - 1) ∧ Nat.Prime (6 * k * 4190 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4191 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4191 - 1) ∧ Nat.Prime (6 * k * 4191 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4192 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4192 - 1) ∧ Nat.Prime (6 * k * 4192 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4193 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4193 - 1) ∧ Nat.Prime (6 * k * 4193 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4194 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4194 - 1) ∧ Nat.Prime (6 * k * 4194 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4195 - 1) ∧ Nat.Prime (6 * k * 4195 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4196 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4196 - 1) ∧ Nat.Prime (6 * k * 4196 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4197 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4197 - 1) ∧ Nat.Prime (6 * k * 4197 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4198 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4198 - 1) ∧ Nat.Prime (6 * k * 4198 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4199 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4199 - 1) ∧ Nat.Prime (6 * k * 4199 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4200 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4200 - 1) ∧ Nat.Prime (6 * k * 4200 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩

private theorem block_4051_4075 (n : ℕ) (hlo : 4051 ≤ n) (hhi : n ≤ 4075) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4051
  · exact exists_4052
  · exact exists_4053
  · exact exists_4054
  · exact exists_4055
  · exact exists_4056
  · exact exists_4057
  · exact exists_4058
  · exact exists_4059
  · exact exists_4060
  · exact exists_4061
  · exact exists_4062
  · exact exists_4063
  · exact exists_4064
  · exact exists_4065
  · exact exists_4066
  · exact exists_4067
  · exact exists_4068
  · exact exists_4069
  · exact exists_4070
  · exact exists_4071
  · exact exists_4072
  · exact exists_4073
  · exact exists_4074
  · exact exists_4075
private theorem block_4076_4100 (n : ℕ) (hlo : 4076 ≤ n) (hhi : n ≤ 4100) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4076
  · exact exists_4077
  · exact exists_4078
  · exact exists_4079
  · exact exists_4080
  · exact exists_4081
  · exact exists_4082
  · exact exists_4083
  · exact exists_4084
  · exact exists_4085
  · exact exists_4086
  · exact exists_4087
  · exact exists_4088
  · exact exists_4089
  · exact exists_4090
  · exact exists_4091
  · exact exists_4092
  · exact exists_4093
  · exact exists_4094
  · exact exists_4095
  · exact exists_4096
  · exact exists_4097
  · exact exists_4098
  · exact exists_4099
  · exact exists_4100
private theorem block_4101_4125 (n : ℕ) (hlo : 4101 ≤ n) (hhi : n ≤ 4125) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4101
  · exact exists_4102
  · exact exists_4103
  · exact exists_4104
  · exact exists_4105
  · exact exists_4106
  · exact exists_4107
  · exact exists_4108
  · exact exists_4109
  · exact exists_4110
  · exact exists_4111
  · exact exists_4112
  · exact exists_4113
  · exact exists_4114
  · exact exists_4115
  · exact exists_4116
  · exact exists_4117
  · exact exists_4118
  · exact exists_4119
  · exact exists_4120
  · exact exists_4121
  · exact exists_4122
  · exact exists_4123
  · exact exists_4124
  · exact exists_4125
private theorem block_4126_4150 (n : ℕ) (hlo : 4126 ≤ n) (hhi : n ≤ 4150) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4126
  · exact exists_4127
  · exact exists_4128
  · exact exists_4129
  · exact exists_4130
  · exact exists_4131
  · exact exists_4132
  · exact exists_4133
  · exact exists_4134
  · exact exists_4135
  · exact exists_4136
  · exact exists_4137
  · exact exists_4138
  · exact exists_4139
  · exact exists_4140
  · exact exists_4141
  · exact exists_4142
  · exact exists_4143
  · exact exists_4144
  · exact exists_4145
  · exact exists_4146
  · exact exists_4147
  · exact exists_4148
  · exact exists_4149
  · exact exists_4150
private theorem block_4151_4175 (n : ℕ) (hlo : 4151 ≤ n) (hhi : n ≤ 4175) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4151
  · exact exists_4152
  · exact exists_4153
  · exact exists_4154
  · exact exists_4155
  · exact exists_4156
  · exact exists_4157
  · exact exists_4158
  · exact exists_4159
  · exact exists_4160
  · exact exists_4161
  · exact exists_4162
  · exact exists_4163
  · exact exists_4164
  · exact exists_4165
  · exact exists_4166
  · exact exists_4167
  · exact exists_4168
  · exact exists_4169
  · exact exists_4170
  · exact exists_4171
  · exact exists_4172
  · exact exists_4173
  · exact exists_4174
  · exact exists_4175
private theorem block_4176_4200 (n : ℕ) (hlo : 4176 ≤ n) (hhi : n ≤ 4200) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4176
  · exact exists_4177
  · exact exists_4178
  · exact exists_4179
  · exact exists_4180
  · exact exists_4181
  · exact exists_4182
  · exact exists_4183
  · exact exists_4184
  · exact exists_4185
  · exact exists_4186
  · exact exists_4187
  · exact exists_4188
  · exact exists_4189
  · exact exists_4190
  · exact exists_4191
  · exact exists_4192
  · exact exists_4193
  · exact exists_4194
  · exact exists_4195
  · exact exists_4196
  · exact exists_4197
  · exact exists_4198
  · exact exists_4199
  · exact exists_4200

private theorem of_range (n : ℕ) (hlo : 4051 ≤ n) (hN : n ≤ 4200) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  rcases Nat.lt_or_ge n 4076 with h4076 | h4076
  · exact block_4051_4075 n hlo (Nat.lt_succ_iff.mp h4076)
  rcases Nat.lt_or_ge n 4101 with h4101 | h4101
  · exact block_4076_4100 n h4076 (Nat.lt_succ_iff.mp h4101)
  rcases Nat.lt_or_ge n 4126 with h4126 | h4126
  · exact block_4101_4125 n h4101 (Nat.lt_succ_iff.mp h4126)
  rcases Nat.lt_or_ge n 4151 with h4151 | h4151
  · exact block_4126_4150 n h4126 (Nat.lt_succ_iff.mp h4151)
  rcases Nat.lt_or_ge n 4176 with h4176 | h4176
  · exact block_4151_4175 n h4151 (Nat.lt_succ_iff.mp h4176)
  exact block_4176_4200 n h4176 hN

def H1 : Prop := ∀ n : ℕ, 4050 < n → n ≤ 4200 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 4200 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
