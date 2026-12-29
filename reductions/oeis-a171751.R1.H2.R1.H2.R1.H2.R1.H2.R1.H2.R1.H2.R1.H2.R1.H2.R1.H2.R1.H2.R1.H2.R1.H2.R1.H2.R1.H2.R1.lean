import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5170 (cases in [5021, 5170]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5021 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5021 ∧ (5021 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5022 ∧ (5022 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5023 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5023 ∧ (5023 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5024 ∧ (5024 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5025 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5025 ∧ (5025 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5026 ∧ (5026 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5027 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5027 ∧ (5027 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5028 ∧ (5028 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5029 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5029 ∧ (5029 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5030 ∧ (5030 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5031 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5031 ∧ (5031 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5032 ∧ (5032 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5033 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5033 ∧ (5033 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5034 ∧ (5034 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5035 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5035 ∧ (5035 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5036 ∧ (5036 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5037 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5037 ∧ (5037 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5038 ∧ (5038 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5039 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5039 ∧ (5039 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5040 ∧ (5040 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5041 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5041 ∧ (5041 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5042 ∧ (5042 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5043 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5043 ∧ (5043 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5044 ∧ (5044 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5045 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5045 ∧ (5045 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5046 ∧ (5046 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5047 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5047 ∧ (5047 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5048 ∧ (5048 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5049 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5049 ∧ (5049 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5050 ∧ (5050 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5051 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5051 ∧ (5051 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5052 ∧ (5052 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5053 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5053 ∧ (5053 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5054 ∧ (5054 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5055 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5055 ∧ (5055 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5056 ∧ (5056 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5057 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5057 ∧ (5057 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5058 ∧ (5058 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5059 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5059 ∧ (5059 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5060 ∧ (5060 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5061 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5061 ∧ (5061 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5062 ∧ (5062 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5063 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5063 ∧ (5063 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5064 ∧ (5064 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5065 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5065 ∧ (5065 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5066 ∧ (5066 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5067 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5067 ∧ (5067 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5068 ∧ (5068 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5069 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5069 ∧ (5069 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5070 ∧ (5070 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5071 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5071 ∧ (5071 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5072 ∧ (5072 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5073 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5073 ∧ (5073 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5074 ∧ (5074 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5075 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5075 ∧ (5075 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5076 ∧ (5076 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5077 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5077 ∧ (5077 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5078 ∧ (5078 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5079 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5079 ∧ (5079 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5080 ∧ (5080 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5081 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5081 ∧ (5081 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5082 ∧ (5082 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5083 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5083 ∧ (5083 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5084 ∧ (5084 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5085 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5085 ∧ (5085 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5086 ∧ (5086 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5087 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5087 ∧ (5087 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5088 ∧ (5088 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5089 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5089 ∧ (5089 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5090 ∧ (5090 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5091 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5091 ∧ (5091 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5092 ∧ (5092 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5093 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5093 ∧ (5093 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5094 ∧ (5094 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5095 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5095 ∧ (5095 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5096 ∧ (5096 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5097 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5097 ∧ (5097 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5098 ∧ (5098 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5099 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5099 ∧ (5099 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5100 ∧ (5100 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5101 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5101 ∧ (5101 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5102 ∧ (5102 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5103 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5103 ∧ (5103 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5104 ∧ (5104 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5105 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5105 ∧ (5105 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5106 ∧ (5106 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5107 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5107 ∧ (5107 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5108 ∧ (5108 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5109 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5109 ∧ (5109 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5110 ∧ (5110 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5111 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5111 ∧ (5111 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5112 ∧ (5112 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5113 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5113 ∧ (5113 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5114 ∧ (5114 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5115 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5115 ∧ (5115 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5116 ∧ (5116 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5117 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5117 ∧ (5117 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5118 ∧ (5118 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5119 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5119 ∧ (5119 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5120 ∧ (5120 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5121 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5121 ∧ (5121 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5122 ∧ (5122 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5123 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5123 ∧ (5123 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5124 ∧ (5124 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5125 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5125 ∧ (5125 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5126 ∧ (5126 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5127 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5127 ∧ (5127 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5128 ∧ (5128 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5129 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5129 ∧ (5129 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5130 ∧ (5130 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5131 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5131 ∧ (5131 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5132 ∧ (5132 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5133 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5133 ∧ (5133 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5134 ∧ (5134 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5135 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5135 ∧ (5135 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5136 ∧ (5136 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5137 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5137 ∧ (5137 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5138 ∧ (5138 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5139 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5139 ∧ (5139 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5140 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5140 ∧ (5140 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5141 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5141 ∧ (5141 * k + 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5142 ∧ (5142 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5143 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5143 ∧ (5143 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5144 ∧ (5144 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5145 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5145 ∧ (5145 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5146 ∧ (5146 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5147 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5147 ∧ (5147 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5148 ∧ (5148 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5149 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5149 ∧ (5149 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5150 ∧ (5150 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5151 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5151 ∧ (5151 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5152 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5152 ∧ (5152 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5153 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5153 ∧ (5153 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5154 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5154 ∧ (5154 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5155 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5155 ∧ (5155 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5156 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5156 ∧ (5156 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5157 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5157 ∧ (5157 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5158 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5158 ∧ (5158 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5159 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5159 ∧ (5159 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5160 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5160 ∧ (5160 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5161 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5161 ∧ (5161 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5162 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5162 ∧ (5162 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5163 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5163 ∧ (5163 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5164 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5164 ∧ (5164 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5165 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5165 ∧ (5165 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5166 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5166 ∧ (5166 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5167 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5167 ∧ (5167 * k + 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5168 ∧ (5168 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5169 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5169 ∧ (5169 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5170 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5170 ∧ (5170 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_5021_5045 (n : ℕ) (hlo : 5021 ≤ n) (hhi : n ≤ 5045) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_5021
  · exact exists_5022
  · exact exists_5023
  · exact exists_5024
  · exact exists_5025
  · exact exists_5026
  · exact exists_5027
  · exact exists_5028
  · exact exists_5029
  · exact exists_5030
  · exact exists_5031
  · exact exists_5032
  · exact exists_5033
  · exact exists_5034
  · exact exists_5035
  · exact exists_5036
  · exact exists_5037
  · exact exists_5038
  · exact exists_5039
  · exact exists_5040
  · exact exists_5041
  · exact exists_5042
  · exact exists_5043
  · exact exists_5044
  · exact exists_5045
private theorem block_5046_5070 (n : ℕ) (hlo : 5046 ≤ n) (hhi : n ≤ 5070) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_5046
  · exact exists_5047
  · exact exists_5048
  · exact exists_5049
  · exact exists_5050
  · exact exists_5051
  · exact exists_5052
  · exact exists_5053
  · exact exists_5054
  · exact exists_5055
  · exact exists_5056
  · exact exists_5057
  · exact exists_5058
  · exact exists_5059
  · exact exists_5060
  · exact exists_5061
  · exact exists_5062
  · exact exists_5063
  · exact exists_5064
  · exact exists_5065
  · exact exists_5066
  · exact exists_5067
  · exact exists_5068
  · exact exists_5069
  · exact exists_5070
private theorem block_5071_5095 (n : ℕ) (hlo : 5071 ≤ n) (hhi : n ≤ 5095) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_5071
  · exact exists_5072
  · exact exists_5073
  · exact exists_5074
  · exact exists_5075
  · exact exists_5076
  · exact exists_5077
  · exact exists_5078
  · exact exists_5079
  · exact exists_5080
  · exact exists_5081
  · exact exists_5082
  · exact exists_5083
  · exact exists_5084
  · exact exists_5085
  · exact exists_5086
  · exact exists_5087
  · exact exists_5088
  · exact exists_5089
  · exact exists_5090
  · exact exists_5091
  · exact exists_5092
  · exact exists_5093
  · exact exists_5094
  · exact exists_5095
private theorem block_5096_5120 (n : ℕ) (hlo : 5096 ≤ n) (hhi : n ≤ 5120) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_5096
  · exact exists_5097
  · exact exists_5098
  · exact exists_5099
  · exact exists_5100
  · exact exists_5101
  · exact exists_5102
  · exact exists_5103
  · exact exists_5104
  · exact exists_5105
  · exact exists_5106
  · exact exists_5107
  · exact exists_5108
  · exact exists_5109
  · exact exists_5110
  · exact exists_5111
  · exact exists_5112
  · exact exists_5113
  · exact exists_5114
  · exact exists_5115
  · exact exists_5116
  · exact exists_5117
  · exact exists_5118
  · exact exists_5119
  · exact exists_5120
private theorem block_5121_5145 (n : ℕ) (hlo : 5121 ≤ n) (hhi : n ≤ 5145) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_5121
  · exact exists_5122
  · exact exists_5123
  · exact exists_5124
  · exact exists_5125
  · exact exists_5126
  · exact exists_5127
  · exact exists_5128
  · exact exists_5129
  · exact exists_5130
  · exact exists_5131
  · exact exists_5132
  · exact exists_5133
  · exact exists_5134
  · exact exists_5135
  · exact exists_5136
  · exact exists_5137
  · exact exists_5138
  · exact exists_5139
  · exact exists_5140
  · exact exists_5141
  · exact exists_5142
  · exact exists_5143
  · exact exists_5144
  · exact exists_5145
private theorem block_5146_5170 (n : ℕ) (hlo : 5146 ≤ n) (hhi : n ≤ 5170) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_5146
  · exact exists_5147
  · exact exists_5148
  · exact exists_5149
  · exact exists_5150
  · exact exists_5151
  · exact exists_5152
  · exact exists_5153
  · exact exists_5154
  · exact exists_5155
  · exact exists_5156
  · exact exists_5157
  · exact exists_5158
  · exact exists_5159
  · exact exists_5160
  · exact exists_5161
  · exact exists_5162
  · exact exists_5163
  · exact exists_5164
  · exact exists_5165
  · exact exists_5166
  · exact exists_5167
  · exact exists_5168
  · exact exists_5169
  · exact exists_5170

private theorem of_range (n : ℕ) (hlo : 5021 ≤ n) (hN : n ≤ 5170) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 5046 with h5046 | h5046
  · exact block_5021_5045 n hlo (Nat.lt_succ_iff.mp h5046)
  rcases Nat.lt_or_ge n 5071 with h5071 | h5071
  · exact block_5046_5070 n h5046 (Nat.lt_succ_iff.mp h5071)
  rcases Nat.lt_or_ge n 5096 with h5096 | h5096
  · exact block_5071_5095 n h5071 (Nat.lt_succ_iff.mp h5096)
  rcases Nat.lt_or_ge n 5121 with h5121 | h5121
  · exact block_5096_5120 n h5096 (Nat.lt_succ_iff.mp h5121)
  rcases Nat.lt_or_ge n 5146 with h5146 | h5146
  · exact block_5121_5145 n h5121 (Nat.lt_succ_iff.mp h5146)
  exact block_5146_5170 n h5146 hN

def H1 : Prop := ∀ n : ℕ, 5020 < n → n ≤ 5170 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 5170 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 5021 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5170
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
