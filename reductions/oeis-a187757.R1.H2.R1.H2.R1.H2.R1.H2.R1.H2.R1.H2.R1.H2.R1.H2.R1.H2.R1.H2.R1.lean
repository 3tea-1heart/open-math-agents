import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187757.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5350 (cases in [5201, 5350]). -/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5201 (h1 : 1 < 5201) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5201 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5202 (h1 : 1 < 5202) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5202 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5203 (h1 : 1 < 5203) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5203 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5204 (h1 : 1 < 5204) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5204 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5205 (h1 : 1 < 5205) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5205 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5206 (h1 : 1 < 5206) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5206 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5207 (h1 : 1 < 5207) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5207 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨455, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5208 (h1 : 1 < 5208) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5208 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5209 (h1 : 1 < 5209) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5209 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5210 (h1 : 1 < 5210) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5210 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5211 (h1 : 1 < 5211) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5211 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5212 (h1 : 1 < 5212) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5212 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5213 (h1 : 1 < 5213) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5213 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5214 (h1 : 1 < 5214) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5214 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5215 (h1 : 1 < 5215) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5215 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5216 (h1 : 1 < 5216) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5216 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5217 (h1 : 1 < 5217) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5217 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5218 (h1 : 1 < 5218) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5218 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5219 (h1 : 1 < 5219) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5219 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5196, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5220 (h1 : 1 < 5220) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5220 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5221 (h1 : 1 < 5221) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5221 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5222 (h1 : 1 < 5222) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5222 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨325, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5223 (h1 : 1 < 5223) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5223 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5224 (h1 : 1 < 5224) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5224 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5225 (h1 : 1 < 5225) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5225 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5226 (h1 : 1 < 5226) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5226 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5227 (h1 : 1 < 5227) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5227 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5228 (h1 : 1 < 5228) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5228 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5229 (h1 : 1 < 5229) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5229 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5230 (h1 : 1 < 5230) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5230 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5231 (h1 : 1 < 5231) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5231 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5232 (h1 : 1 < 5232) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5232 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5233 (h1 : 1 < 5233) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5233 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5234 (h1 : 1 < 5234) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5234 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5235 (h1 : 1 < 5235) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5235 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5236 (h1 : 1 < 5236) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5236 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5237 (h1 : 1 < 5237) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5237 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5238 (h1 : 1 < 5238) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5238 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5239 (h1 : 1 < 5239) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5239 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5240 (h1 : 1 < 5240) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5240 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5241 (h1 : 1 < 5241) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5241 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5242 (h1 : 1 < 5242) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5242 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5243 (h1 : 1 < 5243) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5243 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5244 (h1 : 1 < 5244) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5244 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5245 (h1 : 1 < 5245) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5245 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5246 (h1 : 1 < 5246) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5246 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5247 (h1 : 1 < 5247) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5247 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5248 (h1 : 1 < 5248) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5248 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5249 (h1 : 1 < 5249) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5249 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5250 (h1 : 1 < 5250) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5250 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5251 (h1 : 1 < 5251) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5251 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5252 (h1 : 1 < 5252) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5252 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5253 (h1 : 1 < 5253) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5253 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5254 (h1 : 1 < 5254) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5254 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5255 (h1 : 1 < 5255) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5255 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5256 (h1 : 1 < 5256) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5256 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5257 (h1 : 1 < 5257) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5257 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5258 (h1 : 1 < 5258) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5258 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5259 (h1 : 1 < 5259) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5259 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5260 (h1 : 1 < 5260) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5260 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5261 (h1 : 1 < 5261) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5261 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5262 (h1 : 1 < 5262) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5262 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5263 (h1 : 1 < 5263) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5263 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5264 (h1 : 1 < 5264) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5264 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5265 (h1 : 1 < 5265) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5265 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5266 (h1 : 1 < 5266) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5266 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5267 (h1 : 1 < 5267) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5267 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5268 (h1 : 1 < 5268) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5268 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5269 (h1 : 1 < 5269) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5269 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5270 (h1 : 1 < 5270) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5270 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5271 (h1 : 1 < 5271) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5271 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5272 (h1 : 1 < 5272) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5272 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5273 (h1 : 1 < 5273) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5273 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5274 (h1 : 1 < 5274) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5274 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5275 (h1 : 1 < 5275) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5275 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5276 (h1 : 1 < 5276) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5276 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5277 (h1 : 1 < 5277) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5277 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5278 (h1 : 1 < 5278) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5278 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5279 (h1 : 1 < 5279) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5279 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5280 (h1 : 1 < 5280) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5280 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5281 (h1 : 1 < 5281) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5281 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5282 (h1 : 1 < 5282) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5282 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5283 (h1 : 1 < 5283) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5283 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5284 (h1 : 1 < 5284) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5284 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5285 (h1 : 1 < 5285) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5285 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5286 (h1 : 1 < 5286) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5286 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5287 (h1 : 1 < 5287) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5287 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5288 (h1 : 1 < 5288) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5288 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5289 (h1 : 1 < 5289) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5289 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5290 (h1 : 1 < 5290) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5290 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5291 (h1 : 1 < 5291) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5291 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5292 (h1 : 1 < 5292) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5292 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5293 (h1 : 1 < 5293) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5293 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5294 (h1 : 1 < 5294) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5294 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5295 (h1 : 1 < 5295) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5295 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5296 (h1 : 1 < 5296) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5296 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 5196, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5297 (h1 : 1 < 5297) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5297 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5298 (h1 : 1 < 5298) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5298 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5299 (h1 : 1 < 5299) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5299 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5300 (h1 : 1 < 5300) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5300 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5301 (h1 : 1 < 5301) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5301 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5302 (h1 : 1 < 5302) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5302 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5303 (h1 : 1 < 5303) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5303 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5304 (h1 : 1 < 5304) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5304 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5305 (h1 : 1 < 5305) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5305 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5306 (h1 : 1 < 5306) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5306 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5307 (h1 : 1 < 5307) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5307 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5308 (h1 : 1 < 5308) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5308 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5309 (h1 : 1 < 5309) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5309 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5310 (h1 : 1 < 5310) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5310 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5311 (h1 : 1 < 5311) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5311 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5312 (h1 : 1 < 5312) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5312 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5313 (h1 : 1 < 5313) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5313 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 5203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5314 (h1 : 1 < 5314) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5314 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5315 (h1 : 1 < 5315) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5315 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5316 (h1 : 1 < 5316) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5316 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5317 (h1 : 1 < 5317) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5317 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5318 (h1 : 1 < 5318) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5318 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5319 (h1 : 1 < 5319) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5319 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5320 (h1 : 1 < 5320) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5320 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5321 (h1 : 1 < 5321) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5321 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 5211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5322 (h1 : 1 < 5322) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5322 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5323 (h1 : 1 < 5323) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5323 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5324 (h1 : 1 < 5324) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5324 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5325 (h1 : 1 < 5325) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5325 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5326 (h1 : 1 < 5326) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5326 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5327 (h1 : 1 < 5327) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5327 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5328 (h1 : 1 < 5328) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5328 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 5191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5329 (h1 : 1 < 5329) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5329 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5330 (h1 : 1 < 5330) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5330 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨213, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5331 (h1 : 1 < 5331) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5331 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5332 (h1 : 1 < 5332) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5332 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5333 (h1 : 1 < 5333) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5333 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5334 (h1 : 1 < 5334) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5334 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5335 (h1 : 1 < 5335) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5335 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5336 (h1 : 1 < 5336) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5336 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 5198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5337 (h1 : 1 < 5337) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5337 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨220, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5338 (h1 : 1 < 5338) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5338 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5339 (h1 : 1 < 5339) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5339 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 5287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5340 (h1 : 1 < 5340) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5340 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 5203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5341 (h1 : 1 < 5341) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5341 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 5246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5342 (h1 : 1 < 5342) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5342 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 5232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5343 (h1 : 1 < 5343) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5343 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨135, 5208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5344 (h1 : 1 < 5344) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5344 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5345 (h1 : 1 < 5345) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5345 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5346 (h1 : 1 < 5346) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5346 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5347 (h1 : 1 < 5347) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5347 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5348 (h1 : 1 < 5348) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5348 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5349 (h1 : 1 < 5349) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5349 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 5277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5350 (h1 : 1 < 5350) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5350 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_5201_5225 (n : ℕ) (hlo : 5201 ≤ n) (hhi : n ≤ 5225) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5201 h0
  · exact exists_5202 h0
  · exact exists_5203 h0
  · exact exists_5204 h0
  · exact exists_5205 h0
  · exact exists_5206 h0
  · exact exists_5207 h0
  · exact exists_5208 h0
  · exact exists_5209 h0
  · exact exists_5210 h0
  · exact exists_5211 h0
  · exact exists_5212 h0
  · exact exists_5213 h0
  · exact exists_5214 h0
  · exact exists_5215 h0
  · exact exists_5216 h0
  · exact exists_5217 h0
  · exact exists_5218 h0
  · exact exists_5219 h0
  · exact exists_5220 h0
  · exact exists_5221 h0
  · exact exists_5222 h0
  · exact exists_5223 h0
  · exact exists_5224 h0
  · exact exists_5225 h0
private theorem block_5226_5250 (n : ℕ) (hlo : 5226 ≤ n) (hhi : n ≤ 5250) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5226 h0
  · exact exists_5227 h0
  · exact exists_5228 h0
  · exact exists_5229 h0
  · exact exists_5230 h0
  · exact exists_5231 h0
  · exact exists_5232 h0
  · exact exists_5233 h0
  · exact exists_5234 h0
  · exact exists_5235 h0
  · exact exists_5236 h0
  · exact exists_5237 h0
  · exact exists_5238 h0
  · exact exists_5239 h0
  · exact exists_5240 h0
  · exact exists_5241 h0
  · exact exists_5242 h0
  · exact exists_5243 h0
  · exact exists_5244 h0
  · exact exists_5245 h0
  · exact exists_5246 h0
  · exact exists_5247 h0
  · exact exists_5248 h0
  · exact exists_5249 h0
  · exact exists_5250 h0
private theorem block_5251_5275 (n : ℕ) (hlo : 5251 ≤ n) (hhi : n ≤ 5275) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5251 h0
  · exact exists_5252 h0
  · exact exists_5253 h0
  · exact exists_5254 h0
  · exact exists_5255 h0
  · exact exists_5256 h0
  · exact exists_5257 h0
  · exact exists_5258 h0
  · exact exists_5259 h0
  · exact exists_5260 h0
  · exact exists_5261 h0
  · exact exists_5262 h0
  · exact exists_5263 h0
  · exact exists_5264 h0
  · exact exists_5265 h0
  · exact exists_5266 h0
  · exact exists_5267 h0
  · exact exists_5268 h0
  · exact exists_5269 h0
  · exact exists_5270 h0
  · exact exists_5271 h0
  · exact exists_5272 h0
  · exact exists_5273 h0
  · exact exists_5274 h0
  · exact exists_5275 h0
private theorem block_5276_5300 (n : ℕ) (hlo : 5276 ≤ n) (hhi : n ≤ 5300) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5276 h0
  · exact exists_5277 h0
  · exact exists_5278 h0
  · exact exists_5279 h0
  · exact exists_5280 h0
  · exact exists_5281 h0
  · exact exists_5282 h0
  · exact exists_5283 h0
  · exact exists_5284 h0
  · exact exists_5285 h0
  · exact exists_5286 h0
  · exact exists_5287 h0
  · exact exists_5288 h0
  · exact exists_5289 h0
  · exact exists_5290 h0
  · exact exists_5291 h0
  · exact exists_5292 h0
  · exact exists_5293 h0
  · exact exists_5294 h0
  · exact exists_5295 h0
  · exact exists_5296 h0
  · exact exists_5297 h0
  · exact exists_5298 h0
  · exact exists_5299 h0
  · exact exists_5300 h0
private theorem block_5301_5325 (n : ℕ) (hlo : 5301 ≤ n) (hhi : n ≤ 5325) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5301 h0
  · exact exists_5302 h0
  · exact exists_5303 h0
  · exact exists_5304 h0
  · exact exists_5305 h0
  · exact exists_5306 h0
  · exact exists_5307 h0
  · exact exists_5308 h0
  · exact exists_5309 h0
  · exact exists_5310 h0
  · exact exists_5311 h0
  · exact exists_5312 h0
  · exact exists_5313 h0
  · exact exists_5314 h0
  · exact exists_5315 h0
  · exact exists_5316 h0
  · exact exists_5317 h0
  · exact exists_5318 h0
  · exact exists_5319 h0
  · exact exists_5320 h0
  · exact exists_5321 h0
  · exact exists_5322 h0
  · exact exists_5323 h0
  · exact exists_5324 h0
  · exact exists_5325 h0
private theorem block_5326_5350 (n : ℕ) (hlo : 5326 ≤ n) (hhi : n ≤ 5350) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5326 h0
  · exact exists_5327 h0
  · exact exists_5328 h0
  · exact exists_5329 h0
  · exact exists_5330 h0
  · exact exists_5331 h0
  · exact exists_5332 h0
  · exact exists_5333 h0
  · exact exists_5334 h0
  · exact exists_5335 h0
  · exact exists_5336 h0
  · exact exists_5337 h0
  · exact exists_5338 h0
  · exact exists_5339 h0
  · exact exists_5340 h0
  · exact exists_5341 h0
  · exact exists_5342 h0
  · exact exists_5343 h0
  · exact exists_5344 h0
  · exact exists_5345 h0
  · exact exists_5346 h0
  · exact exists_5347 h0
  · exact exists_5348 h0
  · exact exists_5349 h0
  · exact exists_5350 h0

private theorem of_range (n : ℕ) (hlo : 5201 ≤ n) (hN : n ≤ 5350) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 5226 with h5226 | h5226
  · exact block_5201_5225 n hlo (Nat.lt_succ_iff.mp h5226) h0
  rcases Nat.lt_or_ge n 5251 with h5251 | h5251
  · exact block_5226_5250 n h5226 (Nat.lt_succ_iff.mp h5251) h0
  rcases Nat.lt_or_ge n 5276 with h5276 | h5276
  · exact block_5251_5275 n h5251 (Nat.lt_succ_iff.mp h5276) h0
  rcases Nat.lt_or_ge n 5301 with h5301 | h5301
  · exact block_5276_5300 n h5276 (Nat.lt_succ_iff.mp h5301) h0
  rcases Nat.lt_or_ge n 5326 with h5326 | h5326
  · exact block_5301_5325 n h5301 (Nat.lt_succ_iff.mp h5326) h0
  exact block_5326_5350 n h5326 hN h0

def H1 : Prop := ∀ n : ℕ, 5200 < n → n ≤ 5350 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop := ∀ n : ℕ, 5350 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 5201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 5350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
