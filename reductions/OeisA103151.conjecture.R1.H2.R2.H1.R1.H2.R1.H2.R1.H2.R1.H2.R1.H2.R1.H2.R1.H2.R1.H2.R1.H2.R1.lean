import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1001350 (cases in [1001201, 1001350]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1001201 : ∃ u v : ℕ, u + v + 1 = 1001201 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001202 : ∃ u v : ℕ, u + v + 1 = 1001202 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001203 : ∃ u v : ℕ, u + v + 1 = 1001203 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001204 : ∃ u v : ℕ, u + v + 1 = 1001204 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001205 : ∃ u v : ℕ, u + v + 1 = 1001205 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001206 : ∃ u v : ℕ, u + v + 1 = 1001206 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001207 : ∃ u v : ℕ, u + v + 1 = 1001207 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001208 : ∃ u v : ℕ, u + v + 1 = 1001208 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001209 : ∃ u v : ℕ, u + v + 1 = 1001209 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001210 : ∃ u v : ℕ, u + v + 1 = 1001210 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001211 : ∃ u v : ℕ, u + v + 1 = 1001211 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001212 : ∃ u v : ℕ, u + v + 1 = 1001212 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001213 : ∃ u v : ℕ, u + v + 1 = 1001213 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001214 : ∃ u v : ℕ, u + v + 1 = 1001214 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001215 : ∃ u v : ℕ, u + v + 1 = 1001215 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001216 : ∃ u v : ℕ, u + v + 1 = 1001216 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001217 : ∃ u v : ℕ, u + v + 1 = 1001217 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001218 : ∃ u v : ℕ, u + v + 1 = 1001218 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001219 : ∃ u v : ℕ, u + v + 1 = 1001219 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001220 : ∃ u v : ℕ, u + v + 1 = 1001220 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001221 : ∃ u v : ℕ, u + v + 1 = 1001221 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001222 : ∃ u v : ℕ, u + v + 1 = 1001222 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001223 : ∃ u v : ℕ, u + v + 1 = 1001223 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001224 : ∃ u v : ℕ, u + v + 1 = 1001224 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1001201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001225 : ∃ u v : ℕ, u + v + 1 = 1001225 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001226 : ∃ u v : ℕ, u + v + 1 = 1001226 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001227 : ∃ u v : ℕ, u + v + 1 = 1001227 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1001208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001228 : ∃ u v : ℕ, u + v + 1 = 1001228 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001229 : ∃ u v : ℕ, u + v + 1 = 1001229 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001230 : ∃ u v : ℕ, u + v + 1 = 1001230 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001231 : ∃ u v : ℕ, u + v + 1 = 1001231 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001232 : ∃ u v : ℕ, u + v + 1 = 1001232 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001233 : ∃ u v : ℕ, u + v + 1 = 1001233 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1001211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001234 : ∃ u v : ℕ, u + v + 1 = 1001234 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001235 : ∃ u v : ℕ, u + v + 1 = 1001235 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001236 : ∃ u v : ℕ, u + v + 1 = 1001236 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001237 : ∃ u v : ℕ, u + v + 1 = 1001237 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001238 : ∃ u v : ℕ, u + v + 1 = 1001238 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001239 : ∃ u v : ℕ, u + v + 1 = 1001239 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001240 : ∃ u v : ℕ, u + v + 1 = 1001240 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001241 : ∃ u v : ℕ, u + v + 1 = 1001241 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001242 : ∃ u v : ℕ, u + v + 1 = 1001242 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001243 : ∃ u v : ℕ, u + v + 1 = 1001243 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001244 : ∃ u v : ℕ, u + v + 1 = 1001244 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001245 : ∃ u v : ℕ, u + v + 1 = 1001245 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001246 : ∃ u v : ℕ, u + v + 1 = 1001246 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001247 : ∃ u v : ℕ, u + v + 1 = 1001247 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001248 : ∃ u v : ℕ, u + v + 1 = 1001248 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001249 : ∃ u v : ℕ, u + v + 1 = 1001249 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1001227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001250 : ∃ u v : ℕ, u + v + 1 = 1001250 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001251 : ∃ u v : ℕ, u + v + 1 = 1001251 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001252 : ∃ u v : ℕ, u + v + 1 = 1001252 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1001233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001253 : ∃ u v : ℕ, u + v + 1 = 1001253 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001254 : ∃ u v : ℕ, u + v + 1 = 1001254 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001255 : ∃ u v : ℕ, u + v + 1 = 1001255 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1001236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001256 : ∃ u v : ℕ, u + v + 1 = 1001256 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001255, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001257 : ∃ u v : ℕ, u + v + 1 = 1001257 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001256, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001258 : ∃ u v : ℕ, u + v + 1 = 1001258 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001256, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001259 : ∃ u v : ℕ, u + v + 1 = 1001259 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001256, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001260 : ∃ u v : ℕ, u + v + 1 = 1001260 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001256, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001261 : ∃ u v : ℕ, u + v + 1 = 1001261 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001256, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001262 : ∃ u v : ℕ, u + v + 1 = 1001262 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001263 : ∃ u v : ℕ, u + v + 1 = 1001263 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001264 : ∃ u v : ℕ, u + v + 1 = 1001264 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001265 : ∃ u v : ℕ, u + v + 1 = 1001265 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001266 : ∃ u v : ℕ, u + v + 1 = 1001266 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001267 : ∃ u v : ℕ, u + v + 1 = 1001267 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001268 : ∃ u v : ℕ, u + v + 1 = 1001268 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001269 : ∃ u v : ℕ, u + v + 1 = 1001269 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001270 : ∃ u v : ℕ, u + v + 1 = 1001270 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001271 : ∃ u v : ℕ, u + v + 1 = 1001271 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001272 : ∃ u v : ℕ, u + v + 1 = 1001272 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001273 : ∃ u v : ℕ, u + v + 1 = 1001273 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001274 : ∃ u v : ℕ, u + v + 1 = 1001274 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001275 : ∃ u v : ℕ, u + v + 1 = 1001275 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001276 : ∃ u v : ℕ, u + v + 1 = 1001276 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001277 : ∃ u v : ℕ, u + v + 1 = 1001277 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001278 : ∃ u v : ℕ, u + v + 1 = 1001278 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001279 : ∃ u v : ℕ, u + v + 1 = 1001279 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001280 : ∃ u v : ℕ, u + v + 1 = 1001280 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001281 : ∃ u v : ℕ, u + v + 1 = 1001281 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001282 : ∃ u v : ℕ, u + v + 1 = 1001282 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001283 : ∃ u v : ℕ, u + v + 1 = 1001283 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001284 : ∃ u v : ℕ, u + v + 1 = 1001284 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001285 : ∃ u v : ℕ, u + v + 1 = 1001285 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001286 : ∃ u v : ℕ, u + v + 1 = 1001286 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001285, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001287 : ∃ u v : ℕ, u + v + 1 = 1001287 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001286, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001288 : ∃ u v : ℕ, u + v + 1 = 1001288 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001286, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001289 : ∃ u v : ℕ, u + v + 1 = 1001289 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001286, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001290 : ∃ u v : ℕ, u + v + 1 = 1001290 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001286, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001291 : ∃ u v : ℕ, u + v + 1 = 1001291 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001286, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001292 : ∃ u v : ℕ, u + v + 1 = 1001292 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001285, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001293 : ∃ u v : ℕ, u + v + 1 = 1001293 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001294 : ∃ u v : ℕ, u + v + 1 = 1001294 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001295 : ∃ u v : ℕ, u + v + 1 = 1001295 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001296 : ∃ u v : ℕ, u + v + 1 = 1001296 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001297 : ∃ u v : ℕ, u + v + 1 = 1001297 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001298 : ∃ u v : ℕ, u + v + 1 = 1001298 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001299 : ∃ u v : ℕ, u + v + 1 = 1001299 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001300 : ∃ u v : ℕ, u + v + 1 = 1001300 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001301 : ∃ u v : ℕ, u + v + 1 = 1001301 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001302 : ∃ u v : ℕ, u + v + 1 = 1001302 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001303 : ∃ u v : ℕ, u + v + 1 = 1001303 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001304 : ∃ u v : ℕ, u + v + 1 = 1001304 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001305 : ∃ u v : ℕ, u + v + 1 = 1001305 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001306 : ∃ u v : ℕ, u + v + 1 = 1001306 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001307 : ∃ u v : ℕ, u + v + 1 = 1001307 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001308 : ∃ u v : ℕ, u + v + 1 = 1001308 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001309 : ∃ u v : ℕ, u + v + 1 = 1001309 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1001297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001310 : ∃ u v : ℕ, u + v + 1 = 1001310 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001311 : ∃ u v : ℕ, u + v + 1 = 1001311 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001312 : ∃ u v : ℕ, u + v + 1 = 1001312 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001313 : ∃ u v : ℕ, u + v + 1 = 1001313 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001314 : ∃ u v : ℕ, u + v + 1 = 1001314 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001315 : ∃ u v : ℕ, u + v + 1 = 1001315 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001316 : ∃ u v : ℕ, u + v + 1 = 1001316 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001317 : ∃ u v : ℕ, u + v + 1 = 1001317 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001318 : ∃ u v : ℕ, u + v + 1 = 1001318 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001319 : ∃ u v : ℕ, u + v + 1 = 1001319 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001320 : ∃ u v : ℕ, u + v + 1 = 1001320 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001321 : ∃ u v : ℕ, u + v + 1 = 1001321 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001322 : ∃ u v : ℕ, u + v + 1 = 1001322 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001323 : ∃ u v : ℕ, u + v + 1 = 1001323 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1001311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001324 : ∃ u v : ℕ, u + v + 1 = 1001324 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001325 : ∃ u v : ℕ, u + v + 1 = 1001325 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001326 : ∃ u v : ℕ, u + v + 1 = 1001326 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001325, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001327 : ∃ u v : ℕ, u + v + 1 = 1001327 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001326, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001328 : ∃ u v : ℕ, u + v + 1 = 1001328 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001329 : ∃ u v : ℕ, u + v + 1 = 1001329 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001328, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001330 : ∃ u v : ℕ, u + v + 1 = 1001330 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001328, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001331 : ∃ u v : ℕ, u + v + 1 = 1001331 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001330, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001332 : ∃ u v : ℕ, u + v + 1 = 1001332 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001330, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001333 : ∃ u v : ℕ, u + v + 1 = 1001333 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001330, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001334 : ∃ u v : ℕ, u + v + 1 = 1001334 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001330, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001335 : ∃ u v : ℕ, u + v + 1 = 1001335 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001330, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001336 : ∃ u v : ℕ, u + v + 1 = 1001336 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001335, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001337 : ∃ u v : ℕ, u + v + 1 = 1001337 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001335, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001338 : ∃ u v : ℕ, u + v + 1 = 1001338 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001335, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001339 : ∃ u v : ℕ, u + v + 1 = 1001339 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001335, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001340 : ∃ u v : ℕ, u + v + 1 = 1001340 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001335, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001341 : ∃ u v : ℕ, u + v + 1 = 1001341 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001342 : ∃ u v : ℕ, u + v + 1 = 1001342 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001343 : ∃ u v : ℕ, u + v + 1 = 1001343 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001344 : ∃ u v : ℕ, u + v + 1 = 1001344 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001345 : ∃ u v : ℕ, u + v + 1 = 1001345 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001346 : ∃ u v : ℕ, u + v + 1 = 1001346 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001347 : ∃ u v : ℕ, u + v + 1 = 1001347 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001348 : ∃ u v : ℕ, u + v + 1 = 1001348 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001349 : ∃ u v : ℕ, u + v + 1 = 1001349 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001350 : ∃ u v : ℕ, u + v + 1 = 1001350 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001347, by norm_num, by norm_num, by norm_num⟩

private theorem block_1001201_1001225 (k : ℕ) (hlo : 1001201 ≤ k) (hhi : k ≤ 1001225) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001201
  · exact exists_1001202
  · exact exists_1001203
  · exact exists_1001204
  · exact exists_1001205
  · exact exists_1001206
  · exact exists_1001207
  · exact exists_1001208
  · exact exists_1001209
  · exact exists_1001210
  · exact exists_1001211
  · exact exists_1001212
  · exact exists_1001213
  · exact exists_1001214
  · exact exists_1001215
  · exact exists_1001216
  · exact exists_1001217
  · exact exists_1001218
  · exact exists_1001219
  · exact exists_1001220
  · exact exists_1001221
  · exact exists_1001222
  · exact exists_1001223
  · exact exists_1001224
  · exact exists_1001225
private theorem block_1001226_1001250 (k : ℕ) (hlo : 1001226 ≤ k) (hhi : k ≤ 1001250) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001226
  · exact exists_1001227
  · exact exists_1001228
  · exact exists_1001229
  · exact exists_1001230
  · exact exists_1001231
  · exact exists_1001232
  · exact exists_1001233
  · exact exists_1001234
  · exact exists_1001235
  · exact exists_1001236
  · exact exists_1001237
  · exact exists_1001238
  · exact exists_1001239
  · exact exists_1001240
  · exact exists_1001241
  · exact exists_1001242
  · exact exists_1001243
  · exact exists_1001244
  · exact exists_1001245
  · exact exists_1001246
  · exact exists_1001247
  · exact exists_1001248
  · exact exists_1001249
  · exact exists_1001250
private theorem block_1001251_1001275 (k : ℕ) (hlo : 1001251 ≤ k) (hhi : k ≤ 1001275) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001251
  · exact exists_1001252
  · exact exists_1001253
  · exact exists_1001254
  · exact exists_1001255
  · exact exists_1001256
  · exact exists_1001257
  · exact exists_1001258
  · exact exists_1001259
  · exact exists_1001260
  · exact exists_1001261
  · exact exists_1001262
  · exact exists_1001263
  · exact exists_1001264
  · exact exists_1001265
  · exact exists_1001266
  · exact exists_1001267
  · exact exists_1001268
  · exact exists_1001269
  · exact exists_1001270
  · exact exists_1001271
  · exact exists_1001272
  · exact exists_1001273
  · exact exists_1001274
  · exact exists_1001275
private theorem block_1001276_1001300 (k : ℕ) (hlo : 1001276 ≤ k) (hhi : k ≤ 1001300) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001276
  · exact exists_1001277
  · exact exists_1001278
  · exact exists_1001279
  · exact exists_1001280
  · exact exists_1001281
  · exact exists_1001282
  · exact exists_1001283
  · exact exists_1001284
  · exact exists_1001285
  · exact exists_1001286
  · exact exists_1001287
  · exact exists_1001288
  · exact exists_1001289
  · exact exists_1001290
  · exact exists_1001291
  · exact exists_1001292
  · exact exists_1001293
  · exact exists_1001294
  · exact exists_1001295
  · exact exists_1001296
  · exact exists_1001297
  · exact exists_1001298
  · exact exists_1001299
  · exact exists_1001300
private theorem block_1001301_1001325 (k : ℕ) (hlo : 1001301 ≤ k) (hhi : k ≤ 1001325) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001301
  · exact exists_1001302
  · exact exists_1001303
  · exact exists_1001304
  · exact exists_1001305
  · exact exists_1001306
  · exact exists_1001307
  · exact exists_1001308
  · exact exists_1001309
  · exact exists_1001310
  · exact exists_1001311
  · exact exists_1001312
  · exact exists_1001313
  · exact exists_1001314
  · exact exists_1001315
  · exact exists_1001316
  · exact exists_1001317
  · exact exists_1001318
  · exact exists_1001319
  · exact exists_1001320
  · exact exists_1001321
  · exact exists_1001322
  · exact exists_1001323
  · exact exists_1001324
  · exact exists_1001325
private theorem block_1001326_1001350 (k : ℕ) (hlo : 1001326 ≤ k) (hhi : k ≤ 1001350) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001326
  · exact exists_1001327
  · exact exists_1001328
  · exact exists_1001329
  · exact exists_1001330
  · exact exists_1001331
  · exact exists_1001332
  · exact exists_1001333
  · exact exists_1001334
  · exact exists_1001335
  · exact exists_1001336
  · exact exists_1001337
  · exact exists_1001338
  · exact exists_1001339
  · exact exists_1001340
  · exact exists_1001341
  · exact exists_1001342
  · exact exists_1001343
  · exact exists_1001344
  · exact exists_1001345
  · exact exists_1001346
  · exact exists_1001347
  · exact exists_1001348
  · exact exists_1001349
  · exact exists_1001350

private theorem of_range (k : ℕ) (hlo : 1001201 ≤ k) (hN : k ≤ 1001350) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1001226 with h1001226 | h1001226
  · exact block_1001201_1001225 k hlo (Nat.lt_succ_iff.mp h1001226)
  rcases Nat.lt_or_ge k 1001251 with h1001251 | h1001251
  · exact block_1001226_1001250 k h1001226 (Nat.lt_succ_iff.mp h1001251)
  rcases Nat.lt_or_ge k 1001276 with h1001276 | h1001276
  · exact block_1001251_1001275 k h1001251 (Nat.lt_succ_iff.mp h1001276)
  rcases Nat.lt_or_ge k 1001301 with h1001301 | h1001301
  · exact block_1001276_1001300 k h1001276 (Nat.lt_succ_iff.mp h1001301)
  rcases Nat.lt_or_ge k 1001326 with h1001326 | h1001326
  · exact block_1001301_1001325 k h1001301 (Nat.lt_succ_iff.mp h1001326)
  exact block_1001326_1001350 k h1001326 hN

def H1 : Prop := ∀ k : ℕ, 1001200 < k → k ≤ 1001350 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1001350 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1001201 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1001350
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
