import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230254.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2350 (cases in [2201, 2350]). -/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2201 : ∃ p q : ℕ, p + q = 2201 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ p q : ℕ, p + q = 2202 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ p q : ℕ, p + q = 2203 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ p q : ℕ, p + q = 2204 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ p q : ℕ, p + q = 2205 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ p q : ℕ, p + q = 2206 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ p q : ℕ, p + q = 2207 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ p q : ℕ, p + q = 2208 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ p q : ℕ, p + q = 2209 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ p q : ℕ, p + q = 2210 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ p q : ℕ, p + q = 2211 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2206, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ p q : ℕ, p + q = 2212 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ p q : ℕ, p + q = 2213 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2210, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ p q : ℕ, p + q = 2214 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ p q : ℕ, p + q = 2215 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ p q : ℕ, p + q = 2216 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ p q : ℕ, p + q = 2217 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ p q : ℕ, p + q = 2218 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ p q : ℕ, p + q = 2219 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ p q : ℕ, p + q = 2220 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ p q : ℕ, p + q = 2221 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 2178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 : ∃ p q : ℕ, p + q = 2222 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ p q : ℕ, p + q = 2223 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ p q : ℕ, p + q = 2224 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ p q : ℕ, p + q = 2225 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ p q : ℕ, p + q = 2226 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ p q : ℕ, p + q = 2227 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ p q : ℕ, p + q = 2228 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ p q : ℕ, p + q = 2229 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ p q : ℕ, p + q = 2230 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ p q : ℕ, p + q = 2231 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ p q : ℕ, p + q = 2232 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ p q : ℕ, p + q = 2233 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ p q : ℕ, p + q = 2234 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ p q : ℕ, p + q = 2235 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ p q : ℕ, p + q = 2236 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ p q : ℕ, p + q = 2237 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ p q : ℕ, p + q = 2238 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ p q : ℕ, p + q = 2239 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ p q : ℕ, p + q = 2240 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ p q : ℕ, p + q = 2241 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ p q : ℕ, p + q = 2242 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ p q : ℕ, p + q = 2243 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ p q : ℕ, p + q = 2244 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ p q : ℕ, p + q = 2245 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨37, 2208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ p q : ℕ, p + q = 2246 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ p q : ℕ, p + q = 2247 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ p q : ℕ, p + q = 2248 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ p q : ℕ, p + q = 2249 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2246, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ p q : ℕ, p + q = 2250 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2248, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ p q : ℕ, p + q = 2251 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ p q : ℕ, p + q = 2252 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 2221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ p q : ℕ, p + q = 2253 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 2182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ p q : ℕ, p + q = 2254 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 2223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ p q : ℕ, p + q = 2255 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 2238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ p q : ℕ, p + q = 2256 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ p q : ℕ, p + q = 2257 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2250, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ p q : ℕ, p + q = 2258 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ p q : ℕ, p + q = 2259 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ p q : ℕ, p + q = 2260 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ p q : ℕ, p + q = 2261 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ p q : ℕ, p + q = 2262 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ p q : ℕ, p + q = 2263 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2252, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ p q : ℕ, p + q = 2264 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ p q : ℕ, p + q = 2265 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ p q : ℕ, p + q = 2266 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 2223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ p q : ℕ, p + q = 2267 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ p q : ℕ, p + q = 2268 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ p q : ℕ, p + q = 2269 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2264, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ p q : ℕ, p + q = 2270 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ p q : ℕ, p + q = 2271 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 2254, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ p q : ℕ, p + q = 2272 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ p q : ℕ, p + q = 2273 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2254, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ p q : ℕ, p + q = 2274 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 2203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ p q : ℕ, p + q = 2275 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 2258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ p q : ℕ, p + q = 2276 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ p q : ℕ, p + q = 2277 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ p q : ℕ, p + q = 2278 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2255, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ p q : ℕ, p + q = 2279 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ p q : ℕ, p + q = 2280 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ p q : ℕ, p + q = 2281 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ p q : ℕ, p + q = 2282 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ p q : ℕ, p + q = 2283 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ p q : ℕ, p + q = 2284 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ p q : ℕ, p + q = 2285 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ p q : ℕ, p + q = 2286 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ p q : ℕ, p + q = 2287 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ p q : ℕ, p + q = 2288 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ p q : ℕ, p + q = 2289 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ p q : ℕ, p + q = 2290 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ p q : ℕ, p + q = 2291 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ p q : ℕ, p + q = 2292 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ p q : ℕ, p + q = 2293 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ p q : ℕ, p + q = 2294 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ p q : ℕ, p + q = 2295 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ p q : ℕ, p + q = 2296 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ p q : ℕ, p + q = 2297 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ p q : ℕ, p + q = 2298 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ p q : ℕ, p + q = 2299 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2294, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ p q : ℕ, p + q = 2300 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2301 : ∃ p q : ℕ, p + q = 2301 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 : ∃ p q : ℕ, p + q = 2302 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 : ∃ p q : ℕ, p + q = 2303 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 : ∃ p q : ℕ, p + q = 2304 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 : ∃ p q : ℕ, p + q = 2305 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 2288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 : ∃ p q : ℕ, p + q = 2306 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2307 : ∃ p q : ℕ, p + q = 2307 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 : ∃ p q : ℕ, p + q = 2308 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 2277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 : ∃ p q : ℕ, p + q = 2309 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 : ∃ p q : ℕ, p + q = 2310 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 : ∃ p q : ℕ, p + q = 2311 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 : ∃ p q : ℕ, p + q = 2312 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2305, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2313 : ∃ p q : ℕ, p + q = 2313 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 : ∃ p q : ℕ, p + q = 2314 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 : ∃ p q : ℕ, p + q = 2315 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 : ∃ p q : ℕ, p + q = 2316 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2305, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 : ∃ p q : ℕ, p + q = 2317 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 : ∃ p q : ℕ, p + q = 2318 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2319 : ∃ p q : ℕ, p + q = 2319 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 2302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 : ∃ p q : ℕ, p + q = 2320 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 : ∃ p q : ℕ, p + q = 2321 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 : ∃ p q : ℕ, p + q = 2322 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 : ∃ p q : ℕ, p + q = 2323 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 : ∃ p q : ℕ, p + q = 2324 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2325 : ∃ p q : ℕ, p + q = 2325 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 : ∃ p q : ℕ, p + q = 2326 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 : ∃ p q : ℕ, p + q = 2327 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 : ∃ p q : ℕ, p + q = 2328 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 : ∃ p q : ℕ, p + q = 2329 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 2312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 : ∃ p q : ℕ, p + q = 2330 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2331 : ∃ p q : ℕ, p + q = 2331 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2328, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 : ∃ p q : ℕ, p + q = 2332 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 : ∃ p q : ℕ, p + q = 2333 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 : ∃ p q : ℕ, p + q = 2334 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 : ∃ p q : ℕ, p + q = 2335 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2330, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 : ∃ p q : ℕ, p + q = 2336 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2337 : ∃ p q : ℕ, p + q = 2337 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 : ∃ p q : ℕ, p + q = 2338 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 : ∃ p q : ℕ, p + q = 2339 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 : ∃ p q : ℕ, p + q = 2340 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨227, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 : ∃ p q : ℕ, p + q = 2341 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 : ∃ p q : ℕ, p + q = 2342 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2343 : ∃ p q : ℕ, p + q = 2343 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 : ∃ p q : ℕ, p + q = 2344 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 : ∃ p q : ℕ, p + q = 2345 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨37, 2308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 : ∃ p q : ℕ, p + q = 2346 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 : ∃ p q : ℕ, p + q = 2347 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 : ∃ p q : ℕ, p + q = 2348 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2345, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2349 : ∃ p q : ℕ, p + q = 2349 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 : ∃ p q : ℕ, p + q = 2350 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2331, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2201_2225 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2225) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_2201
  · exact exists_2202
  · exact exists_2203
  · exact exists_2204
  · exact exists_2205
  · exact exists_2206
  · exact exists_2207
  · exact exists_2208
  · exact exists_2209
  · exact exists_2210
  · exact exists_2211
  · exact exists_2212
  · exact exists_2213
  · exact exists_2214
  · exact exists_2215
  · exact exists_2216
  · exact exists_2217
  · exact exists_2218
  · exact exists_2219
  · exact exists_2220
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
private theorem block_2226_2250 (n : ℕ) (hlo : 2226 ≤ n) (hhi : n ≤ 2250) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_2226
  · exact exists_2227
  · exact exists_2228
  · exact exists_2229
  · exact exists_2230
  · exact exists_2231
  · exact exists_2232
  · exact exists_2233
  · exact exists_2234
  · exact exists_2235
  · exact exists_2236
  · exact exists_2237
  · exact exists_2238
  · exact exists_2239
  · exact exists_2240
  · exact exists_2241
  · exact exists_2242
  · exact exists_2243
  · exact exists_2244
  · exact exists_2245
  · exact exists_2246
  · exact exists_2247
  · exact exists_2248
  · exact exists_2249
  · exact exists_2250
private theorem block_2251_2275 (n : ℕ) (hlo : 2251 ≤ n) (hhi : n ≤ 2275) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_2251
  · exact exists_2252
  · exact exists_2253
  · exact exists_2254
  · exact exists_2255
  · exact exists_2256
  · exact exists_2257
  · exact exists_2258
  · exact exists_2259
  · exact exists_2260
  · exact exists_2261
  · exact exists_2262
  · exact exists_2263
  · exact exists_2264
  · exact exists_2265
  · exact exists_2266
  · exact exists_2267
  · exact exists_2268
  · exact exists_2269
  · exact exists_2270
  · exact exists_2271
  · exact exists_2272
  · exact exists_2273
  · exact exists_2274
  · exact exists_2275
private theorem block_2276_2300 (n : ℕ) (hlo : 2276 ≤ n) (hhi : n ≤ 2300) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
  · exact exists_2281
  · exact exists_2282
  · exact exists_2283
  · exact exists_2284
  · exact exists_2285
  · exact exists_2286
  · exact exists_2287
  · exact exists_2288
  · exact exists_2289
  · exact exists_2290
  · exact exists_2291
  · exact exists_2292
  · exact exists_2293
  · exact exists_2294
  · exact exists_2295
  · exact exists_2296
  · exact exists_2297
  · exact exists_2298
  · exact exists_2299
  · exact exists_2300
private theorem block_2301_2325 (n : ℕ) (hlo : 2301 ≤ n) (hhi : n ≤ 2325) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_2301
  · exact exists_2302
  · exact exists_2303
  · exact exists_2304
  · exact exists_2305
  · exact exists_2306
  · exact exists_2307
  · exact exists_2308
  · exact exists_2309
  · exact exists_2310
  · exact exists_2311
  · exact exists_2312
  · exact exists_2313
  · exact exists_2314
  · exact exists_2315
  · exact exists_2316
  · exact exists_2317
  · exact exists_2318
  · exact exists_2319
  · exact exists_2320
  · exact exists_2321
  · exact exists_2322
  · exact exists_2323
  · exact exists_2324
  · exact exists_2325
private theorem block_2326_2350 (n : ℕ) (hlo : 2326 ≤ n) (hhi : n ≤ 2350) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_2326
  · exact exists_2327
  · exact exists_2328
  · exact exists_2329
  · exact exists_2330
  · exact exists_2331
  · exact exists_2332
  · exact exists_2333
  · exact exists_2334
  · exact exists_2335
  · exact exists_2336
  · exact exists_2337
  · exact exists_2338
  · exact exists_2339
  · exact exists_2340
  · exact exists_2341
  · exact exists_2342
  · exact exists_2343
  · exact exists_2344
  · exact exists_2345
  · exact exists_2346
  · exact exists_2347
  · exact exists_2348
  · exact exists_2349
  · exact exists_2350

private theorem of_range (n : ℕ) (hlo : 2201 ≤ n) (hN : n ≤ 2350) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  rcases Nat.lt_or_ge n 2226 with h2226 | h2226
  · exact block_2201_2225 n hlo (Nat.lt_succ_iff.mp h2226)
  rcases Nat.lt_or_ge n 2251 with h2251 | h2251
  · exact block_2226_2250 n h2226 (Nat.lt_succ_iff.mp h2251)
  rcases Nat.lt_or_ge n 2276 with h2276 | h2276
  · exact block_2251_2275 n h2251 (Nat.lt_succ_iff.mp h2276)
  rcases Nat.lt_or_ge n 2301 with h2301 | h2301
  · exact block_2276_2300 n h2276 (Nat.lt_succ_iff.mp h2301)
  rcases Nat.lt_or_ge n 2326 with h2326 | h2326
  · exact block_2301_2325 n h2301 (Nat.lt_succ_iff.mp h2326)
  exact block_2326_2350 n h2326 hN

def H1 : Prop := ∀ n : ℕ, 2200 < n → n ≤ 2350 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop := ∀ n : ℕ, 2350 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
