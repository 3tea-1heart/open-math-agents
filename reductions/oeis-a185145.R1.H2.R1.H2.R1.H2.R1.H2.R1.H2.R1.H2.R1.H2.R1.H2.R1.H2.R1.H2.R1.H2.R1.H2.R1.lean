import OMAReductions.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2386 (cases in [2237, 2386]). -/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2237 (h1n : 1 ≤ 2237) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2237 * s - 1).Prime ∧ (2237 * s + 1).Prime := by
  exact ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 (h1n : 1 ≤ 2238) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2238 * s - 1).Prime ∧ (2238 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 (h1n : 1 ≤ 2239) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2239 * s - 1).Prime ∧ (2239 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 (h1n : 1 ≤ 2240) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2240 * s - 1).Prime ∧ (2240 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 (h1n : 1 ≤ 2241) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2241 * s - 1).Prime ∧ (2241 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 (h1n : 1 ≤ 2242) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2242 * s - 1).Prime ∧ (2242 * s + 1).Prime := by
  exact ⟨1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 (h1n : 1 ≤ 2243) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2243 * s - 1).Prime ∧ (2243 * s + 1).Prime := by
  exact ⟨5100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 (h1n : 1 ≤ 2244) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2244 * s - 1).Prime ∧ (2244 * s + 1).Prime := by
  exact ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 (h1n : 1 ≤ 2245) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2245 * s - 1).Prime ∧ (2245 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 (h1n : 1 ≤ 2246) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2246 * s - 1).Prime ∧ (2246 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 (h1n : 1 ≤ 2247) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2247 * s - 1).Prime ∧ (2247 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 (h1n : 1 ≤ 2248) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2248 * s - 1).Prime ∧ (2248 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 (h1n : 1 ≤ 2249) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2249 * s - 1).Prime ∧ (2249 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 (h1n : 1 ≤ 2250) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2250 * s - 1).Prime ∧ (2250 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 (h1n : 1 ≤ 2251) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2251 * s - 1).Prime ∧ (2251 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 (h1n : 1 ≤ 2252) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2252 * s - 1).Prime ∧ (2252 * s + 1).Prime := by
  exact ⟨1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 (h1n : 1 ≤ 2253) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2253 * s - 1).Prime ∧ (2253 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 (h1n : 1 ≤ 2254) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2254 * s - 1).Prime ∧ (2254 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 (h1n : 1 ≤ 2255) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2255 * s - 1).Prime ∧ (2255 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 (h1n : 1 ≤ 2256) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2256 * s - 1).Prime ∧ (2256 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 (h1n : 1 ≤ 2257) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2257 * s - 1).Prime ∧ (2257 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 (h1n : 1 ≤ 2258) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2258 * s - 1).Prime ∧ (2258 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 (h1n : 1 ≤ 2259) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2259 * s - 1).Prime ∧ (2259 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 (h1n : 1 ≤ 2260) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2260 * s - 1).Prime ∧ (2260 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 (h1n : 1 ≤ 2261) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2261 * s - 1).Prime ∧ (2261 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 (h1n : 1 ≤ 2262) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2262 * s - 1).Prime ∧ (2262 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 (h1n : 1 ≤ 2263) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2263 * s - 1).Prime ∧ (2263 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 (h1n : 1 ≤ 2264) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2264 * s - 1).Prime ∧ (2264 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 (h1n : 1 ≤ 2265) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2265 * s - 1).Prime ∧ (2265 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 (h1n : 1 ≤ 2266) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2266 * s - 1).Prime ∧ (2266 * s + 1).Prime := by
  exact ⟨828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 (h1n : 1 ≤ 2267) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2267 * s - 1).Prime ∧ (2267 * s + 1).Prime := by
  exact ⟨3000, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 (h1n : 1 ≤ 2268) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2268 * s - 1).Prime ∧ (2268 * s + 1).Prime := by
  exact ⟨4050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 (h1n : 1 ≤ 2269) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2269 * s - 1).Prime ∧ (2269 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 (h1n : 1 ≤ 2270) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2270 * s - 1).Prime ∧ (2270 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 (h1n : 1 ≤ 2271) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2271 * s - 1).Prime ∧ (2271 * s + 1).Prime := by
  exact ⟨858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 (h1n : 1 ≤ 2272) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2272 * s - 1).Prime ∧ (2272 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 (h1n : 1 ≤ 2273) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2273 * s - 1).Prime ∧ (2273 * s + 1).Prime := by
  exact ⟨5010, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 (h1n : 1 ≤ 2274) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2274 * s - 1).Prime ∧ (2274 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 (h1n : 1 ≤ 2275) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2275 * s - 1).Prime ∧ (2275 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 (h1n : 1 ≤ 2276) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2276 * s - 1).Prime ∧ (2276 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 (h1n : 1 ≤ 2277) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2277 * s - 1).Prime ∧ (2277 * s + 1).Prime := by
  exact ⟨2130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 (h1n : 1 ≤ 2278) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2278 * s - 1).Prime ∧ (2278 * s + 1).Prime := by
  exact ⟨1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 (h1n : 1 ≤ 2279) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2279 * s - 1).Prime ∧ (2279 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 (h1n : 1 ≤ 2280) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2280 * s - 1).Prime ∧ (2280 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 (h1n : 1 ≤ 2281) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2281 * s - 1).Prime ∧ (2281 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 (h1n : 1 ≤ 2282) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2282 * s - 1).Prime ∧ (2282 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 (h1n : 1 ≤ 2283) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2283 * s - 1).Prime ∧ (2283 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 (h1n : 1 ≤ 2284) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2284 * s - 1).Prime ∧ (2284 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 (h1n : 1 ≤ 2285) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2285 * s - 1).Prime ∧ (2285 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 (h1n : 1 ≤ 2286) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2286 * s - 1).Prime ∧ (2286 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 (h1n : 1 ≤ 2287) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2287 * s - 1).Prime ∧ (2287 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 (h1n : 1 ≤ 2288) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2288 * s - 1).Prime ∧ (2288 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 (h1n : 1 ≤ 2289) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2289 * s - 1).Prime ∧ (2289 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 (h1n : 1 ≤ 2290) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2290 * s - 1).Prime ∧ (2290 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 (h1n : 1 ≤ 2291) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2291 * s - 1).Prime ∧ (2291 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 (h1n : 1 ≤ 2292) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2292 * s - 1).Prime ∧ (2292 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 (h1n : 1 ≤ 2293) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2293 * s - 1).Prime ∧ (2293 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 (h1n : 1 ≤ 2294) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2294 * s - 1).Prime ∧ (2294 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 (h1n : 1 ≤ 2295) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2295 * s - 1).Prime ∧ (2295 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 (h1n : 1 ≤ 2296) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2296 * s - 1).Prime ∧ (2296 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 (h1n : 1 ≤ 2297) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2297 * s - 1).Prime ∧ (2297 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 (h1n : 1 ≤ 2298) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2298 * s - 1).Prime ∧ (2298 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 (h1n : 1 ≤ 2299) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2299 * s - 1).Prime ∧ (2299 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 (h1n : 1 ≤ 2300) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2300 * s - 1).Prime ∧ (2300 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2301 (h1n : 1 ≤ 2301) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2301 * s - 1).Prime ∧ (2301 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 (h1n : 1 ≤ 2302) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2302 * s - 1).Prime ∧ (2302 * s + 1).Prime := by
  exact ⟨2550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 (h1n : 1 ≤ 2303) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2303 * s - 1).Prime ∧ (2303 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 (h1n : 1 ≤ 2304) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2304 * s - 1).Prime ∧ (2304 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 (h1n : 1 ≤ 2305) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2305 * s - 1).Prime ∧ (2305 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 (h1n : 1 ≤ 2306) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2306 * s - 1).Prime ∧ (2306 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2307 (h1n : 1 ≤ 2307) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2307 * s - 1).Prime ∧ (2307 * s + 1).Prime := by
  exact ⟨16230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 (h1n : 1 ≤ 2308) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2308 * s - 1).Prime ∧ (2308 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 (h1n : 1 ≤ 2309) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2309 * s - 1).Prime ∧ (2309 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 (h1n : 1 ≤ 2310) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2310 * s - 1).Prime ∧ (2310 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 (h1n : 1 ≤ 2311) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2311 * s - 1).Prime ∧ (2311 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 (h1n : 1 ≤ 2312) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2312 * s - 1).Prime ∧ (2312 * s + 1).Prime := by
  exact ⟨66570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2313 (h1n : 1 ≤ 2313) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2313 * s - 1).Prime ∧ (2313 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 (h1n : 1 ≤ 2314) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2314 * s - 1).Prime ∧ (2314 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 (h1n : 1 ≤ 2315) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2315 * s - 1).Prime ∧ (2315 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 (h1n : 1 ≤ 2316) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2316 * s - 1).Prime ∧ (2316 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 (h1n : 1 ≤ 2317) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2317 * s - 1).Prime ∧ (2317 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 (h1n : 1 ≤ 2318) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2318 * s - 1).Prime ∧ (2318 * s + 1).Prime := by
  exact ⟨1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2319 (h1n : 1 ≤ 2319) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2319 * s - 1).Prime ∧ (2319 * s + 1).Prime := by
  exact ⟨432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 (h1n : 1 ≤ 2320) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2320 * s - 1).Prime ∧ (2320 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 (h1n : 1 ≤ 2321) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2321 * s - 1).Prime ∧ (2321 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 (h1n : 1 ≤ 2322) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2322 * s - 1).Prime ∧ (2322 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 (h1n : 1 ≤ 2323) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2323 * s - 1).Prime ∧ (2323 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 (h1n : 1 ≤ 2324) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2324 * s - 1).Prime ∧ (2324 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2325 (h1n : 1 ≤ 2325) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2325 * s - 1).Prime ∧ (2325 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 (h1n : 1 ≤ 2326) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2326 * s - 1).Prime ∧ (2326 * s + 1).Prime := by
  exact ⟨642, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 (h1n : 1 ≤ 2327) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2327 * s - 1).Prime ∧ (2327 * s + 1).Prime := by
  exact ⟨2790, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 (h1n : 1 ≤ 2328) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2328 * s - 1).Prime ∧ (2328 * s + 1).Prime := by
  exact ⟨5100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 (h1n : 1 ≤ 2329) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2329 * s - 1).Prime ∧ (2329 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 (h1n : 1 ≤ 2330) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2330 * s - 1).Prime ∧ (2330 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2331 (h1n : 1 ≤ 2331) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2331 * s - 1).Prime ∧ (2331 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 (h1n : 1 ≤ 2332) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2332 * s - 1).Prime ∧ (2332 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 (h1n : 1 ≤ 2333) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2333 * s - 1).Prime ∧ (2333 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 (h1n : 1 ≤ 2334) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2334 * s - 1).Prime ∧ (2334 * s + 1).Prime := by
  exact ⟨312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 (h1n : 1 ≤ 2335) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2335 * s - 1).Prime ∧ (2335 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 (h1n : 1 ≤ 2336) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2336 * s - 1).Prime ∧ (2336 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2337 (h1n : 1 ≤ 2337) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2337 * s - 1).Prime ∧ (2337 * s + 1).Prime := by
  exact ⟨4800, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 (h1n : 1 ≤ 2338) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2338 * s - 1).Prime ∧ (2338 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 (h1n : 1 ≤ 2339) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2339 * s - 1).Prime ∧ (2339 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 (h1n : 1 ≤ 2340) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2340 * s - 1).Prime ∧ (2340 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 (h1n : 1 ≤ 2341) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2341 * s - 1).Prime ∧ (2341 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 (h1n : 1 ≤ 2342) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2342 * s - 1).Prime ∧ (2342 * s + 1).Prime := by
  exact ⟨3300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2343 (h1n : 1 ≤ 2343) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2343 * s - 1).Prime ∧ (2343 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 (h1n : 1 ≤ 2344) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2344 * s - 1).Prime ∧ (2344 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 (h1n : 1 ≤ 2345) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2345 * s - 1).Prime ∧ (2345 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 (h1n : 1 ≤ 2346) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2346 * s - 1).Prime ∧ (2346 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 (h1n : 1 ≤ 2347) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2347 * s - 1).Prime ∧ (2347 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 (h1n : 1 ≤ 2348) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2348 * s - 1).Prime ∧ (2348 * s + 1).Prime := by
  exact ⟨3930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2349 (h1n : 1 ≤ 2349) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2349 * s - 1).Prime ∧ (2349 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 (h1n : 1 ≤ 2350) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2350 * s - 1).Prime ∧ (2350 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2351 (h1n : 1 ≤ 2351) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2351 * s - 1).Prime ∧ (2351 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 (h1n : 1 ≤ 2352) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2352 * s - 1).Prime ∧ (2352 * s + 1).Prime := by
  exact ⟨1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2353 (h1n : 1 ≤ 2353) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2353 * s - 1).Prime ∧ (2353 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 (h1n : 1 ≤ 2354) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2354 * s - 1).Prime ∧ (2354 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2355 (h1n : 1 ≤ 2355) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2355 * s - 1).Prime ∧ (2355 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 (h1n : 1 ≤ 2356) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2356 * s - 1).Prime ∧ (2356 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2357 (h1n : 1 ≤ 2357) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2357 * s - 1).Prime ∧ (2357 * s + 1).Prime := by
  exact ⟨4650, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 (h1n : 1 ≤ 2358) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2358 * s - 1).Prime ∧ (2358 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2359 (h1n : 1 ≤ 2359) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2359 * s - 1).Prime ∧ (2359 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 (h1n : 1 ≤ 2360) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2360 * s - 1).Prime ∧ (2360 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2361 (h1n : 1 ≤ 2361) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2361 * s - 1).Prime ∧ (2361 * s + 1).Prime := by
  exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 (h1n : 1 ≤ 2362) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2362 * s - 1).Prime ∧ (2362 * s + 1).Prime := by
  exact ⟨6300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2363 (h1n : 1 ≤ 2363) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2363 * s - 1).Prime ∧ (2363 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2364 (h1n : 1 ≤ 2364) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2364 * s - 1).Prime ∧ (2364 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2365 (h1n : 1 ≤ 2365) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2365 * s - 1).Prime ∧ (2365 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 (h1n : 1 ≤ 2366) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2366 * s - 1).Prime ∧ (2366 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2367 (h1n : 1 ≤ 2367) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2367 * s - 1).Prime ∧ (2367 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 (h1n : 1 ≤ 2368) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2368 * s - 1).Prime ∧ (2368 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2369 (h1n : 1 ≤ 2369) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2369 * s - 1).Prime ∧ (2369 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2370 (h1n : 1 ≤ 2370) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2370 * s - 1).Prime ∧ (2370 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2371 (h1n : 1 ≤ 2371) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2371 * s - 1).Prime ∧ (2371 * s + 1).Prime := by
  exact ⟨348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 (h1n : 1 ≤ 2372) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2372 * s - 1).Prime ∧ (2372 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2373 (h1n : 1 ≤ 2373) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2373 * s - 1).Prime ∧ (2373 * s + 1).Prime := by
  exact ⟨3930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 (h1n : 1 ≤ 2374) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2374 * s - 1).Prime ∧ (2374 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2375 (h1n : 1 ≤ 2375) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2375 * s - 1).Prime ∧ (2375 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2376 (h1n : 1 ≤ 2376) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2376 * s - 1).Prime ∧ (2376 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2377 (h1n : 1 ≤ 2377) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2377 * s - 1).Prime ∧ (2377 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 (h1n : 1 ≤ 2378) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2378 * s - 1).Prime ∧ (2378 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2379 (h1n : 1 ≤ 2379) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2379 * s - 1).Prime ∧ (2379 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 (h1n : 1 ≤ 2380) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2380 * s - 1).Prime ∧ (2380 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2381 (h1n : 1 ≤ 2381) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2381 * s - 1).Prime ∧ (2381 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 (h1n : 1 ≤ 2382) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2382 * s - 1).Prime ∧ (2382 * s + 1).Prime := by
  exact ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2383 (h1n : 1 ≤ 2383) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2383 * s - 1).Prime ∧ (2383 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 (h1n : 1 ≤ 2384) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2384 * s - 1).Prime ∧ (2384 * s + 1).Prime := by
  exact ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2385 (h1n : 1 ≤ 2385) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2385 * s - 1).Prime ∧ (2385 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 (h1n : 1 ≤ 2386) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (2386 * s - 1).Prime ∧ (2386 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2237_2261 (n : ℕ) (hlo : 2237 ≤ n) (hhi : n ≤ 2261) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_2237 h0
  · exact exists_2238 h0
  · exact exists_2239 h0
  · exact exists_2240 h0
  · exact exists_2241 h0
  · exact exists_2242 h0
  · exact exists_2243 h0
  · exact exists_2244 h0
  · exact exists_2245 h0
  · exact exists_2246 h0
  · exact exists_2247 h0
  · exact exists_2248 h0
  · exact exists_2249 h0
  · exact exists_2250 h0
  · exact exists_2251 h0
  · exact exists_2252 h0
  · exact exists_2253 h0
  · exact exists_2254 h0
  · exact exists_2255 h0
  · exact exists_2256 h0
  · exact exists_2257 h0
  · exact exists_2258 h0
  · exact exists_2259 h0
  · exact exists_2260 h0
  · exact exists_2261 h0
private theorem block_2262_2286 (n : ℕ) (hlo : 2262 ≤ n) (hhi : n ≤ 2286) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_2262 h0
  · exact exists_2263 h0
  · exact exists_2264 h0
  · exact exists_2265 h0
  · exact exists_2266 h0
  · exact exists_2267 h0
  · exact exists_2268 h0
  · exact exists_2269 h0
  · exact exists_2270 h0
  · exact exists_2271 h0
  · exact exists_2272 h0
  · exact exists_2273 h0
  · exact exists_2274 h0
  · exact exists_2275 h0
  · exact exists_2276 h0
  · exact exists_2277 h0
  · exact exists_2278 h0
  · exact exists_2279 h0
  · exact exists_2280 h0
  · exact exists_2281 h0
  · exact exists_2282 h0
  · exact exists_2283 h0
  · exact exists_2284 h0
  · exact exists_2285 h0
  · exact exists_2286 h0
private theorem block_2287_2311 (n : ℕ) (hlo : 2287 ≤ n) (hhi : n ≤ 2311) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_2287 h0
  · exact exists_2288 h0
  · exact exists_2289 h0
  · exact exists_2290 h0
  · exact exists_2291 h0
  · exact exists_2292 h0
  · exact exists_2293 h0
  · exact exists_2294 h0
  · exact exists_2295 h0
  · exact exists_2296 h0
  · exact exists_2297 h0
  · exact exists_2298 h0
  · exact exists_2299 h0
  · exact exists_2300 h0
  · exact exists_2301 h0
  · exact exists_2302 h0
  · exact exists_2303 h0
  · exact exists_2304 h0
  · exact exists_2305 h0
  · exact exists_2306 h0
  · exact exists_2307 h0
  · exact exists_2308 h0
  · exact exists_2309 h0
  · exact exists_2310 h0
  · exact exists_2311 h0
private theorem block_2312_2336 (n : ℕ) (hlo : 2312 ≤ n) (hhi : n ≤ 2336) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_2312 h0
  · exact exists_2313 h0
  · exact exists_2314 h0
  · exact exists_2315 h0
  · exact exists_2316 h0
  · exact exists_2317 h0
  · exact exists_2318 h0
  · exact exists_2319 h0
  · exact exists_2320 h0
  · exact exists_2321 h0
  · exact exists_2322 h0
  · exact exists_2323 h0
  · exact exists_2324 h0
  · exact exists_2325 h0
  · exact exists_2326 h0
  · exact exists_2327 h0
  · exact exists_2328 h0
  · exact exists_2329 h0
  · exact exists_2330 h0
  · exact exists_2331 h0
  · exact exists_2332 h0
  · exact exists_2333 h0
  · exact exists_2334 h0
  · exact exists_2335 h0
  · exact exists_2336 h0
private theorem block_2337_2361 (n : ℕ) (hlo : 2337 ≤ n) (hhi : n ≤ 2361) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_2337 h0
  · exact exists_2338 h0
  · exact exists_2339 h0
  · exact exists_2340 h0
  · exact exists_2341 h0
  · exact exists_2342 h0
  · exact exists_2343 h0
  · exact exists_2344 h0
  · exact exists_2345 h0
  · exact exists_2346 h0
  · exact exists_2347 h0
  · exact exists_2348 h0
  · exact exists_2349 h0
  · exact exists_2350 h0
  · exact exists_2351 h0
  · exact exists_2352 h0
  · exact exists_2353 h0
  · exact exists_2354 h0
  · exact exists_2355 h0
  · exact exists_2356 h0
  · exact exists_2357 h0
  · exact exists_2358 h0
  · exact exists_2359 h0
  · exact exists_2360 h0
  · exact exists_2361 h0
private theorem block_2362_2386 (n : ℕ) (hlo : 2362 ≤ n) (hhi : n ≤ 2386) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_2362 h0
  · exact exists_2363 h0
  · exact exists_2364 h0
  · exact exists_2365 h0
  · exact exists_2366 h0
  · exact exists_2367 h0
  · exact exists_2368 h0
  · exact exists_2369 h0
  · exact exists_2370 h0
  · exact exists_2371 h0
  · exact exists_2372 h0
  · exact exists_2373 h0
  · exact exists_2374 h0
  · exact exists_2375 h0
  · exact exists_2376 h0
  · exact exists_2377 h0
  · exact exists_2378 h0
  · exact exists_2379 h0
  · exact exists_2380 h0
  · exact exists_2381 h0
  · exact exists_2382 h0
  · exact exists_2383 h0
  · exact exists_2384 h0
  · exact exists_2385 h0
  · exact exists_2386 h0

private theorem of_range (n : ℕ) (hlo : 2237 ≤ n) (hN : n ≤ 2386) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  rcases Nat.lt_or_ge n 2262 with h2262 | h2262
  · exact block_2237_2261 n hlo (Nat.lt_succ_iff.mp h2262) h0
  rcases Nat.lt_or_ge n 2287 with h2287 | h2287
  · exact block_2262_2286 n h2262 (Nat.lt_succ_iff.mp h2287) h0
  rcases Nat.lt_or_ge n 2312 with h2312 | h2312
  · exact block_2287_2311 n h2287 (Nat.lt_succ_iff.mp h2312) h0
  rcases Nat.lt_or_ge n 2337 with h2337 | h2337
  · exact block_2312_2336 n h2312 (Nat.lt_succ_iff.mp h2337) h0
  rcases Nat.lt_or_ge n 2362 with h2362 | h2362
  · exact block_2337_2361 n h2337 (Nat.lt_succ_iff.mp h2362) h0
  exact block_2362_2386 n h2362 hN h0

def H1 : Prop := ∀ n : ℕ, 2236 < n → n ≤ 2386 → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop := ∀ n : ℕ, 2386 < n → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2237 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2386
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
