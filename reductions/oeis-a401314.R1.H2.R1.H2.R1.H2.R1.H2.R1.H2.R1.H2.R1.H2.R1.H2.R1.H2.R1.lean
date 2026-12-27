import OMAReductions.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2350 (cases in [2201, 2350]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_2201 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2201) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4402 = 1178) (by decide : step^[15] 1178 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2202 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2202) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4404 = 4704) (by decide : step^[15] 4704 = 1258)) (by decide : step^[15] 1258 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_2203 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2203) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4406 = 2354) (by decide : step^[15] 2354 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_2204 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2204) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4408 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2205 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2205) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4410 = 394) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2206 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2206) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4412 = 4714) (by decide : step^[15] 4714 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2207 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2207) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4414 = 9431) (by decide : step^[15] 9431 = 5036)) (by decide : step^[15] 5036 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2208 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2208) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4416 = 1179) (by decide : step^[15] 1179 = 1260)) (by decide : step^[15] 1260 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2209 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2209) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4418 = 2362) (by decide : step^[15] 2362 = 105)) (by decide : step^[15] 105 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2210 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2210) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4420 = 4721) (by decide : step^[15] 4721 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2211 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2211) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4422 = 790) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2212 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2212) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4424 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_2213 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2213) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4426 = 4738) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2214 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2214) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4428 = 2366) (by decide : step^[15] 2366 = 5057)) (by decide : step^[15] 5057 = 112)) (by decide : step^[15] 112 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_2215 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2215) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4430 = 4733) (by decide : step^[15] 4733 = 5055)) (by decide : step^[15] 5055 = 21596)) (by decide : step^[15] 21596 = 480)) (by decide : step^[15] 480 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2216 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2216) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4432 = 14206) (by decide : step^[15] 14206 = 30344)) (by decide : step^[15] 30344 = 337)) (by decide : step^[15] 337 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2217 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2217) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4434 = 9476) (by decide : step^[15] 9476 = 5062)) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2218 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2218) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4436 = 227446) (by decide : step^[15] 227446 = 242890)) (by decide : step^[15] 242890 = 10808)) (by decide : step^[15] 10808 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_2219 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2219) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4438 = 2374) (by decide : step^[15] 2374 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2220 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2220) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4440 = 1187) (by decide : step^[15] 1187 = 30454)) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_2221 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2221) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4442 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2222 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2222) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4444 = 4750) (by decide : step^[15] 4750 = 5075)) (by decide : step^[15] 5075 = 65050)) (by decide : step^[15] 65050 = 2895)) (by decide : step^[15] 2895 = 74222)) (by decide : step^[15] 74222 = 6605)) (by decide : step^[15] 6605 = 14110)) (by decide : step^[15] 14110 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2223 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2223) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4446 = 9502) (by decide : step^[15] 9502 = 20302)) (by decide : step^[15] 20302 = 10841)) (by decide : step^[15] 10841 = 11582)) (by decide : step^[15] 11582 = 24740)) (by decide : step^[15] 24740 = 26422)) (by decide : step^[15] 26422 = 2351)) (by decide : step^[15] 2351 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_2224 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2224) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4448 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2225 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2225) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4450 = 598) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2226 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2226) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4452 = 1190) (by decide : step^[15] 1190 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2227 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2227) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4454 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2228 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2228) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4456 = 49) (by decide : step^[15] 49 = 2))⟩
private theorem exists_2229 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2229) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4458 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2230 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2230) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4460 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2231 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2231) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4462 = 9538) (by decide : step^[15] 9538 = 1274)) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2232 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2232) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4464 = 57226) (by decide : step^[15] 57226 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2233 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2233) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4466 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2234 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2234) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4468 = 57274) (by decide : step^[15] 57274 = 5098)) (by decide : step^[15] 5098 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_2235 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2235) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4470 = 4778) (by decide : step^[15] 4778 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2236 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2236) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4472 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2237 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2237) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4474 = 4786) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2238 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2238) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4476 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2239 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2239) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4478 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2240 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2240) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4480 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_2241 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2241) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4482 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_2242 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2242) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4484 = 1197) (by decide : step^[15] 1197 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2243 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2243) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4486 = 16) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2244 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2244) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4488 = 16) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2245 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2245) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4490 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2246 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2246) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4492 = 9598) (by decide : step^[15] 9598 = 10251)) (by decide : step^[15] 10251 = 456)) (by decide : step^[15] 456 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2247 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2247) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4494 = 2402) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_2248 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2248) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4496 = 2402) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_2249 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2249) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4498 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2250 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2250) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4500 = 2403) (by decide : step^[15] 2403 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2251 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2251) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4502 = 2410) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_2252 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2252) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4504 = 2410) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_2253 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2253) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4506 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2254 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2254) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4508 = 602) (by decide : step^[8] 602 = 2))⟩
private theorem exists_2255 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2255) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4510 = 9638) (by decide : step^[15] 9638 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_2256 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2256) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4512 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2257 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2257) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4514 = 100) (by decide : step^[9] 100 = 2))⟩
private theorem exists_2258 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2258) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4516 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2259 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2259) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4518 = 402) (by decide : step^[10] 402 = 2))⟩
private theorem exists_2260 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2260) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4520 = 4829) (by decide : step^[15] 4829 = 2579)) (by decide : step^[15] 2579 = 1378)) (by decide : step^[15] 1378 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2261 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2261) = 2 :=
  ⟨10, by decide⟩
private theorem exists_2262 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2262) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4524 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2263 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2263) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4526 = 201) (by decide : step^[10] 201 = 2))⟩
private theorem exists_2264 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2264) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4528 = 2418) (by decide : step^[15] 2418 = 2590)) (by decide : step^[15] 2590 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2265 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2265) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4530 = 404) (by decide : step^[15] 404 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2266 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2266) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4532 = 4841) (by decide : step^[15] 4841 = 5171)) (by decide : step^[15] 5171 = 66278)) (by decide : step^[15] 66278 = 2949)) (by decide : step^[15] 2949 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2267 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2267) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4534 = 4846) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_2268 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2268) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4536 = 4858) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2269 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2269) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4538 = 809) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2270 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2270) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4540 = 58198) (by decide : step^[15] 58198 = 31076)) (by decide : step^[15] 31076 = 33190)) (by decide : step^[15] 33190 = 2954)) (by decide : step^[11] 2954 = 2))⟩
private theorem exists_2271 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2271) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4542 = 9706) (by decide : step^[15] 9706 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2272 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2272) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4544 = 14566) (by decide : step^[15] 14566 = 1946)) (by decide : step^[15] 1946 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2273 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2273) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4546 = 4859) (by decide : step^[15] 4859 = 5190)) (by decide : step^[15] 5190 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2274 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2274) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4548 = 29150) (by decide : step^[15] 29150 = 62261)) (by decide : step^[15] 62261 = 199466)) (by decide : step^[15] 199466 = 370)) (by decide : step^[15] 370 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2275 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2275) = 2 :=
  ⟨10, by decide⟩
private theorem exists_2276 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2276) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4552 = 608) (by decide : step^[15] 608 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2277 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2277) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4554 = 1222) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2278 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2278) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4556 = 101) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2279 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2279) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4558 = 4870) (by decide : step^[15] 4870 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2280 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2280) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4560 = 101) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2281 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2281) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4562 = 2438) (by decide : step^[15] 2438 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2282 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2282) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4564 = 58502) (by decide : step^[15] 58502 = 108)) (by decide : step^[15] 108 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2283 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2283) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4566 = 101) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_2284 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2284) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4568 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2285 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2285) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4570 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2286 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2286) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4572 = 1221) (by decide : step^[15] 1221 = 1306)) (by decide : step^[15] 1306 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2287 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2287) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4574 = 9773) (by decide : step^[15] 9773 = 10437)) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_2288 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2288) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4576 = 2446) (by decide : step^[15] 2446 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2289 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2289) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4578 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2290 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2290) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4580 = 4894) (by decide : step^[15] 4894 = 218)) (by decide : step^[15] 218 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2291 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2291) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4582 = 2450) (by decide : step^[15] 2450 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2292 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2292) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4584 = 2450) (by decide : step^[15] 2450 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2293 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2293) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4586 = 206) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2294 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2294) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4588 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2295 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2295) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4590 = 204) (by decide : step^[15] 204 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2296 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2296) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4592 = 29434) (by decide : step^[15] 29434 = 1310)) (by decide : step^[15] 1310 = 2806)) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2297 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2297) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4594 = 204) (by decide : step^[15] 204 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2298 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2298) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4596 = 117826) (by decide : step^[15] 117826 = 2621)) (by decide : step^[15] 2621 = 1400)) (by decide : step^[15] 1400 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_2299 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2299) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4598 = 4913) (by decide : step^[15] 4913 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2300 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2300) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4600 = 102) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2301 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2301) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4602 = 410) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2302 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2302) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4604 = 29510) (by decide : step^[15] 29510 = 2627)) (by decide : step^[15] 2627 = 2807)) (by decide : step^[15] 2807 = 2998)) (by decide : step^[15] 2998 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2303 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2303) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4606 = 19682) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_2304 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2304) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4608 = 25) (by decide : step^[15] 25 = 2))⟩
private theorem exists_2305 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2305) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4610 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2306 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2306) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4612 = 2463) (by decide : step^[15] 2463 = 5262)) (by decide : step^[15] 5262 = 1406)) (by decide : step^[15] 1406 = 1503)) (by decide : step^[15] 1503 = 38546)) (by decide : step^[15] 38546 = 1715)) (by decide : step^[15] 1715 = 43982)) (by decide : step^[15] 43982 = 46970)) (by decide : step^[15] 46970 = 100330)) (by decide : step^[15] 100330 = 8930)) (by decide : step^[15] 8930 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2307 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2307) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4614 = 2470) (by decide : step^[15] 2470 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2308 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2308) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4616 = 2470) (by decide : step^[15] 2470 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2309 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2309) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4618 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_2310 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2310) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4620 = 205) (by decide : step^[15] 205 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2311 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2311) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4622 = 411) (by decide : step^[15] 411 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_2312 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2312) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4624 = 4940) (by decide : step^[15] 4940 = 5278)) (by decide : step^[15] 5278 = 470)) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2313 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2313) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4626 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_2314 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2314) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4628 = 4943) (by decide : step^[15] 4943 = 126710)) (by decide : step^[15] 126710 = 33828)) (by decide : step^[15] 33828 = 72251)) (by decide : step^[15] 72251 = 6430)) (by decide : step^[15] 6430 = 572)) (by decide : step^[15] 572 = 1838)) (by decide : step^[15] 1838 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2315 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2315) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4630 = 206) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2316 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2316) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4632 = 206) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2317 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2317) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4634 = 17) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2318 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2318) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4636 = 1238) (by decide : step^[15] 1238 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2319 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2319) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4638 = 413) (by decide : step^[15] 413 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_2320 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2320) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4640 = 2482) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2321 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2321) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4642 = 17) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2322 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2322) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4644 = 9922) (by decide : step^[15] 9922 = 5300)) (by decide : step^[15] 5300 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_2323 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2323) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4646 = 9934) (by decide : step^[15] 9934 = 21221)) (by decide : step^[15] 21221 = 5666)) (by decide : step^[15] 5666 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2324 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2324) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4648 = 9934) (by decide : step^[15] 9934 = 21221)) (by decide : step^[15] 21221 = 5666)) (by decide : step^[15] 5666 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2325 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2325) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4650 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2326 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2326) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4652 = 621) (by decide : step^[15] 621 = 1330)) (by decide : step^[15] 1330 = 59)) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_2327 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2327) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4654 = 207) (by decide : step^[15] 207 = 2666)) (by decide : step^[15] 2666 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2328 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2328) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4656 = 103) (by decide : step^[15] 103 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_2329 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2329) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4658 = 207) (by decide : step^[15] 207 = 2666)) (by decide : step^[15] 2666 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2330 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2330) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4660 = 4978) (by decide : step^[15] 4978 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_2331 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2331) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4662 = 9962) (by decide : step^[15] 9962 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_2332 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2332) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4664 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2333 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2333) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4666 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_2334 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2334) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4668 = 1246) (by decide : step^[15] 1246 = 666)) (by decide : step^[15] 666 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2335 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2335) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4670 = 4990) (by decide : step^[15] 4990 = 10661)) (by decide : step^[15] 10661 = 474)) (by decide : step^[15] 474 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_2336 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2336) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4672 = 29950) (by decide : step^[15] 29950 = 63969)) (by decide : step^[15] 63969 = 68314)) (by decide : step^[15] 68314 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_2337 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2337) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4674 = 104) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_2338 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2338) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4676 = 119878) (by decide : step^[15] 119878 = 444)) (by decide : step^[15] 444 = 5710)) (by decide : step^[15] 5710 = 12202)) (by decide : step^[15] 12202 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_2339 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2339) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4678 = 418) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2340 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2340) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4680 = 5002) (by decide : step^[15] 5002 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2341 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2341) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4682 = 418) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_2342 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2342) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4684 = 104) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_2343 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2343) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4686 = 208) (by decide : step^[15] 208 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_2344 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2344) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4688 = 30050) (by decide : step^[15] 30050 = 167)) (by decide : step^[15] 167 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2345 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2345) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4690 = 417) (by decide : step^[15] 417 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_2346 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2346) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4692 = 10023) (by decide : step^[15] 10023 = 21410)) (by decide : step^[15] 21410 = 953)) (by decide : step^[15] 953 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_2347 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2347) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4694 = 2510) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2348 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2348) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4696 = 2510) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_2349 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2349) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4698 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_2350 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 2350) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4700 = 5021) (by decide : step^[15] 5021 = 18)) (by decide : step^[12] 18 = 2))⟩

private theorem block_2201_2225 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2225) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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

def H1 : Prop := ∀ n : ℕ, 2200 < n → n ≤ 2350 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 2350 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
