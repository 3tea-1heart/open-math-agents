import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a330775.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 6350 (cases in [6201, 6350]). -/

namespace OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_6201 (hp : Nat.Prime 6201) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6201 ∧ Nat.Prime (m * 6201 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6202 (hp : Nat.Prime 6202) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6202 ∧ Nat.Prime (m * 6202 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6203 (hp : Nat.Prime 6203) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6203 ∧ Nat.Prime (m * 6203 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6204 (hp : Nat.Prime 6204) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6204 ∧ Nat.Prime (m * 6204 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6205 (hp : Nat.Prime 6205) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6205 ∧ Nat.Prime (m * 6205 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6206 (hp : Nat.Prime 6206) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6206 ∧ Nat.Prime (m * 6206 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6207 (hp : Nat.Prime 6207) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6207 ∧ Nat.Prime (m * 6207 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6208 (hp : Nat.Prime 6208) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6208 ∧ Nat.Prime (m * 6208 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6209 (hp : Nat.Prime 6209) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6209 ∧ Nat.Prime (m * 6209 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6210 (hp : Nat.Prime 6210) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6210 ∧ Nat.Prime (m * 6210 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6211 (hp : Nat.Prime 6211) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6211 ∧ Nat.Prime (m * 6211 + 1) :=
  ⟨16, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6212 (hp : Nat.Prime 6212) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6212 ∧ Nat.Prime (m * 6212 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6213 (hp : Nat.Prime 6213) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6213 ∧ Nat.Prime (m * 6213 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6214 (hp : Nat.Prime 6214) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6214 ∧ Nat.Prime (m * 6214 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6215 (hp : Nat.Prime 6215) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6215 ∧ Nat.Prime (m * 6215 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6216 (hp : Nat.Prime 6216) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6216 ∧ Nat.Prime (m * 6216 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6217 (hp : Nat.Prime 6217) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6217 ∧ Nat.Prime (m * 6217 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6218 (hp : Nat.Prime 6218) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6218 ∧ Nat.Prime (m * 6218 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6219 (hp : Nat.Prime 6219) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6219 ∧ Nat.Prime (m * 6219 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6220 (hp : Nat.Prime 6220) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6220 ∧ Nat.Prime (m * 6220 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6221 (hp : Nat.Prime 6221) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6221 ∧ Nat.Prime (m * 6221 + 1) :=
  ⟨12, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6222 (hp : Nat.Prime 6222) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6222 ∧ Nat.Prime (m * 6222 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6223 (hp : Nat.Prime 6223) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6223 ∧ Nat.Prime (m * 6223 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6224 (hp : Nat.Prime 6224) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6224 ∧ Nat.Prime (m * 6224 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6225 (hp : Nat.Prime 6225) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6225 ∧ Nat.Prime (m * 6225 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6226 (hp : Nat.Prime 6226) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6226 ∧ Nat.Prime (m * 6226 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6227 (hp : Nat.Prime 6227) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6227 ∧ Nat.Prime (m * 6227 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6228 (hp : Nat.Prime 6228) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6228 ∧ Nat.Prime (m * 6228 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6229 (hp : Nat.Prime 6229) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6229 ∧ Nat.Prime (m * 6229 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6230 (hp : Nat.Prime 6230) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6230 ∧ Nat.Prime (m * 6230 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6231 (hp : Nat.Prime 6231) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6231 ∧ Nat.Prime (m * 6231 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6232 (hp : Nat.Prime 6232) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6232 ∧ Nat.Prime (m * 6232 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6233 (hp : Nat.Prime 6233) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6233 ∧ Nat.Prime (m * 6233 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6234 (hp : Nat.Prime 6234) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6234 ∧ Nat.Prime (m * 6234 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6235 (hp : Nat.Prime 6235) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6235 ∧ Nat.Prime (m * 6235 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6236 (hp : Nat.Prime 6236) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6236 ∧ Nat.Prime (m * 6236 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6237 (hp : Nat.Prime 6237) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6237 ∧ Nat.Prime (m * 6237 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6238 (hp : Nat.Prime 6238) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6238 ∧ Nat.Prime (m * 6238 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6239 (hp : Nat.Prime 6239) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6239 ∧ Nat.Prime (m * 6239 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6240 (hp : Nat.Prime 6240) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6240 ∧ Nat.Prime (m * 6240 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6241 (hp : Nat.Prime 6241) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6241 ∧ Nat.Prime (m * 6241 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6242 (hp : Nat.Prime 6242) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6242 ∧ Nat.Prime (m * 6242 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6243 (hp : Nat.Prime 6243) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6243 ∧ Nat.Prime (m * 6243 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6244 (hp : Nat.Prime 6244) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6244 ∧ Nat.Prime (m * 6244 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6245 (hp : Nat.Prime 6245) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6245 ∧ Nat.Prime (m * 6245 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6246 (hp : Nat.Prime 6246) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6246 ∧ Nat.Prime (m * 6246 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6247 (hp : Nat.Prime 6247) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6247 ∧ Nat.Prime (m * 6247 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6248 (hp : Nat.Prime 6248) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6248 ∧ Nat.Prime (m * 6248 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6249 (hp : Nat.Prime 6249) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6249 ∧ Nat.Prime (m * 6249 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6250 (hp : Nat.Prime 6250) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6250 ∧ Nat.Prime (m * 6250 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6251 (hp : Nat.Prime 6251) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6251 ∧ Nat.Prime (m * 6251 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6252 (hp : Nat.Prime 6252) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6252 ∧ Nat.Prime (m * 6252 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6253 (hp : Nat.Prime 6253) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6253 ∧ Nat.Prime (m * 6253 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6254 (hp : Nat.Prime 6254) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6254 ∧ Nat.Prime (m * 6254 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6255 (hp : Nat.Prime 6255) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6255 ∧ Nat.Prime (m * 6255 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6256 (hp : Nat.Prime 6256) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6256 ∧ Nat.Prime (m * 6256 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6257 (hp : Nat.Prime 6257) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6257 ∧ Nat.Prime (m * 6257 + 1) :=
  ⟨20, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6258 (hp : Nat.Prime 6258) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6258 ∧ Nat.Prime (m * 6258 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6259 (hp : Nat.Prime 6259) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6259 ∧ Nat.Prime (m * 6259 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6260 (hp : Nat.Prime 6260) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6260 ∧ Nat.Prime (m * 6260 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6261 (hp : Nat.Prime 6261) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6261 ∧ Nat.Prime (m * 6261 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6262 (hp : Nat.Prime 6262) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6262 ∧ Nat.Prime (m * 6262 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6263 (hp : Nat.Prime 6263) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6263 ∧ Nat.Prime (m * 6263 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6264 (hp : Nat.Prime 6264) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6264 ∧ Nat.Prime (m * 6264 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6265 (hp : Nat.Prime 6265) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6265 ∧ Nat.Prime (m * 6265 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6266 (hp : Nat.Prime 6266) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6266 ∧ Nat.Prime (m * 6266 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6267 (hp : Nat.Prime 6267) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6267 ∧ Nat.Prime (m * 6267 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6268 (hp : Nat.Prime 6268) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6268 ∧ Nat.Prime (m * 6268 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6269 (hp : Nat.Prime 6269) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6269 ∧ Nat.Prime (m * 6269 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6270 (hp : Nat.Prime 6270) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6270 ∧ Nat.Prime (m * 6270 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6271 (hp : Nat.Prime 6271) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6271 ∧ Nat.Prime (m * 6271 + 1) :=
  ⟨12, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6272 (hp : Nat.Prime 6272) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6272 ∧ Nat.Prime (m * 6272 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6273 (hp : Nat.Prime 6273) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6273 ∧ Nat.Prime (m * 6273 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6274 (hp : Nat.Prime 6274) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6274 ∧ Nat.Prime (m * 6274 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6275 (hp : Nat.Prime 6275) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6275 ∧ Nat.Prime (m * 6275 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6276 (hp : Nat.Prime 6276) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6276 ∧ Nat.Prime (m * 6276 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6277 (hp : Nat.Prime 6277) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6277 ∧ Nat.Prime (m * 6277 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6278 (hp : Nat.Prime 6278) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6278 ∧ Nat.Prime (m * 6278 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6279 (hp : Nat.Prime 6279) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6279 ∧ Nat.Prime (m * 6279 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6280 (hp : Nat.Prime 6280) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6280 ∧ Nat.Prime (m * 6280 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6281 (hp : Nat.Prime 6281) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6281 ∧ Nat.Prime (m * 6281 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6282 (hp : Nat.Prime 6282) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6282 ∧ Nat.Prime (m * 6282 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6283 (hp : Nat.Prime 6283) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6283 ∧ Nat.Prime (m * 6283 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6284 (hp : Nat.Prime 6284) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6284 ∧ Nat.Prime (m * 6284 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6285 (hp : Nat.Prime 6285) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6285 ∧ Nat.Prime (m * 6285 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6286 (hp : Nat.Prime 6286) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6286 ∧ Nat.Prime (m * 6286 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6287 (hp : Nat.Prime 6287) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6287 ∧ Nat.Prime (m * 6287 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6288 (hp : Nat.Prime 6288) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6288 ∧ Nat.Prime (m * 6288 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6289 (hp : Nat.Prime 6289) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6289 ∧ Nat.Prime (m * 6289 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6290 (hp : Nat.Prime 6290) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6290 ∧ Nat.Prime (m * 6290 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6291 (hp : Nat.Prime 6291) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6291 ∧ Nat.Prime (m * 6291 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6292 (hp : Nat.Prime 6292) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6292 ∧ Nat.Prime (m * 6292 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6293 (hp : Nat.Prime 6293) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6293 ∧ Nat.Prime (m * 6293 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6294 (hp : Nat.Prime 6294) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6294 ∧ Nat.Prime (m * 6294 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6295 (hp : Nat.Prime 6295) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6295 ∧ Nat.Prime (m * 6295 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6296 (hp : Nat.Prime 6296) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6296 ∧ Nat.Prime (m * 6296 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6297 (hp : Nat.Prime 6297) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6297 ∧ Nat.Prime (m * 6297 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6298 (hp : Nat.Prime 6298) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6298 ∧ Nat.Prime (m * 6298 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6299 (hp : Nat.Prime 6299) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6299 ∧ Nat.Prime (m * 6299 + 1) :=
  ⟨18, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6300 (hp : Nat.Prime 6300) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6300 ∧ Nat.Prime (m * 6300 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6301 (hp : Nat.Prime 6301) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6301 ∧ Nat.Prime (m * 6301 + 1) :=
  ⟨42, by decide, by norm_num, by norm_num, (lucas_prime 264643 13 [2, 3, 7, 6301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_6302 (hp : Nat.Prime 6302) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6302 ∧ Nat.Prime (m * 6302 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6303 (hp : Nat.Prime 6303) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6303 ∧ Nat.Prime (m * 6303 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6304 (hp : Nat.Prime 6304) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6304 ∧ Nat.Prime (m * 6304 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6305 (hp : Nat.Prime 6305) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6305 ∧ Nat.Prime (m * 6305 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6306 (hp : Nat.Prime 6306) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6306 ∧ Nat.Prime (m * 6306 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6307 (hp : Nat.Prime 6307) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6307 ∧ Nat.Prime (m * 6307 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6308 (hp : Nat.Prime 6308) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6308 ∧ Nat.Prime (m * 6308 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6309 (hp : Nat.Prime 6309) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6309 ∧ Nat.Prime (m * 6309 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6310 (hp : Nat.Prime 6310) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6310 ∧ Nat.Prime (m * 6310 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6311 (hp : Nat.Prime 6311) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6311 ∧ Nat.Prime (m * 6311 + 1) :=
  ⟨32, by decide, by norm_num, by norm_num, (lucas_prime 201953 3 [2, 2, 2, 2, 2, 6311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_6312 (hp : Nat.Prime 6312) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6312 ∧ Nat.Prime (m * 6312 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6313 (hp : Nat.Prime 6313) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6313 ∧ Nat.Prime (m * 6313 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6314 (hp : Nat.Prime 6314) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6314 ∧ Nat.Prime (m * 6314 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6315 (hp : Nat.Prime 6315) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6315 ∧ Nat.Prime (m * 6315 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6316 (hp : Nat.Prime 6316) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6316 ∧ Nat.Prime (m * 6316 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6317 (hp : Nat.Prime 6317) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6317 ∧ Nat.Prime (m * 6317 + 1) :=
  ⟨20, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6318 (hp : Nat.Prime 6318) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6318 ∧ Nat.Prime (m * 6318 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6319 (hp : Nat.Prime 6319) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6319 ∧ Nat.Prime (m * 6319 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6320 (hp : Nat.Prime 6320) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6320 ∧ Nat.Prime (m * 6320 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6321 (hp : Nat.Prime 6321) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6321 ∧ Nat.Prime (m * 6321 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6322 (hp : Nat.Prime 6322) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6322 ∧ Nat.Prime (m * 6322 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6323 (hp : Nat.Prime 6323) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6323 ∧ Nat.Prime (m * 6323 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6324 (hp : Nat.Prime 6324) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6324 ∧ Nat.Prime (m * 6324 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6325 (hp : Nat.Prime 6325) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6325 ∧ Nat.Prime (m * 6325 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6326 (hp : Nat.Prime 6326) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6326 ∧ Nat.Prime (m * 6326 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6327 (hp : Nat.Prime 6327) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6327 ∧ Nat.Prime (m * 6327 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6328 (hp : Nat.Prime 6328) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6328 ∧ Nat.Prime (m * 6328 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6329 (hp : Nat.Prime 6329) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6329 ∧ Nat.Prime (m * 6329 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6330 (hp : Nat.Prime 6330) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6330 ∧ Nat.Prime (m * 6330 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6331 (hp : Nat.Prime 6331) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6331 ∧ Nat.Prime (m * 6331 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6332 (hp : Nat.Prime 6332) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6332 ∧ Nat.Prime (m * 6332 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6333 (hp : Nat.Prime 6333) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6333 ∧ Nat.Prime (m * 6333 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6334 (hp : Nat.Prime 6334) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6334 ∧ Nat.Prime (m * 6334 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6335 (hp : Nat.Prime 6335) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6335 ∧ Nat.Prime (m * 6335 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6336 (hp : Nat.Prime 6336) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6336 ∧ Nat.Prime (m * 6336 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6337 (hp : Nat.Prime 6337) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6337 ∧ Nat.Prime (m * 6337 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6338 (hp : Nat.Prime 6338) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6338 ∧ Nat.Prime (m * 6338 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6339 (hp : Nat.Prime 6339) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6339 ∧ Nat.Prime (m * 6339 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6340 (hp : Nat.Prime 6340) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6340 ∧ Nat.Prime (m * 6340 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6341 (hp : Nat.Prime 6341) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6341 ∧ Nat.Prime (m * 6341 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6342 (hp : Nat.Prime 6342) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6342 ∧ Nat.Prime (m * 6342 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6343 (hp : Nat.Prime 6343) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6343 ∧ Nat.Prime (m * 6343 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6344 (hp : Nat.Prime 6344) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6344 ∧ Nat.Prime (m * 6344 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6345 (hp : Nat.Prime 6345) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6345 ∧ Nat.Prime (m * 6345 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6346 (hp : Nat.Prime 6346) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6346 ∧ Nat.Prime (m * 6346 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6347 (hp : Nat.Prime 6347) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6347 ∧ Nat.Prime (m * 6347 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6348 (hp : Nat.Prime 6348) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6348 ∧ Nat.Prime (m * 6348 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6349 (hp : Nat.Prime 6349) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6349 ∧ Nat.Prime (m * 6349 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6350 (hp : Nat.Prime 6350) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6350 ∧ Nat.Prime (m * 6350 + 1) :=
  by exact absurd hp (by norm_num)

private theorem block_6201_6225 (p : ℕ) (hlo : 6201 ≤ p) (hhi : p ≤ 6225) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6201 h0
  · exact exists_6202 h0
  · exact exists_6203 h0
  · exact exists_6204 h0
  · exact exists_6205 h0
  · exact exists_6206 h0
  · exact exists_6207 h0
  · exact exists_6208 h0
  · exact exists_6209 h0
  · exact exists_6210 h0
  · exact exists_6211 h0
  · exact exists_6212 h0
  · exact exists_6213 h0
  · exact exists_6214 h0
  · exact exists_6215 h0
  · exact exists_6216 h0
  · exact exists_6217 h0
  · exact exists_6218 h0
  · exact exists_6219 h0
  · exact exists_6220 h0
  · exact exists_6221 h0
  · exact exists_6222 h0
  · exact exists_6223 h0
  · exact exists_6224 h0
  · exact exists_6225 h0
private theorem block_6226_6250 (p : ℕ) (hlo : 6226 ≤ p) (hhi : p ≤ 6250) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6226 h0
  · exact exists_6227 h0
  · exact exists_6228 h0
  · exact exists_6229 h0
  · exact exists_6230 h0
  · exact exists_6231 h0
  · exact exists_6232 h0
  · exact exists_6233 h0
  · exact exists_6234 h0
  · exact exists_6235 h0
  · exact exists_6236 h0
  · exact exists_6237 h0
  · exact exists_6238 h0
  · exact exists_6239 h0
  · exact exists_6240 h0
  · exact exists_6241 h0
  · exact exists_6242 h0
  · exact exists_6243 h0
  · exact exists_6244 h0
  · exact exists_6245 h0
  · exact exists_6246 h0
  · exact exists_6247 h0
  · exact exists_6248 h0
  · exact exists_6249 h0
  · exact exists_6250 h0
private theorem block_6251_6275 (p : ℕ) (hlo : 6251 ≤ p) (hhi : p ≤ 6275) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6251 h0
  · exact exists_6252 h0
  · exact exists_6253 h0
  · exact exists_6254 h0
  · exact exists_6255 h0
  · exact exists_6256 h0
  · exact exists_6257 h0
  · exact exists_6258 h0
  · exact exists_6259 h0
  · exact exists_6260 h0
  · exact exists_6261 h0
  · exact exists_6262 h0
  · exact exists_6263 h0
  · exact exists_6264 h0
  · exact exists_6265 h0
  · exact exists_6266 h0
  · exact exists_6267 h0
  · exact exists_6268 h0
  · exact exists_6269 h0
  · exact exists_6270 h0
  · exact exists_6271 h0
  · exact exists_6272 h0
  · exact exists_6273 h0
  · exact exists_6274 h0
  · exact exists_6275 h0
private theorem block_6276_6300 (p : ℕ) (hlo : 6276 ≤ p) (hhi : p ≤ 6300) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6276 h0
  · exact exists_6277 h0
  · exact exists_6278 h0
  · exact exists_6279 h0
  · exact exists_6280 h0
  · exact exists_6281 h0
  · exact exists_6282 h0
  · exact exists_6283 h0
  · exact exists_6284 h0
  · exact exists_6285 h0
  · exact exists_6286 h0
  · exact exists_6287 h0
  · exact exists_6288 h0
  · exact exists_6289 h0
  · exact exists_6290 h0
  · exact exists_6291 h0
  · exact exists_6292 h0
  · exact exists_6293 h0
  · exact exists_6294 h0
  · exact exists_6295 h0
  · exact exists_6296 h0
  · exact exists_6297 h0
  · exact exists_6298 h0
  · exact exists_6299 h0
  · exact exists_6300 h0
private theorem block_6301_6325 (p : ℕ) (hlo : 6301 ≤ p) (hhi : p ≤ 6325) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6301 h0
  · exact exists_6302 h0
  · exact exists_6303 h0
  · exact exists_6304 h0
  · exact exists_6305 h0
  · exact exists_6306 h0
  · exact exists_6307 h0
  · exact exists_6308 h0
  · exact exists_6309 h0
  · exact exists_6310 h0
  · exact exists_6311 h0
  · exact exists_6312 h0
  · exact exists_6313 h0
  · exact exists_6314 h0
  · exact exists_6315 h0
  · exact exists_6316 h0
  · exact exists_6317 h0
  · exact exists_6318 h0
  · exact exists_6319 h0
  · exact exists_6320 h0
  · exact exists_6321 h0
  · exact exists_6322 h0
  · exact exists_6323 h0
  · exact exists_6324 h0
  · exact exists_6325 h0
private theorem block_6326_6350 (p : ℕ) (hlo : 6326 ≤ p) (hhi : p ≤ 6350) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6326 h0
  · exact exists_6327 h0
  · exact exists_6328 h0
  · exact exists_6329 h0
  · exact exists_6330 h0
  · exact exists_6331 h0
  · exact exists_6332 h0
  · exact exists_6333 h0
  · exact exists_6334 h0
  · exact exists_6335 h0
  · exact exists_6336 h0
  · exact exists_6337 h0
  · exact exists_6338 h0
  · exact exists_6339 h0
  · exact exists_6340 h0
  · exact exists_6341 h0
  · exact exists_6342 h0
  · exact exists_6343 h0
  · exact exists_6344 h0
  · exact exists_6345 h0
  · exact exists_6346 h0
  · exact exists_6347 h0
  · exact exists_6348 h0
  · exact exists_6349 h0
  · exact exists_6350 h0

private theorem of_range (p : ℕ) (hlo : 6201 ≤ p) (hN : p ≤ 6350) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rcases Nat.lt_or_ge p 6226 with h6226 | h6226
  · exact block_6201_6225 p hlo (Nat.lt_succ_iff.mp h6226) h0
  rcases Nat.lt_or_ge p 6251 with h6251 | h6251
  · exact block_6226_6250 p h6226 (Nat.lt_succ_iff.mp h6251) h0
  rcases Nat.lt_or_ge p 6276 with h6276 | h6276
  · exact block_6251_6275 p h6251 (Nat.lt_succ_iff.mp h6276) h0
  rcases Nat.lt_or_ge p 6301 with h6301 | h6301
  · exact block_6276_6300 p h6276 (Nat.lt_succ_iff.mp h6301) h0
  rcases Nat.lt_or_ge p 6326 with h6326 | h6326
  · exact block_6301_6325 p h6301 (Nat.lt_succ_iff.mp h6326) h0
  exact block_6326_6350 p h6326 hN h0

def H1 : Prop := ∀ p : ℕ, 6200 < p → p ≤ 6350 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop := ∀ p : ℕ, 6350 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 6201 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 6350
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
