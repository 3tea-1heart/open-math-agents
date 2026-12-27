import OMAReductions.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a292084.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_1201 (hm : 1201 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1201 - 1) * q :=
  by omega
private theorem exists_1202 (hm : 1202 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1202 - 1) * q :=
  ⟨6007, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (hm : 1203 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1203 - 1) * q :=
  by omega
private theorem exists_1204 (hm : 1204 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1204 - 1) * q :=
  ⟨121553, 101, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (hm : 1205 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1205 - 1) * q :=
  by omega
private theorem exists_1206 (hm : 1206 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1206 - 1) * q :=
  ⟨15671, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (hm : 1207 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1207 - 1) * q :=
  by omega
private theorem exists_1208 (hm : 1208 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1208 - 1) * q :=
  ⟨6037, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (hm : 1209 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1209 - 1) * q :=
  by omega
private theorem exists_1210 (hm : 1210 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1210 - 1) * q :=
  ⟨6047, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (hm : 1211 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1211 - 1) * q :=
  by omega
private theorem exists_1212 (hm : 1212 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1212 - 1) * q :=
  ⟨15749, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (hm : 1213 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1213 - 1) * q :=
  by omega
private theorem exists_1214 (hm : 1214 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1214 - 1) * q :=
  ⟨6067, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (hm : 1215 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1215 - 1) * q :=
  by omega
private theorem exists_1216 (hm : 1216 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1216 - 1) * q :=
  ⟨20663, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (hm : 1217 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1217 - 1) * q :=
  by omega
private theorem exists_1218 (hm : 1218 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1218 - 1) * q :=
  ⟨132707, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (hm : 1219 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1219 - 1) * q :=
  by omega
private theorem exists_1220 (hm : 1220 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1220 - 1) * q :=
  ⟨20731, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (hm : 1221 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1221 - 1) * q :=
  by omega
private theorem exists_1222 (hm : 1222 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1222 - 1) * q :=
  ⟨35423, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (hm : 1223 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1223 - 1) * q :=
  by omega
private theorem exists_1224 (hm : 1224 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1224 - 1) * q :=
  ⟨221453, 181, (lucas_prime 221453 3 [2, 2, 7, 11, 719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (hm : 1225 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1225 - 1) * q :=
  by omega
private theorem exists_1226 (hm : 1226 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1226 - 1) * q :=
  ⟨45343, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (hm : 1227 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1227 - 1) * q :=
  by omega
private theorem exists_1228 (hm : 1228 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1228 - 1) * q :=
  ⟨35597, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (hm : 1229 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1229 - 1) * q :=
  by omega
private theorem exists_1230 (hm : 1230 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1230 - 1) * q :=
  ⟨45491, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (hm : 1231 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1231 - 1) * q :=
  by omega
private theorem exists_1232 (hm : 1232 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1232 - 1) * q :=
  ⟨65269, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (hm : 1233 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1233 - 1) * q :=
  by omega
private theorem exists_1234 (hm : 1234 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1234 - 1) * q :=
  ⟨35771, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (hm : 1235 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1235 - 1) * q :=
  by omega
private theorem exists_1236 (hm : 1236 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1236 - 1) * q :=
  ⟨16061, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (hm : 1237 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1237 - 1) * q :=
  by omega
private theorem exists_1238 (hm : 1238 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1238 - 1) * q :=
  ⟨16087, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (hm : 1239 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1239 - 1) * q :=
  by omega
private theorem exists_1240 (hm : 1240 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1240 - 1) * q :=
  ⟨6197, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (hm : 1241 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1241 - 1) * q :=
  by omega
private theorem exists_1242 (hm : 1242 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1242 - 1) * q :=
  ⟨16139, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (hm : 1243 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1243 - 1) * q :=
  by omega
private theorem exists_1244 (hm : 1244 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1244 - 1) * q :=
  ⟨6217, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (hm : 1245 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1245 - 1) * q :=
  by omega
private theorem exists_1246 (hm : 1246 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1246 - 1) * q :=
  ⟨110849, 89, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (hm : 1247 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1247 - 1) * q :=
  by omega
private theorem exists_1248 (hm : 1248 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1248 - 1) * q :=
  ⟨16217, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (hm : 1249 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1249 - 1) * q :=
  by omega
private theorem exists_1250 (hm : 1250 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1250 - 1) * q :=
  ⟨6247, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (hm : 1251 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1251 - 1) * q :=
  by omega
private theorem exists_1252 (hm : 1252 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1252 - 1) * q :=
  ⟨6257, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (hm : 1253 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1253 - 1) * q :=
  by omega
private theorem exists_1254 (hm : 1254 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1254 - 1) * q :=
  ⟨76463, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (hm : 1255 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1255 - 1) * q :=
  by omega
private theorem exists_1256 (hm : 1256 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1256 - 1) * q :=
  ⟨6277, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (hm : 1257 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1257 - 1) * q :=
  by omega
private theorem exists_1258 (hm : 1258 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1258 - 1) * q :=
  ⟨6287, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (hm : 1259 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1259 - 1) * q :=
  by omega
private theorem exists_1260 (hm : 1260 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1260 - 1) * q :=
  ⟨46601, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (hm : 1261 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1261 - 1) * q :=
  by omega
private theorem exists_1262 (hm : 1262 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1262 - 1) * q :=
  ⟨36583, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (hm : 1263 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1263 - 1) * q :=
  by omega
private theorem exists_1264 (hm : 1264 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1264 - 1) * q :=
  ⟨6317, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (hm : 1265 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1265 - 1) * q :=
  by omega
private theorem exists_1266 (hm : 1266 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1266 - 1) * q :=
  ⟨16451, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (hm : 1267 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1267 - 1) * q :=
  by omega
private theorem exists_1268 (hm : 1268 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1268 - 1) * q :=
  ⟨6337, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (hm : 1269 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1269 - 1) * q :=
  by omega
private theorem exists_1270 (hm : 1270 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1270 - 1) * q :=
  ⟨250091, 197, (lucas_prime 250091 2 [2, 5, 89, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (hm : 1271 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1271 - 1) * q :=
  by omega
private theorem exists_1272 (hm : 1272 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1272 - 1) * q :=
  ⟨16529, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (hm : 1273 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1273 - 1) * q :=
  by omega
private theorem exists_1274 (hm : 1274 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1274 - 1) * q :=
  ⟨6367, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (hm : 1275 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1275 - 1) * q :=
  by omega
private theorem exists_1276 (hm : 1276 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1276 - 1) * q :=
  ⟨21683, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (hm : 1277 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1277 - 1) * q :=
  by omega
private theorem exists_1278 (hm : 1278 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1278 - 1) * q :=
  ⟨16607, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (hm : 1279 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1279 - 1) * q :=
  by omega
private theorem exists_1280 (hm : 1280 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1280 - 1) * q :=
  ⟨6397, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (hm : 1281 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1281 - 1) * q :=
  by omega
private theorem exists_1282 (hm : 1282 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1282 - 1) * q :=
  ⟨52541, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (hm : 1283 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1283 - 1) * q :=
  by omega
private theorem exists_1284 (hm : 1284 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1284 - 1) * q :=
  ⟨139901, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (hm : 1285 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1285 - 1) * q :=
  by omega
private theorem exists_1286 (hm : 1286 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1286 - 1) * q :=
  ⟨6427, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (hm : 1287 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1287 - 1) * q :=
  by omega
private theorem exists_1288 (hm : 1288 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1288 - 1) * q :=
  ⟨37337, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (hm : 1289 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1289 - 1) * q :=
  by omega
private theorem exists_1290 (hm : 1290 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1290 - 1) * q :=
  ⟨16763, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (hm : 1291 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1291 - 1) * q :=
  by omega
private theorem exists_1292 (hm : 1292 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1292 - 1) * q :=
  ⟨52951, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (hm : 1293 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1293 - 1) * q :=
  by omega
private theorem exists_1294 (hm : 1294 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1294 - 1) * q :=
  ⟨37511, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (hm : 1295 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1295 - 1) * q :=
  by omega
private theorem exists_1296 (hm : 1296 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1296 - 1) * q :=
  ⟨47933, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (hm : 1297 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1297 - 1) * q :=
  by omega
private theorem exists_1298 (hm : 1298 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1298 - 1) * q :=
  ⟨53197, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (hm : 1299 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1299 - 1) * q :=
  by omega
private theorem exists_1300 (hm : 1300 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1300 - 1) * q :=
  ⟨22091, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (hm : 1301 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1301 - 1) * q :=
  by omega
private theorem exists_1302 (hm : 1302 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1302 - 1) * q :=
  ⟨95009, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (hm : 1303 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1303 - 1) * q :=
  by omega
private theorem exists_1304 (hm : 1304 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1304 - 1) * q :=
  ⟨22159, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (hm : 1305 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1305 - 1) * q :=
  by omega
private theorem exists_1306 (hm : 1306 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1306 - 1) * q :=
  ⟨22193, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (hm : 1307 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1307 - 1) * q :=
  by omega
private theorem exists_1308 (hm : 1308 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1308 - 1) * q :=
  ⟨79757, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (hm : 1309 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1309 - 1) * q :=
  by omega
private theorem exists_1310 (hm : 1310 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1310 - 1) * q :=
  ⟨6547, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (hm : 1311 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1311 - 1) * q :=
  by omega
private theorem exists_1312 (hm : 1312 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1312 - 1) * q :=
  ⟨148199, 113, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (hm : 1313 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1313 - 1) * q :=
  by omega
private theorem exists_1314 (hm : 1314 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1314 - 1) * q :=
  ⟨537221, 409, (lucas_prime 537221 2 [2, 2, 5, 26861] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (hm : 1315 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1315 - 1) * q :=
  by omega
private theorem exists_1316 (hm : 1316 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1316 - 1) * q :=
  ⟨6577, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (hm : 1317 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1317 - 1) * q :=
  by omega
private theorem exists_1318 (hm : 1318 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1318 - 1) * q :=
  ⟨22397, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (hm : 1319 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1319 - 1) * q :=
  by omega
private theorem exists_1320 (hm : 1320 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1320 - 1) * q :=
  ⟨48821, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (hm : 1321 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1321 - 1) * q :=
  by omega
private theorem exists_1322 (hm : 1322 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1322 - 1) * q :=
  ⟨6607, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (hm : 1323 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1323 - 1) * q :=
  by omega
private theorem exists_1324 (hm : 1324 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1324 - 1) * q :=
  ⟨133673, 101, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (hm : 1325 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1325 - 1) * q :=
  by omega
private theorem exists_1326 (hm : 1326 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1326 - 1) * q :=
  ⟨17231, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (hm : 1327 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1327 - 1) * q :=
  by omega
private theorem exists_1328 (hm : 1328 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1328 - 1) * q :=
  ⟨6637, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (hm : 1329 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1329 - 1) * q :=
  by omega
private theorem exists_1330 (hm : 1330 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1330 - 1) * q :=
  ⟨182141, 137, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (hm : 1331 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1331 - 1) * q :=
  by omega
private theorem exists_1332 (hm : 1332 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1332 - 1) * q :=
  ⟨145133, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (hm : 1333 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1333 - 1) * q :=
  by omega
private theorem exists_1334 (hm : 1334 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1334 - 1) * q :=
  ⟨22669, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (hm : 1335 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1335 - 1) * q :=
  by omega
private theorem exists_1336 (hm : 1336 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1336 - 1) * q :=
  ⟨38729, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (hm : 1337 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1337 - 1) * q :=
  by omega
private theorem exists_1338 (hm : 1338 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1338 - 1) * q :=
  ⟨17387, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (hm : 1339 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1339 - 1) * q :=
  by omega
private theorem exists_1340 (hm : 1340 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1340 - 1) * q :=
  ⟨54919, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (hm : 1341 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1341 - 1) * q :=
  by omega
private theorem exists_1342 (hm : 1342 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1342 - 1) * q :=
  ⟨38903, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (hm : 1343 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1343 - 1) * q :=
  by omega
private theorem exists_1344 (hm : 1344 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1344 - 1) * q :=
  ⟨81953, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (hm : 1345 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1345 - 1) * q :=
  by omega
private theorem exists_1346 (hm : 1346 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1346 - 1) * q :=
  ⟨17491, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (hm : 1347 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1347 - 1) * q :=
  by omega
private theorem exists_1348 (hm : 1348 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1348 - 1) * q :=
  ⟨6737, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (hm : 1349 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1349 - 1) * q :=
  by omega
private theorem exists_1350 (hm : 1350 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1350 - 1) * q :=
  ⟨260453, 193, (lucas_prime 260453 2 [2, 2, 19, 23, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n hlo (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0
  exact block_1326_1350 n h1326 hN h0

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 1350 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
