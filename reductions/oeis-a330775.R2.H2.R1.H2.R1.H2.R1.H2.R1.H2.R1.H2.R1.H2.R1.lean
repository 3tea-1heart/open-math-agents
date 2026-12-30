import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a330775.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 6200 (cases in [6051, 6200]). -/

namespace OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_6051 (hp : Nat.Prime 6051) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6051 ∧ Nat.Prime (m * 6051 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6052 (hp : Nat.Prime 6052) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6052 ∧ Nat.Prime (m * 6052 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6053 (hp : Nat.Prime 6053) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6053 ∧ Nat.Prime (m * 6053 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6054 (hp : Nat.Prime 6054) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6054 ∧ Nat.Prime (m * 6054 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6055 (hp : Nat.Prime 6055) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6055 ∧ Nat.Prime (m * 6055 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6056 (hp : Nat.Prime 6056) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6056 ∧ Nat.Prime (m * 6056 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6057 (hp : Nat.Prime 6057) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6057 ∧ Nat.Prime (m * 6057 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6058 (hp : Nat.Prime 6058) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6058 ∧ Nat.Prime (m * 6058 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6059 (hp : Nat.Prime 6059) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6059 ∧ Nat.Prime (m * 6059 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6060 (hp : Nat.Prime 6060) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6060 ∧ Nat.Prime (m * 6060 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6061 (hp : Nat.Prime 6061) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6061 ∧ Nat.Prime (m * 6061 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6062 (hp : Nat.Prime 6062) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6062 ∧ Nat.Prime (m * 6062 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6063 (hp : Nat.Prime 6063) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6063 ∧ Nat.Prime (m * 6063 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6064 (hp : Nat.Prime 6064) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6064 ∧ Nat.Prime (m * 6064 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6065 (hp : Nat.Prime 6065) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6065 ∧ Nat.Prime (m * 6065 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6066 (hp : Nat.Prime 6066) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6066 ∧ Nat.Prime (m * 6066 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6067 (hp : Nat.Prime 6067) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6067 ∧ Nat.Prime (m * 6067 + 1) :=
  ⟨16, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6068 (hp : Nat.Prime 6068) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6068 ∧ Nat.Prime (m * 6068 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6069 (hp : Nat.Prime 6069) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6069 ∧ Nat.Prime (m * 6069 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6070 (hp : Nat.Prime 6070) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6070 ∧ Nat.Prime (m * 6070 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6071 (hp : Nat.Prime 6071) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6071 ∧ Nat.Prime (m * 6071 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6072 (hp : Nat.Prime 6072) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6072 ∧ Nat.Prime (m * 6072 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6073 (hp : Nat.Prime 6073) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6073 ∧ Nat.Prime (m * 6073 + 1) :=
  ⟨16, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6074 (hp : Nat.Prime 6074) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6074 ∧ Nat.Prime (m * 6074 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6075 (hp : Nat.Prime 6075) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6075 ∧ Nat.Prime (m * 6075 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6076 (hp : Nat.Prime 6076) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6076 ∧ Nat.Prime (m * 6076 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6077 (hp : Nat.Prime 6077) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6077 ∧ Nat.Prime (m * 6077 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6078 (hp : Nat.Prime 6078) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6078 ∧ Nat.Prime (m * 6078 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6079 (hp : Nat.Prime 6079) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6079 ∧ Nat.Prime (m * 6079 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6080 (hp : Nat.Prime 6080) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6080 ∧ Nat.Prime (m * 6080 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6081 (hp : Nat.Prime 6081) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6081 ∧ Nat.Prime (m * 6081 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6082 (hp : Nat.Prime 6082) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6082 ∧ Nat.Prime (m * 6082 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6083 (hp : Nat.Prime 6083) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6083 ∧ Nat.Prime (m * 6083 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6084 (hp : Nat.Prime 6084) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6084 ∧ Nat.Prime (m * 6084 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6085 (hp : Nat.Prime 6085) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6085 ∧ Nat.Prime (m * 6085 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6086 (hp : Nat.Prime 6086) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6086 ∧ Nat.Prime (m * 6086 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6087 (hp : Nat.Prime 6087) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6087 ∧ Nat.Prime (m * 6087 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6088 (hp : Nat.Prime 6088) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6088 ∧ Nat.Prime (m * 6088 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6089 (hp : Nat.Prime 6089) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6089 ∧ Nat.Prime (m * 6089 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6090 (hp : Nat.Prime 6090) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6090 ∧ Nat.Prime (m * 6090 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6091 (hp : Nat.Prime 6091) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6091 ∧ Nat.Prime (m * 6091 + 1) :=
  ⟨18, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6092 (hp : Nat.Prime 6092) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6092 ∧ Nat.Prime (m * 6092 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6093 (hp : Nat.Prime 6093) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6093 ∧ Nat.Prime (m * 6093 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6094 (hp : Nat.Prime 6094) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6094 ∧ Nat.Prime (m * 6094 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6095 (hp : Nat.Prime 6095) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6095 ∧ Nat.Prime (m * 6095 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6096 (hp : Nat.Prime 6096) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6096 ∧ Nat.Prime (m * 6096 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6097 (hp : Nat.Prime 6097) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6097 ∧ Nat.Prime (m * 6097 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6098 (hp : Nat.Prime 6098) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6098 ∧ Nat.Prime (m * 6098 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6099 (hp : Nat.Prime 6099) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6099 ∧ Nat.Prime (m * 6099 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6100 (hp : Nat.Prime 6100) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6100 ∧ Nat.Prime (m * 6100 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6101 (hp : Nat.Prime 6101) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6101 ∧ Nat.Prime (m * 6101 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6102 (hp : Nat.Prime 6102) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6102 ∧ Nat.Prime (m * 6102 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6103 (hp : Nat.Prime 6103) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6103 ∧ Nat.Prime (m * 6103 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6104 (hp : Nat.Prime 6104) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6104 ∧ Nat.Prime (m * 6104 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6105 (hp : Nat.Prime 6105) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6105 ∧ Nat.Prime (m * 6105 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6106 (hp : Nat.Prime 6106) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6106 ∧ Nat.Prime (m * 6106 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6107 (hp : Nat.Prime 6107) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6107 ∧ Nat.Prime (m * 6107 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6108 (hp : Nat.Prime 6108) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6108 ∧ Nat.Prime (m * 6108 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6109 (hp : Nat.Prime 6109) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6109 ∧ Nat.Prime (m * 6109 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6110 (hp : Nat.Prime 6110) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6110 ∧ Nat.Prime (m * 6110 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6111 (hp : Nat.Prime 6111) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6111 ∧ Nat.Prime (m * 6111 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6112 (hp : Nat.Prime 6112) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6112 ∧ Nat.Prime (m * 6112 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6113 (hp : Nat.Prime 6113) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6113 ∧ Nat.Prime (m * 6113 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6114 (hp : Nat.Prime 6114) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6114 ∧ Nat.Prime (m * 6114 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6115 (hp : Nat.Prime 6115) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6115 ∧ Nat.Prime (m * 6115 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6116 (hp : Nat.Prime 6116) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6116 ∧ Nat.Prime (m * 6116 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6117 (hp : Nat.Prime 6117) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6117 ∧ Nat.Prime (m * 6117 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6118 (hp : Nat.Prime 6118) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6118 ∧ Nat.Prime (m * 6118 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6119 (hp : Nat.Prime 6119) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6119 ∧ Nat.Prime (m * 6119 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6120 (hp : Nat.Prime 6120) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6120 ∧ Nat.Prime (m * 6120 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6121 (hp : Nat.Prime 6121) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6121 ∧ Nat.Prime (m * 6121 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6122 (hp : Nat.Prime 6122) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6122 ∧ Nat.Prime (m * 6122 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6123 (hp : Nat.Prime 6123) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6123 ∧ Nat.Prime (m * 6123 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6124 (hp : Nat.Prime 6124) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6124 ∧ Nat.Prime (m * 6124 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6125 (hp : Nat.Prime 6125) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6125 ∧ Nat.Prime (m * 6125 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6126 (hp : Nat.Prime 6126) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6126 ∧ Nat.Prime (m * 6126 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6127 (hp : Nat.Prime 6127) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6127 ∧ Nat.Prime (m * 6127 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6128 (hp : Nat.Prime 6128) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6128 ∧ Nat.Prime (m * 6128 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6129 (hp : Nat.Prime 6129) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6129 ∧ Nat.Prime (m * 6129 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6130 (hp : Nat.Prime 6130) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6130 ∧ Nat.Prime (m * 6130 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6131 (hp : Nat.Prime 6131) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6131 ∧ Nat.Prime (m * 6131 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6132 (hp : Nat.Prime 6132) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6132 ∧ Nat.Prime (m * 6132 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6133 (hp : Nat.Prime 6133) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6133 ∧ Nat.Prime (m * 6133 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6134 (hp : Nat.Prime 6134) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6134 ∧ Nat.Prime (m * 6134 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6135 (hp : Nat.Prime 6135) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6135 ∧ Nat.Prime (m * 6135 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6136 (hp : Nat.Prime 6136) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6136 ∧ Nat.Prime (m * 6136 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6137 (hp : Nat.Prime 6137) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6137 ∧ Nat.Prime (m * 6137 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6138 (hp : Nat.Prime 6138) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6138 ∧ Nat.Prime (m * 6138 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6139 (hp : Nat.Prime 6139) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6139 ∧ Nat.Prime (m * 6139 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6140 (hp : Nat.Prime 6140) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6140 ∧ Nat.Prime (m * 6140 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6141 (hp : Nat.Prime 6141) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6141 ∧ Nat.Prime (m * 6141 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6142 (hp : Nat.Prime 6142) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6142 ∧ Nat.Prime (m * 6142 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6143 (hp : Nat.Prime 6143) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6143 ∧ Nat.Prime (m * 6143 + 1) :=
  ⟨20, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6144 (hp : Nat.Prime 6144) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6144 ∧ Nat.Prime (m * 6144 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6145 (hp : Nat.Prime 6145) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6145 ∧ Nat.Prime (m * 6145 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6146 (hp : Nat.Prime 6146) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6146 ∧ Nat.Prime (m * 6146 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6147 (hp : Nat.Prime 6147) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6147 ∧ Nat.Prime (m * 6147 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6148 (hp : Nat.Prime 6148) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6148 ∧ Nat.Prime (m * 6148 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6149 (hp : Nat.Prime 6149) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6149 ∧ Nat.Prime (m * 6149 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6150 (hp : Nat.Prime 6150) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6150 ∧ Nat.Prime (m * 6150 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6151 (hp : Nat.Prime 6151) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6151 ∧ Nat.Prime (m * 6151 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6152 (hp : Nat.Prime 6152) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6152 ∧ Nat.Prime (m * 6152 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6153 (hp : Nat.Prime 6153) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6153 ∧ Nat.Prime (m * 6153 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6154 (hp : Nat.Prime 6154) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6154 ∧ Nat.Prime (m * 6154 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6155 (hp : Nat.Prime 6155) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6155 ∧ Nat.Prime (m * 6155 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6156 (hp : Nat.Prime 6156) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6156 ∧ Nat.Prime (m * 6156 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6157 (hp : Nat.Prime 6157) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6157 ∧ Nat.Prime (m * 6157 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6158 (hp : Nat.Prime 6158) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6158 ∧ Nat.Prime (m * 6158 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6159 (hp : Nat.Prime 6159) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6159 ∧ Nat.Prime (m * 6159 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6160 (hp : Nat.Prime 6160) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6160 ∧ Nat.Prime (m * 6160 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6161 (hp : Nat.Prime 6161) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6161 ∧ Nat.Prime (m * 6161 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6162 (hp : Nat.Prime 6162) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6162 ∧ Nat.Prime (m * 6162 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6163 (hp : Nat.Prime 6163) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6163 ∧ Nat.Prime (m * 6163 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6164 (hp : Nat.Prime 6164) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6164 ∧ Nat.Prime (m * 6164 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6165 (hp : Nat.Prime 6165) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6165 ∧ Nat.Prime (m * 6165 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6166 (hp : Nat.Prime 6166) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6166 ∧ Nat.Prime (m * 6166 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6167 (hp : Nat.Prime 6167) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6167 ∧ Nat.Prime (m * 6167 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6168 (hp : Nat.Prime 6168) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6168 ∧ Nat.Prime (m * 6168 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6169 (hp : Nat.Prime 6169) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6169 ∧ Nat.Prime (m * 6169 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6170 (hp : Nat.Prime 6170) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6170 ∧ Nat.Prime (m * 6170 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6171 (hp : Nat.Prime 6171) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6171 ∧ Nat.Prime (m * 6171 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6172 (hp : Nat.Prime 6172) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6172 ∧ Nat.Prime (m * 6172 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6173 (hp : Nat.Prime 6173) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6173 ∧ Nat.Prime (m * 6173 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6174 (hp : Nat.Prime 6174) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6174 ∧ Nat.Prime (m * 6174 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6175 (hp : Nat.Prime 6175) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6175 ∧ Nat.Prime (m * 6175 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6176 (hp : Nat.Prime 6176) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6176 ∧ Nat.Prime (m * 6176 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6177 (hp : Nat.Prime 6177) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6177 ∧ Nat.Prime (m * 6177 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6178 (hp : Nat.Prime 6178) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6178 ∧ Nat.Prime (m * 6178 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6179 (hp : Nat.Prime 6179) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6179 ∧ Nat.Prime (m * 6179 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6180 (hp : Nat.Prime 6180) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6180 ∧ Nat.Prime (m * 6180 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6181 (hp : Nat.Prime 6181) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6181 ∧ Nat.Prime (m * 6181 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6182 (hp : Nat.Prime 6182) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6182 ∧ Nat.Prime (m * 6182 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6183 (hp : Nat.Prime 6183) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6183 ∧ Nat.Prime (m * 6183 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6184 (hp : Nat.Prime 6184) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6184 ∧ Nat.Prime (m * 6184 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6185 (hp : Nat.Prime 6185) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6185 ∧ Nat.Prime (m * 6185 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6186 (hp : Nat.Prime 6186) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6186 ∧ Nat.Prime (m * 6186 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6187 (hp : Nat.Prime 6187) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6187 ∧ Nat.Prime (m * 6187 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6188 (hp : Nat.Prime 6188) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6188 ∧ Nat.Prime (m * 6188 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6189 (hp : Nat.Prime 6189) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6189 ∧ Nat.Prime (m * 6189 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6190 (hp : Nat.Prime 6190) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6190 ∧ Nat.Prime (m * 6190 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6191 (hp : Nat.Prime 6191) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6191 ∧ Nat.Prime (m * 6191 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6192 (hp : Nat.Prime 6192) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6192 ∧ Nat.Prime (m * 6192 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6193 (hp : Nat.Prime 6193) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6193 ∧ Nat.Prime (m * 6193 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6194 (hp : Nat.Prime 6194) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6194 ∧ Nat.Prime (m * 6194 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6195 (hp : Nat.Prime 6195) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6195 ∧ Nat.Prime (m * 6195 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6196 (hp : Nat.Prime 6196) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6196 ∧ Nat.Prime (m * 6196 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6197 (hp : Nat.Prime 6197) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6197 ∧ Nat.Prime (m * 6197 + 1) :=
  ⟨20, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6198 (hp : Nat.Prime 6198) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6198 ∧ Nat.Prime (m * 6198 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6199 (hp : Nat.Prime 6199) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6199 ∧ Nat.Prime (m * 6199 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6200 (hp : Nat.Prime 6200) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6200 ∧ Nat.Prime (m * 6200 + 1) :=
  by exact absurd hp (by norm_num)

private theorem block_6051_6075 (p : ℕ) (hlo : 6051 ≤ p) (hhi : p ≤ 6075) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6051 h0
  · exact exists_6052 h0
  · exact exists_6053 h0
  · exact exists_6054 h0
  · exact exists_6055 h0
  · exact exists_6056 h0
  · exact exists_6057 h0
  · exact exists_6058 h0
  · exact exists_6059 h0
  · exact exists_6060 h0
  · exact exists_6061 h0
  · exact exists_6062 h0
  · exact exists_6063 h0
  · exact exists_6064 h0
  · exact exists_6065 h0
  · exact exists_6066 h0
  · exact exists_6067 h0
  · exact exists_6068 h0
  · exact exists_6069 h0
  · exact exists_6070 h0
  · exact exists_6071 h0
  · exact exists_6072 h0
  · exact exists_6073 h0
  · exact exists_6074 h0
  · exact exists_6075 h0
private theorem block_6076_6100 (p : ℕ) (hlo : 6076 ≤ p) (hhi : p ≤ 6100) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6076 h0
  · exact exists_6077 h0
  · exact exists_6078 h0
  · exact exists_6079 h0
  · exact exists_6080 h0
  · exact exists_6081 h0
  · exact exists_6082 h0
  · exact exists_6083 h0
  · exact exists_6084 h0
  · exact exists_6085 h0
  · exact exists_6086 h0
  · exact exists_6087 h0
  · exact exists_6088 h0
  · exact exists_6089 h0
  · exact exists_6090 h0
  · exact exists_6091 h0
  · exact exists_6092 h0
  · exact exists_6093 h0
  · exact exists_6094 h0
  · exact exists_6095 h0
  · exact exists_6096 h0
  · exact exists_6097 h0
  · exact exists_6098 h0
  · exact exists_6099 h0
  · exact exists_6100 h0
private theorem block_6101_6125 (p : ℕ) (hlo : 6101 ≤ p) (hhi : p ≤ 6125) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6101 h0
  · exact exists_6102 h0
  · exact exists_6103 h0
  · exact exists_6104 h0
  · exact exists_6105 h0
  · exact exists_6106 h0
  · exact exists_6107 h0
  · exact exists_6108 h0
  · exact exists_6109 h0
  · exact exists_6110 h0
  · exact exists_6111 h0
  · exact exists_6112 h0
  · exact exists_6113 h0
  · exact exists_6114 h0
  · exact exists_6115 h0
  · exact exists_6116 h0
  · exact exists_6117 h0
  · exact exists_6118 h0
  · exact exists_6119 h0
  · exact exists_6120 h0
  · exact exists_6121 h0
  · exact exists_6122 h0
  · exact exists_6123 h0
  · exact exists_6124 h0
  · exact exists_6125 h0
private theorem block_6126_6150 (p : ℕ) (hlo : 6126 ≤ p) (hhi : p ≤ 6150) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6126 h0
  · exact exists_6127 h0
  · exact exists_6128 h0
  · exact exists_6129 h0
  · exact exists_6130 h0
  · exact exists_6131 h0
  · exact exists_6132 h0
  · exact exists_6133 h0
  · exact exists_6134 h0
  · exact exists_6135 h0
  · exact exists_6136 h0
  · exact exists_6137 h0
  · exact exists_6138 h0
  · exact exists_6139 h0
  · exact exists_6140 h0
  · exact exists_6141 h0
  · exact exists_6142 h0
  · exact exists_6143 h0
  · exact exists_6144 h0
  · exact exists_6145 h0
  · exact exists_6146 h0
  · exact exists_6147 h0
  · exact exists_6148 h0
  · exact exists_6149 h0
  · exact exists_6150 h0
private theorem block_6151_6175 (p : ℕ) (hlo : 6151 ≤ p) (hhi : p ≤ 6175) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6151 h0
  · exact exists_6152 h0
  · exact exists_6153 h0
  · exact exists_6154 h0
  · exact exists_6155 h0
  · exact exists_6156 h0
  · exact exists_6157 h0
  · exact exists_6158 h0
  · exact exists_6159 h0
  · exact exists_6160 h0
  · exact exists_6161 h0
  · exact exists_6162 h0
  · exact exists_6163 h0
  · exact exists_6164 h0
  · exact exists_6165 h0
  · exact exists_6166 h0
  · exact exists_6167 h0
  · exact exists_6168 h0
  · exact exists_6169 h0
  · exact exists_6170 h0
  · exact exists_6171 h0
  · exact exists_6172 h0
  · exact exists_6173 h0
  · exact exists_6174 h0
  · exact exists_6175 h0
private theorem block_6176_6200 (p : ℕ) (hlo : 6176 ≤ p) (hhi : p ≤ 6200) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6176 h0
  · exact exists_6177 h0
  · exact exists_6178 h0
  · exact exists_6179 h0
  · exact exists_6180 h0
  · exact exists_6181 h0
  · exact exists_6182 h0
  · exact exists_6183 h0
  · exact exists_6184 h0
  · exact exists_6185 h0
  · exact exists_6186 h0
  · exact exists_6187 h0
  · exact exists_6188 h0
  · exact exists_6189 h0
  · exact exists_6190 h0
  · exact exists_6191 h0
  · exact exists_6192 h0
  · exact exists_6193 h0
  · exact exists_6194 h0
  · exact exists_6195 h0
  · exact exists_6196 h0
  · exact exists_6197 h0
  · exact exists_6198 h0
  · exact exists_6199 h0
  · exact exists_6200 h0

private theorem of_range (p : ℕ) (hlo : 6051 ≤ p) (hN : p ≤ 6200) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rcases Nat.lt_or_ge p 6076 with h6076 | h6076
  · exact block_6051_6075 p hlo (Nat.lt_succ_iff.mp h6076) h0
  rcases Nat.lt_or_ge p 6101 with h6101 | h6101
  · exact block_6076_6100 p h6076 (Nat.lt_succ_iff.mp h6101) h0
  rcases Nat.lt_or_ge p 6126 with h6126 | h6126
  · exact block_6101_6125 p h6101 (Nat.lt_succ_iff.mp h6126) h0
  rcases Nat.lt_or_ge p 6151 with h6151 | h6151
  · exact block_6126_6150 p h6126 (Nat.lt_succ_iff.mp h6151) h0
  rcases Nat.lt_or_ge p 6176 with h6176 | h6176
  · exact block_6151_6175 p h6151 (Nat.lt_succ_iff.mp h6176) h0
  exact block_6176_6200 p h6176 hN h0

def H1 : Prop := ∀ p : ℕ, 6050 < p → p ≤ 6200 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop := ∀ p : ℕ, 6200 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 6051 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 6200
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
