import OMAReductions.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a292084.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_1051 (hm : 1051 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1051 - 1) * q :=
  by omega
private theorem exists_1052 (hm : 1052 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1052 - 1) * q :=
  ⟨13669, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hm : 1053 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1053 - 1) * q :=
  by omega
private theorem exists_1054 (hm : 1054 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1054 - 1) * q :=
  ⟨17909, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (hm : 1055 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1055 - 1) * q :=
  by omega
private theorem exists_1056 (hm : 1056 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1056 - 1) * q :=
  ⟨13721, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (hm : 1057 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1057 - 1) * q :=
  by omega
private theorem exists_1058 (hm : 1058 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1058 - 1) * q :=
  ⟨17977, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hm : 1059 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1059 - 1) * q :=
  by omega
private theorem exists_1060 (hm : 1060 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1060 - 1) * q :=
  ⟨5297, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (hm : 1061 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1061 - 1) * q :=
  by omega
private theorem exists_1062 (hm : 1062 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1062 - 1) * q :=
  ⟨13799, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (hm : 1063 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1063 - 1) * q :=
  by omega
private theorem exists_1064 (hm : 1064 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1064 - 1) * q :=
  ⟨30841, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hm : 1065 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1065 - 1) * q :=
  by omega
private theorem exists_1066 (hm : 1066 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1066 - 1) * q :=
  ⟨120401, 113, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hm : 1067 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1067 - 1) * q :=
  by omega
private theorem exists_1068 (hm : 1068 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1068 - 1) * q :=
  ⟨13877, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hm : 1069 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1069 - 1) * q :=
  by omega
private theorem exists_1070 (hm : 1070 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1070 - 1) * q :=
  ⟨5347, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hm : 1071 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1071 - 1) * q :=
  by omega
private theorem exists_1072 (hm : 1072 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1072 - 1) * q :=
  ⟨185369, 173, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hm : 1073 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1073 - 1) * q :=
  by omega
private theorem exists_1074 (hm : 1074 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1074 - 1) * q :=
  ⟨39719, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (hm : 1075 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1075 - 1) * q :=
  by omega
private theorem exists_1076 (hm : 1076 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1076 - 1) * q :=
  ⟨31189, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hm : 1077 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1077 - 1) * q :=
  by omega
private theorem exists_1078 (hm : 1078 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1078 - 1) * q :=
  ⟨5387, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hm : 1079 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1079 - 1) * q :=
  by omega
private theorem exists_1080 (hm : 1080 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1080 - 1) * q :=
  ⟨14033, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hm : 1081 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1081 - 1) * q :=
  by omega
private theorem exists_1082 (hm : 1082 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1082 - 1) * q :=
  ⟨5407, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hm : 1083 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1083 - 1) * q :=
  by omega
private theorem exists_1084 (hm : 1084 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1084 - 1) * q :=
  ⟨5417, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (hm : 1085 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1085 - 1) * q :=
  by omega
private theorem exists_1086 (hm : 1086 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1086 - 1) * q :=
  ⟨40163, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (hm : 1087 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1087 - 1) * q :=
  by omega
private theorem exists_1088 (hm : 1088 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1088 - 1) * q :=
  ⟨5437, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (hm : 1089 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1089 - 1) * q :=
  by omega
private theorem exists_1090 (hm : 1090 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1090 - 1) * q :=
  ⟨18521, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hm : 1091 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1091 - 1) * q :=
  by omega
private theorem exists_1092 (hm : 1092 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1092 - 1) * q :=
  ⟨118973, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (hm : 1093 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1093 - 1) * q :=
  by omega
private theorem exists_1094 (hm : 1094 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1094 - 1) * q :=
  ⟨40459, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (hm : 1095 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1095 - 1) * q :=
  by omega
private theorem exists_1096 (hm : 1096 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1096 - 1) * q :=
  ⟨5477, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hm : 1097 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1097 - 1) * q :=
  by omega
private theorem exists_1098 (hm : 1098 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1098 - 1) * q :=
  ⟨66947, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hm : 1099 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1099 - 1) * q :=
  by omega
private theorem exists_1100 (hm : 1100 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1100 - 1) * q :=
  ⟨14293, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (hm : 1101 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1101 - 1) * q :=
  by omega
private theorem exists_1102 (hm : 1102 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1102 - 1) * q :=
  ⟨5507, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hm : 1103 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1103 - 1) * q :=
  by omega
private theorem exists_1104 (hm : 1104 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1104 - 1) * q :=
  ⟨40829, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (hm : 1105 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1105 - 1) * q :=
  by omega
private theorem exists_1106 (hm : 1106 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1106 - 1) * q :=
  ⟨5527, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hm : 1107 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1107 - 1) * q :=
  by omega
private theorem exists_1108 (hm : 1108 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1108 - 1) * q :=
  ⟨32117, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hm : 1109 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1109 - 1) * q :=
  by omega
private theorem exists_1110 (hm : 1110 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1110 - 1) * q :=
  ⟨14423, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (hm : 1111 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1111 - 1) * q :=
  by omega
private theorem exists_1112 (hm : 1112 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1112 - 1) * q :=
  ⟨5557, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (hm : 1113 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1113 - 1) * q :=
  by omega
private theorem exists_1114 (hm : 1114 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1114 - 1) * q :=
  ⟨433151, 389, (lucas_prime 433151 11 [2, 5, 5, 8663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (hm : 1115 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1115 - 1) * q :=
  by omega
private theorem exists_1116 (hm : 1116 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1116 - 1) * q :=
  ⟨108203, 97, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (hm : 1117 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1117 - 1) * q :=
  by omega
private theorem exists_1118 (hm : 1118 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1118 - 1) * q :=
  ⟨45817, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hm : 1119 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1119 - 1) * q :=
  by omega
private theorem exists_1120 (hm : 1120 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1120 - 1) * q :=
  ⟨19031, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (hm : 1121 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1121 - 1) * q :=
  by omega
private theorem exists_1122 (hm : 1122 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1122 - 1) * q :=
  ⟨81869, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hm : 1123 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1123 - 1) * q :=
  by omega
private theorem exists_1124 (hm : 1124 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1124 - 1) * q :=
  ⟨99991, 89, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hm : 1125 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1125 - 1) * q :=
  by omega
private theorem exists_1126 (hm : 1126 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1126 - 1) * q :=
  ⟨59651, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hm : 1127 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1127 - 1) * q :=
  by omega
private theorem exists_1128 (hm : 1128 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1128 - 1) * q :=
  ⟨14657, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (hm : 1129 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1129 - 1) * q :=
  by omega
private theorem exists_1130 (hm : 1130 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1130 - 1) * q :=
  ⟨5647, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (hm : 1131 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1131 - 1) * q :=
  by omega
private theorem exists_1132 (hm : 1132 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1132 - 1) * q :=
  ⟨5657, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hm : 1133 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1133 - 1) * q :=
  by omega
private theorem exists_1134 (hm : 1134 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1134 - 1) * q :=
  ⟨69143, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (hm : 1135 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1135 - 1) * q :=
  by omega
private theorem exists_1136 (hm : 1136 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1136 - 1) * q :=
  ⟨42013, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hm : 1137 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1137 - 1) * q :=
  by omega
private theorem exists_1138 (hm : 1138 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1138 - 1) * q :=
  ⟨32987, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hm : 1139 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1139 - 1) * q :=
  by omega
private theorem exists_1140 (hm : 1140 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1140 - 1) * q :=
  ⟨14813, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hm : 1141 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1141 - 1) * q :=
  by omega
private theorem exists_1142 (hm : 1142 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1142 - 1) * q :=
  ⟨197479, 173, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hm : 1143 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1143 - 1) * q :=
  by omega
private theorem exists_1144 (hm : 1144 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1144 - 1) * q :=
  ⟨5717, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (hm : 1145 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1145 - 1) * q :=
  by omega
private theorem exists_1146 (hm : 1146 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1146 - 1) * q :=
  ⟨14891, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (hm : 1147 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1147 - 1) * q :=
  by omega
private theorem exists_1148 (hm : 1148 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1148 - 1) * q :=
  ⟨5737, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hm : 1149 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1149 - 1) * q :=
  by omega
private theorem exists_1150 (hm : 1150 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1150 - 1) * q :=
  ⟨19541, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (hm : 1151 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1151 - 1) * q :=
  by omega
private theorem exists_1152 (hm : 1152 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1152 - 1) * q :=
  ⟨14969, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (hm : 1153 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1153 - 1) * q :=
  by omega
private theorem exists_1154 (hm : 1154 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1154 - 1) * q :=
  ⟨19609, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hm : 1155 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1155 - 1) * q :=
  by omega
private theorem exists_1156 (hm : 1156 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1156 - 1) * q :=
  ⟨158303, 137, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hm : 1157 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1157 - 1) * q :=
  by omega
private theorem exists_1158 (hm : 1158 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1158 - 1) * q :=
  ⟨70607, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (hm : 1159 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1159 - 1) * q :=
  by omega
private theorem exists_1160 (hm : 1160 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1160 - 1) * q :=
  ⟨15073, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (hm : 1161 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1161 - 1) * q :=
  by omega
private theorem exists_1162 (hm : 1162 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1162 - 1) * q :=
  ⟨5807, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hm : 1163 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1163 - 1) * q :=
  by omega
private theorem exists_1164 (hm : 1164 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1164 - 1) * q :=
  ⟨43049, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (hm : 1165 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1165 - 1) * q :=
  by omega
private theorem exists_1166 (hm : 1166 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1166 - 1) * q :=
  ⟨5827, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hm : 1167 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1167 - 1) * q :=
  by omega
private theorem exists_1168 (hm : 1168 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1168 - 1) * q :=
  ⟨33857, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hm : 1169 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1169 - 1) * q :=
  by omega
private theorem exists_1170 (hm : 1170 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1170 - 1) * q :=
  ⟨43271, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (hm : 1171 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1171 - 1) * q :=
  by omega
private theorem exists_1172 (hm : 1172 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1172 - 1) * q :=
  ⟨5857, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (hm : 1173 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1173 - 1) * q :=
  by omega
private theorem exists_1174 (hm : 1174 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1174 - 1) * q :=
  ⟨5867, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hm : 1175 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1175 - 1) * q :=
  by omega
private theorem exists_1176 (hm : 1176 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1176 - 1) * q :=
  ⟨184553, 157, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (hm : 1177 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1177 - 1) * q :=
  by omega
private theorem exists_1178 (hm : 1178 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1178 - 1) * q :=
  ⟨15307, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hm : 1179 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1179 - 1) * q :=
  by omega
private theorem exists_1180 (hm : 1180 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1180 - 1) * q :=
  ⟨5897, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (hm : 1181 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1181 - 1) * q :=
  by omega
private theorem exists_1182 (hm : 1182 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1182 - 1) * q :=
  ⟨15359, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (hm : 1183 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1183 - 1) * q :=
  by omega
private theorem exists_1184 (hm : 1184 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1184 - 1) * q :=
  ⟨43789, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (hm : 1185 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1185 - 1) * q :=
  by omega
private theorem exists_1186 (hm : 1186 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1186 - 1) * q :=
  ⟨5927, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hm : 1187 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1187 - 1) * q :=
  by omega
private theorem exists_1188 (hm : 1188 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1188 - 1) * q :=
  ⟨186437, 157, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (hm : 1189 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1189 - 1) * q :=
  by omega
private theorem exists_1190 (hm : 1190 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1190 - 1) * q :=
  ⟨72559, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hm : 1191 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1191 - 1) * q :=
  by omega
private theorem exists_1192 (hm : 1192 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1192 - 1) * q :=
  ⟨63149, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (hm : 1193 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1193 - 1) * q :=
  by omega
private theorem exists_1194 (hm : 1194 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1194 - 1) * q :=
  ⟨44159, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (hm : 1195 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1195 - 1) * q :=
  by omega
private theorem exists_1196 (hm : 1196 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1196 - 1) * q :=
  ⟨15541, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hm : 1197 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1197 - 1) * q :=
  by omega
private theorem exists_1198 (hm : 1198 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1198 - 1) * q :=
  ⟨5987, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (hm : 1199 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1199 - 1) * q :=
  by omega
private theorem exists_1200 (hm : 1200 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1200 - 1) * q :=
  ⟨44381, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  exact block_1176_1200 n h1176 hN h0

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 1200 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
