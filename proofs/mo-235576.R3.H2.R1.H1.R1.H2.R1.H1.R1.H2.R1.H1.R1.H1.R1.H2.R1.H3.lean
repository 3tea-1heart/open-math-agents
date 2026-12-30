import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Eliminating `p2 = 761` and splitting `701 ≤ p2 ≤ 757` in `p1 = 29, ω(m) = 4`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3`:
1. Completely eliminates `p2 = 761`.
2. Splits `701 ≤ p2 ≤ 757` into `H1` (`[701, 719]`), `H2` (`[727, 739]`), and `H3` (`[743, 757]`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma not_dvd_sigma_euler27 {m : ℕ} (q : ℕ) (hq : q.Prime) (_hq3 : 3 < q)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 27 * m ^ 2 = 1 + q * (26 * k) := by
    rw [hk] at heq hsig_ge
    zify [hm1, hsig_ge, h27m] at heq ⊢
    linarith only [heq]
  have hz' : 3 * (3 * (m : ZMod q)) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) h27
    push_cast at hz
    simp only [ZMod.natCast_self, zero_mul, add_zero] at hz
    linear_combination hz
  have hne : (3 * (m : ZMod q)) ≠ 0 := by
    intro h0
    rw [h0] at hz'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hz'
    exact zero_ne_one hz'
  have hflt : (3 * (m : ZMod q)) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hpow2 : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) hz'
  rw [mul_pow, ← pow_mul, hpow2, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma euler_bad_79 : (3 : ZMod 79) ^ ((79 - 1) / 2) ≠ 1 := by
  have : NeZero 79 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 79) ^ 2 = (9 : ZMod 79) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 79 = 9)
  have p_4 : (3 : ZMod 79) ^ 4 = (2 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 4 = (3 : ZMod 79) ^ 2 * (3 : ZMod 79) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 79 = 2)
  have p_8 : (3 : ZMod 79) ^ 8 = (4 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 8 = (3 : ZMod 79) ^ 4 * (3 : ZMod 79) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (2 * 2) % 79 = 4)
  have p_16 : (3 : ZMod 79) ^ 16 = (16 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 16 = (3 : ZMod 79) ^ 8 * (3 : ZMod 79) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (4 * 4) % 79 = 16)
  have p_32 : (3 : ZMod 79) ^ 32 = (19 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 32 = (3 : ZMod 79) ^ 16 * (3 : ZMod 79) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 79 = 19)
  have hval : (3 : ZMod 79) ^ ((79 - 1) / 2) = (78 : ZMod 79) := by
    have hexp : (79 - 1) / 2 = 1 + 2 + 4 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 79) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [show (3 : ZMod 79) * (9 : ZMod 79) = (27 : ZMod 79) from zmul_step (by norm_num : (3 * 9) % 79 = 27)]
    rw [show (27 : ZMod 79) * (2 : ZMod 79) = (54 : ZMod 79) from zmul_step (by norm_num : (27 * 2) % 79 = 54)]
    exact zmul_step (by norm_num : (54 * 19) % 79 = 78)
  intro h; rw [hval] at h
  change ((78 : ℕ) : ZMod 79) = ((1 : ℕ) : ZMod 79) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_101 : (3 : ZMod 101) ^ ((101 - 1) / 2) ≠ 1 := by
  have : NeZero 101 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 101) ^ 2 = (9 : ZMod 101) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 101 = 9)
  have p_4 : (3 : ZMod 101) ^ 4 = (81 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 4 = (3 : ZMod 101) ^ 2 * (3 : ZMod 101) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 101 = 81)
  have p_8 : (3 : ZMod 101) ^ 8 = (97 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 8 = (3 : ZMod 101) ^ 4 * (3 : ZMod 101) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 101 = 97)
  have p_16 : (3 : ZMod 101) ^ 16 = (16 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 16 = (3 : ZMod 101) ^ 8 * (3 : ZMod 101) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (97 * 97) % 101 = 16)
  have p_32 : (3 : ZMod 101) ^ 32 = (54 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 32 = (3 : ZMod 101) ^ 16 * (3 : ZMod 101) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 101 = 54)
  have hval : (3 : ZMod 101) ^ ((101 - 1) / 2) = (100 : ZMod 101) := by
    have hexp : (101 - 1) / 2 = 2 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 101) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [show (9 : ZMod 101) * (16 : ZMod 101) = (43 : ZMod 101) from zmul_step (by norm_num : (9 * 16) % 101 = 43)]
    exact zmul_step (by norm_num : (43 * 54) % 101 = 100)
  intro h; rw [hval] at h
  change ((100 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_103 : (3 : ZMod 103) ^ ((103 - 1) / 2) ≠ 1 := by
  have : NeZero 103 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 103) ^ 2 = (9 : ZMod 103) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 103 = 9)
  have p_4 : (3 : ZMod 103) ^ 4 = (81 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 4 = (3 : ZMod 103) ^ 2 * (3 : ZMod 103) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 103 = 81)
  have p_8 : (3 : ZMod 103) ^ 8 = (72 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 8 = (3 : ZMod 103) ^ 4 * (3 : ZMod 103) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 103 = 72)
  have p_16 : (3 : ZMod 103) ^ 16 = (34 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 16 = (3 : ZMod 103) ^ 8 * (3 : ZMod 103) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (72 * 72) % 103 = 34)
  have p_32 : (3 : ZMod 103) ^ 32 = (23 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 32 = (3 : ZMod 103) ^ 16 * (3 : ZMod 103) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (34 * 34) % 103 = 23)
  have hval : (3 : ZMod 103) ^ ((103 - 1) / 2) = (102 : ZMod 103) := by
    have hexp : (103 - 1) / 2 = 1 + 2 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 103) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 103) * (9 : ZMod 103) = (27 : ZMod 103) from zmul_step (by norm_num : (3 * 9) % 103 = 27)]
    rw [show (27 : ZMod 103) * (34 : ZMod 103) = (94 : ZMod 103) from zmul_step (by norm_num : (27 * 34) % 103 = 94)]
    exact zmul_step (by norm_num : (94 * 23) % 103 = 102)
  intro h; rw [hval] at h
  change ((102 : ℕ) : ZMod 103) = ((1 : ℕ) : ZMod 103) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_113 : (3 : ZMod 113) ^ ((113 - 1) / 2) ≠ 1 := by
  have : NeZero 113 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 113) ^ 2 = (9 : ZMod 113) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 113 = 9)
  have p_4 : (3 : ZMod 113) ^ 4 = (81 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 4 = (3 : ZMod 113) ^ 2 * (3 : ZMod 113) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 113 = 81)
  have p_8 : (3 : ZMod 113) ^ 8 = (7 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 8 = (3 : ZMod 113) ^ 4 * (3 : ZMod 113) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 113 = 7)
  have p_16 : (3 : ZMod 113) ^ 16 = (49 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 16 = (3 : ZMod 113) ^ 8 * (3 : ZMod 113) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (7 * 7) % 113 = 49)
  have p_32 : (3 : ZMod 113) ^ 32 = (28 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 32 = (3 : ZMod 113) ^ 16 * (3 : ZMod 113) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (49 * 49) % 113 = 28)
  have hval : (3 : ZMod 113) ^ ((113 - 1) / 2) = (112 : ZMod 113) := by
    have hexp : (113 - 1) / 2 = 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 113) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (7 : ZMod 113) * (49 : ZMod 113) = (4 : ZMod 113) from zmul_step (by norm_num : (7 * 49) % 113 = 4)]
    exact zmul_step (by norm_num : (4 * 28) % 113 = 112)
  intro h; rw [hval] at h
  change ((112 : ℕ) : ZMod 113) = ((1 : ℕ) : ZMod 113) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 127 = 9)
  have p_4 : (3 : ZMod 127) ^ 4 = (81 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 4 = (3 : ZMod 127) ^ 2 * (3 : ZMod 127) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 127 = 81)
  have p_8 : (3 : ZMod 127) ^ 8 = (84 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 8 = (3 : ZMod 127) ^ 4 * (3 : ZMod 127) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 127 = 84)
  have p_16 : (3 : ZMod 127) ^ 16 = (71 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 16 = (3 : ZMod 127) ^ 8 * (3 : ZMod 127) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (84 * 84) % 127 = 71)
  have p_32 : (3 : ZMod 127) ^ 32 = (88 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 32 = (3 : ZMod 127) ^ 16 * (3 : ZMod 127) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (71 * 71) % 127 = 88)
  have hval : (3 : ZMod 127) ^ ((127 - 1) / 2) = (126 : ZMod 127) := by
    have hexp : (127 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 127) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from zmul_step (by norm_num : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from zmul_step (by norm_num : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from zmul_step (by norm_num : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from zmul_step (by norm_num : (66 * 71) % 127 = 114)]
    exact zmul_step (by norm_num : (114 * 88) % 127 = 126)
  intro h; rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 151 = 9)
  have p_4 : (3 : ZMod 151) ^ 4 = (81 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 4 = (3 : ZMod 151) ^ 2 * (3 : ZMod 151) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 151 = 81)
  have p_8 : (3 : ZMod 151) ^ 8 = (68 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 8 = (3 : ZMod 151) ^ 4 * (3 : ZMod 151) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 151 = 68)
  have p_16 : (3 : ZMod 151) ^ 16 = (94 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 16 = (3 : ZMod 151) ^ 8 * (3 : ZMod 151) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (68 * 68) % 151 = 94)
  have p_32 : (3 : ZMod 151) ^ 32 = (78 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 32 = (3 : ZMod 151) ^ 16 * (3 : ZMod 151) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (94 * 94) % 151 = 78)
  have p_64 : (3 : ZMod 151) ^ 64 = (44 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 64 = (3 : ZMod 151) ^ 32 * (3 : ZMod 151) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (78 * 78) % 151 = 44)
  have hval : (3 : ZMod 151) ^ ((151 - 1) / 2) = (150 : ZMod 151) := by
    have hexp : (151 - 1) / 2 = 1 + 2 + 8 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 151) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_64]
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from zmul_step (by norm_num : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from zmul_step (by norm_num : (27 * 68) % 151 = 24)]
    exact zmul_step (by norm_num : (24 * 44) % 151 = 150)
  intro h; rw [hval] at h
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_197 : (3 : ZMod 197) ^ ((197 - 1) / 2) ≠ 1 := by
  have : NeZero 197 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 197) ^ 2 = (9 : ZMod 197) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 197 = 9)
  have p_4 : (3 : ZMod 197) ^ 4 = (81 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 4 = (3 : ZMod 197) ^ 2 * (3 : ZMod 197) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 197 = 81)
  have p_8 : (3 : ZMod 197) ^ 8 = (60 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 8 = (3 : ZMod 197) ^ 4 * (3 : ZMod 197) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 197 = 60)
  have p_16 : (3 : ZMod 197) ^ 16 = (54 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 16 = (3 : ZMod 197) ^ 8 * (3 : ZMod 197) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (60 * 60) % 197 = 54)
  have p_32 : (3 : ZMod 197) ^ 32 = (158 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 32 = (3 : ZMod 197) ^ 16 * (3 : ZMod 197) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (54 * 54) % 197 = 158)
  have p_64 : (3 : ZMod 197) ^ 64 = (142 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 64 = (3 : ZMod 197) ^ 32 * (3 : ZMod 197) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (158 * 158) % 197 = 142)
  have hval : (3 : ZMod 197) ^ ((197 - 1) / 2) = (196 : ZMod 197) := by
    have hexp : (197 - 1) / 2 = 2 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 197) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_32]
    rw [p_64]
    rw [show (9 : ZMod 197) * (158 : ZMod 197) = (43 : ZMod 197) from zmul_step (by norm_num : (9 * 158) % 197 = 43)]
    exact zmul_step (by norm_num : (43 * 142) % 197 = 196)
  intro h; rw [hval] at h
  change ((196 : ℕ) : ZMod 197) = ((1 : ℕ) : ZMod 197) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_271 : (3 : ZMod 271) ^ ((271 - 1) / 2) ≠ 1 := by
  have : NeZero 271 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 271) ^ 2 = (9 : ZMod 271) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 271 = 9)
  have p_4 : (3 : ZMod 271) ^ 4 = (81 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 4 = (3 : ZMod 271) ^ 2 * (3 : ZMod 271) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 271 = 81)
  have p_8 : (3 : ZMod 271) ^ 8 = (57 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 8 = (3 : ZMod 271) ^ 4 * (3 : ZMod 271) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 271 = 57)
  have p_16 : (3 : ZMod 271) ^ 16 = (268 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 16 = (3 : ZMod 271) ^ 8 * (3 : ZMod 271) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (57 * 57) % 271 = 268)
  have p_32 : (3 : ZMod 271) ^ 32 = (9 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 32 = (3 : ZMod 271) ^ 16 * (3 : ZMod 271) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (268 * 268) % 271 = 9)
  have p_64 : (3 : ZMod 271) ^ 64 = (81 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 64 = (3 : ZMod 271) ^ 32 * (3 : ZMod 271) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (9 * 9) % 271 = 81)
  have p_128 : (3 : ZMod 271) ^ 128 = (57 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 128 = (3 : ZMod 271) ^ 64 * (3 : ZMod 271) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (81 * 81) % 271 = 57)
  have hval : (3 : ZMod 271) ^ ((271 - 1) / 2) = (270 : ZMod 271) := by
    have hexp : (271 - 1) / 2 = 1 + 2 + 4 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 271) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_128]
    rw [show (3 : ZMod 271) * (9 : ZMod 271) = (27 : ZMod 271) from zmul_step (by norm_num : (3 * 9) % 271 = 27)]
    rw [show (27 : ZMod 271) * (81 : ZMod 271) = (19 : ZMod 271) from zmul_step (by norm_num : (27 * 81) % 271 = 19)]
    exact zmul_step (by norm_num : (19 * 57) % 271 = 270)
  intro h; rw [hval] at h
  change ((270 : ℕ) : ZMod 271) = ((1 : ℕ) : ZMod 271) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_281 : (3 : ZMod 281) ^ ((281 - 1) / 2) ≠ 1 := by
  have : NeZero 281 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 281) ^ 2 = (9 : ZMod 281) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 281 = 9)
  have p_4 : (3 : ZMod 281) ^ 4 = (81 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 4 = (3 : ZMod 281) ^ 2 * (3 : ZMod 281) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 281 = 81)
  have p_8 : (3 : ZMod 281) ^ 8 = (98 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 8 = (3 : ZMod 281) ^ 4 * (3 : ZMod 281) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 281 = 98)
  have p_16 : (3 : ZMod 281) ^ 16 = (50 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 16 = (3 : ZMod 281) ^ 8 * (3 : ZMod 281) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (98 * 98) % 281 = 50)
  have p_32 : (3 : ZMod 281) ^ 32 = (252 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 32 = (3 : ZMod 281) ^ 16 * (3 : ZMod 281) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (50 * 50) % 281 = 252)
  have p_64 : (3 : ZMod 281) ^ 64 = (279 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 64 = (3 : ZMod 281) ^ 32 * (3 : ZMod 281) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (252 * 252) % 281 = 279)
  have p_128 : (3 : ZMod 281) ^ 128 = (4 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 128 = (3 : ZMod 281) ^ 64 * (3 : ZMod 281) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (279 * 279) % 281 = 4)
  have hval : (3 : ZMod 281) ^ ((281 - 1) / 2) = (280 : ZMod 281) := by
    have hexp : (281 - 1) / 2 = 4 + 8 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 281) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_4]
    rw [p_8]
    rw [p_128]
    rw [show (81 : ZMod 281) * (98 : ZMod 281) = (70 : ZMod 281) from zmul_step (by norm_num : (81 * 98) % 281 = 70)]
    exact zmul_step (by norm_num : (70 * 4) % 281 = 280)
  intro h; rw [hval] at h
  change ((280 : ℕ) : ZMod 281) = ((1 : ℕ) : ZMod 281) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_379 : (3 : ZMod 379) ^ ((379 - 1) / 2) ≠ 1 := by
  have : NeZero 379 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 379) ^ 2 = (9 : ZMod 379) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 379 = 9)
  have p_4 : (3 : ZMod 379) ^ 4 = (81 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 4 = (3 : ZMod 379) ^ 2 * (3 : ZMod 379) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 379 = 81)
  have p_8 : (3 : ZMod 379) ^ 8 = (118 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 8 = (3 : ZMod 379) ^ 4 * (3 : ZMod 379) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 379 = 118)
  have p_16 : (3 : ZMod 379) ^ 16 = (280 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 16 = (3 : ZMod 379) ^ 8 * (3 : ZMod 379) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (118 * 118) % 379 = 280)
  have p_32 : (3 : ZMod 379) ^ 32 = (326 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 32 = (3 : ZMod 379) ^ 16 * (3 : ZMod 379) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (280 * 280) % 379 = 326)
  have p_64 : (3 : ZMod 379) ^ 64 = (156 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 64 = (3 : ZMod 379) ^ 32 * (3 : ZMod 379) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (326 * 326) % 379 = 156)
  have p_128 : (3 : ZMod 379) ^ 128 = (80 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 128 = (3 : ZMod 379) ^ 64 * (3 : ZMod 379) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (156 * 156) % 379 = 80)
  have hval : (3 : ZMod 379) ^ ((379 - 1) / 2) = (378 : ZMod 379) := by
    have hexp : (379 - 1) / 2 = 1 + 4 + 8 + 16 + 32 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 379) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [p_128]
    rw [show (3 : ZMod 379) * (81 : ZMod 379) = (243 : ZMod 379) from zmul_step (by norm_num : (3 * 81) % 379 = 243)]
    rw [show (243 : ZMod 379) * (118 : ZMod 379) = (249 : ZMod 379) from zmul_step (by norm_num : (243 * 118) % 379 = 249)]
    rw [show (249 : ZMod 379) * (280 : ZMod 379) = (363 : ZMod 379) from zmul_step (by norm_num : (249 * 280) % 379 = 363)]
    rw [show (363 : ZMod 379) * (326 : ZMod 379) = (90 : ZMod 379) from zmul_step (by norm_num : (363 * 326) % 379 = 90)]
    exact zmul_step (by norm_num : (90 * 80) % 379 = 378)
  intro h; rw [hval] at h
  change ((378 : ℕ) : ZMod 379) = ((1 : ℕ) : ZMod 379) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_439 : (3 : ZMod 439) ^ ((439 - 1) / 2) ≠ 1 := by
  have : NeZero 439 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 439) ^ 2 = (9 : ZMod 439) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 439 = 9)
  have p_4 : (3 : ZMod 439) ^ 4 = (81 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 4 = (3 : ZMod 439) ^ 2 * (3 : ZMod 439) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 439 = 81)
  have p_8 : (3 : ZMod 439) ^ 8 = (415 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 8 = (3 : ZMod 439) ^ 4 * (3 : ZMod 439) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 439 = 415)
  have p_16 : (3 : ZMod 439) ^ 16 = (137 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 16 = (3 : ZMod 439) ^ 8 * (3 : ZMod 439) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (415 * 415) % 439 = 137)
  have p_32 : (3 : ZMod 439) ^ 32 = (331 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 32 = (3 : ZMod 439) ^ 16 * (3 : ZMod 439) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (137 * 137) % 439 = 331)
  have p_64 : (3 : ZMod 439) ^ 64 = (250 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 64 = (3 : ZMod 439) ^ 32 * (3 : ZMod 439) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (331 * 331) % 439 = 250)
  have p_128 : (3 : ZMod 439) ^ 128 = (162 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 128 = (3 : ZMod 439) ^ 64 * (3 : ZMod 439) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (250 * 250) % 439 = 162)
  have hval : (3 : ZMod 439) ^ ((439 - 1) / 2) = (438 : ZMod 439) := by
    have hexp : (439 - 1) / 2 = 1 + 2 + 8 + 16 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 439) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_16]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 439) * (9 : ZMod 439) = (27 : ZMod 439) from zmul_step (by norm_num : (3 * 9) % 439 = 27)]
    rw [show (27 : ZMod 439) * (415 : ZMod 439) = (230 : ZMod 439) from zmul_step (by norm_num : (27 * 415) % 439 = 230)]
    rw [show (230 : ZMod 439) * (137 : ZMod 439) = (341 : ZMod 439) from zmul_step (by norm_num : (230 * 137) % 439 = 341)]
    rw [show (341 : ZMod 439) * (250 : ZMod 439) = (84 : ZMod 439) from zmul_step (by norm_num : (341 * 250) % 439 = 84)]
    exact zmul_step (by norm_num : (84 * 162) % 439 = 438)
  intro h; rw [hval] at h
  change ((438 : ℕ) : ZMod 439) = ((1 : ℕ) : ZMod 439) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_461 : (3 : ZMod 461) ^ ((461 - 1) / 2) ≠ 1 := by
  have : NeZero 461 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 461) ^ 2 = (9 : ZMod 461) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 461 = 9)
  have p_4 : (3 : ZMod 461) ^ 4 = (81 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 4 = (3 : ZMod 461) ^ 2 * (3 : ZMod 461) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 461 = 81)
  have p_8 : (3 : ZMod 461) ^ 8 = (107 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 8 = (3 : ZMod 461) ^ 4 * (3 : ZMod 461) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 461 = 107)
  have p_16 : (3 : ZMod 461) ^ 16 = (385 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 16 = (3 : ZMod 461) ^ 8 * (3 : ZMod 461) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (107 * 107) % 461 = 385)
  have p_32 : (3 : ZMod 461) ^ 32 = (244 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 32 = (3 : ZMod 461) ^ 16 * (3 : ZMod 461) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (385 * 385) % 461 = 244)
  have p_64 : (3 : ZMod 461) ^ 64 = (67 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 64 = (3 : ZMod 461) ^ 32 * (3 : ZMod 461) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (244 * 244) % 461 = 67)
  have p_128 : (3 : ZMod 461) ^ 128 = (340 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 128 = (3 : ZMod 461) ^ 64 * (3 : ZMod 461) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (67 * 67) % 461 = 340)
  have hval : (3 : ZMod 461) ^ ((461 - 1) / 2) = (460 : ZMod 461) := by
    have hexp : (461 - 1) / 2 = 2 + 4 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 461) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (9 : ZMod 461) * (81 : ZMod 461) = (268 : ZMod 461) from zmul_step (by norm_num : (9 * 81) % 461 = 268)]
    rw [show (268 : ZMod 461) * (244 : ZMod 461) = (391 : ZMod 461) from zmul_step (by norm_num : (268 * 244) % 461 = 391)]
    rw [show (391 : ZMod 461) * (67 : ZMod 461) = (381 : ZMod 461) from zmul_step (by norm_num : (391 * 67) % 461 = 381)]
    exact zmul_step (by norm_num : (381 * 340) % 461 = 460)
  intro h; rw [hval] at h
  change ((460 : ℕ) : ZMod 461) = ((1 : ℕ) : ZMod 461) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_463 : (3 : ZMod 463) ^ ((463 - 1) / 2) ≠ 1 := by
  have : NeZero 463 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 463) ^ 2 = (9 : ZMod 463) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 463 = 9)
  have p_4 : (3 : ZMod 463) ^ 4 = (81 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 4 = (3 : ZMod 463) ^ 2 * (3 : ZMod 463) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 463 = 81)
  have p_8 : (3 : ZMod 463) ^ 8 = (79 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 8 = (3 : ZMod 463) ^ 4 * (3 : ZMod 463) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 463 = 79)
  have p_16 : (3 : ZMod 463) ^ 16 = (222 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 16 = (3 : ZMod 463) ^ 8 * (3 : ZMod 463) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (79 * 79) % 463 = 222)
  have p_32 : (3 : ZMod 463) ^ 32 = (206 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 32 = (3 : ZMod 463) ^ 16 * (3 : ZMod 463) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (222 * 222) % 463 = 206)
  have p_64 : (3 : ZMod 463) ^ 64 = (303 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 64 = (3 : ZMod 463) ^ 32 * (3 : ZMod 463) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (206 * 206) % 463 = 303)
  have p_128 : (3 : ZMod 463) ^ 128 = (135 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 128 = (3 : ZMod 463) ^ 64 * (3 : ZMod 463) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (303 * 303) % 463 = 135)
  have hval : (3 : ZMod 463) ^ ((463 - 1) / 2) = (462 : ZMod 463) := by
    have hexp : (463 - 1) / 2 = 1 + 2 + 4 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 463) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 463) * (9 : ZMod 463) = (27 : ZMod 463) from zmul_step (by norm_num : (3 * 9) % 463 = 27)]
    rw [show (27 : ZMod 463) * (81 : ZMod 463) = (335 : ZMod 463) from zmul_step (by norm_num : (27 * 81) % 463 = 335)]
    rw [show (335 : ZMod 463) * (206 : ZMod 463) = (23 : ZMod 463) from zmul_step (by norm_num : (335 * 206) % 463 = 23)]
    rw [show (23 : ZMod 463) * (303 : ZMod 463) = (24 : ZMod 463) from zmul_step (by norm_num : (23 * 303) % 463 = 24)]
    exact zmul_step (by norm_num : (24 * 135) % 463 = 462)
  intro h; rw [hval] at h
  change ((462 : ℕ) : ZMod 463) = ((1 : ℕ) : ZMod 463) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m4 {m p1 p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 : p1 < p3 := h12.trans h23
  have h14 : p1 < p4 := h13.trans h34
  have h24 : p2 < p4 := h23.trans h34
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
    hcop hp3 hp4 h34 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, ih hnd.2, List.map_cons, List.prod_cons]

private lemma omega4_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 4) :
    ∃ p1 p2 p3 p4 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) ∧
      (∏ p ∈ m.primeFactors, p) = p1 * p2 * p3 * p4 ∧
      (∏ p ∈ m.primeFactors, (p - 1)) = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp)
    have hto : ([p1, p2, p3, p4] : List ℕ).toFinset = m.primeFactors := by
      rw [← hL]; exact m.primeFactors.sort_toFinset (· ≤ ·)
    have hP := prod_toFinset_of_nodup hnd0 id; rw [hto] at hP
    have hQ := prod_toFinset_of_nodup hnd0 (fun q => q - 1); rw [hto] at hQ
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, id_eq] at hP hQ
    refine ⟨p1, p2, p3, p4, h12, h23, h34,
      h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, hpf_eq, ?_, ?_⟩
    · rw [hP]; ring
    · rw [hQ]; ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m4 {m p1 p2 p3 p4 q1 q2 q3 q4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4)
    (hrat : 26 * (q1 * q2 * q3 * q4) < 27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 : 1 ≤ m.factorization p1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 : 1 ≤ m.factorization p2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 : 1 ≤ m.factorization p3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hU := up_step (up_step (up_step hu1 hu2) hu3) hu4
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _))
      h4p (pow_pos hp4.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_lo3 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hr_lo : 27 * (d1 * d2 * d3 * 1) ≤ 26 * (n1 * n2 * n3 * 1)) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma close_mono4 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hp1_1 : 1 < p1) (hp2_1 : 1 < p2) (hp3_1 : 1 < p3) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hr_lo : 27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl4 := lo_mono hp4 he4 hlo
    have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp4.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · exact elim_upper_m4 hm0 heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hp1_1 hp2_1 hp3_1 hM1
      le_rfl le_rfl le_rfl hup hr_up

private lemma odd_ge_of_gt {a b : ℕ} (h : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) : a + 2 ≤ b := by
  omega

private lemma odd_step {p q : ℕ} (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hlt : p < q) :
    p + 2 ≤ q := by omega

private lemma exact2_lo_up29 {m : ℕ} (he2 : m.factorization 29 = 2) :
    732541 * 29 ^ (2 * m.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * m.factorization 29)) ∧
    707281 * sigma 1 (29 ^ (2 * m.factorization 29)) ≤ 732541 * 29 ^ (2 * m.factorization 29) ∧
    707281 ≤ 29 ^ (2 * m.factorization 29) := by
  rw [he2, show 2 * 2 = 4 by rfl, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma lo_29_e2 {m : ℕ} (hm0 : m ≠ 0) (h841 : 841 ∣ m) :
    732541 * 29 ^ (2 * m.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
  have he2 : 2 ≤ m.factorization 29 := by
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at h841
    exact ((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hm0).mp h841
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 29) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_29_min3_5 {m : ℕ} (hm0 : m ≠ 0) (h841 : 841 ∣ m) (hne2 : m.factorization 29 ≠ 2)
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2)) :
    435732491632351 * 29 ^ (2 * m.factorization 29) ≤
      420707233300201 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
  have he2 : 2 ≤ m.factorization 29 := by
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at h841
    exact ((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hm0).mp h841
  have he3 : 3 ≤ m.factorization 29 := by omega
  have he4 : 4 ≤ m.factorization 29 := by
    by_contra hlt
    have heqk : m.factorization 29 = 3 := by omega
    have hdiv : 7 ∣ sigma 1 (29 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs7 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 29 := by
    by_contra hlt
    have heqk : m.factorization 29 = 4 := by omega
    have hdiv : 67 ∣ sigma 1 (29 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs67 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 29) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma up_std {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p - 1) * sigma 1 (p ^ (2 * m.factorization p)) ≤ p * p ^ (2 * m.factorization p) ∧
    p - 1 ≤ p ^ (2 * m.factorization p) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  exact ⟨up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by linarith only [he1]) p)⟩

private lemma close_mono4_u {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 un1 ud1 un2 ud2 un3 ud3 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3))
    (hd1_le : ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hd2_le : ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hd3_le : ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hr_lo : 27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl4 := lo_mono hp4 he4 hlo
    have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp4.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · have hu4 := up_mono (e := m.factorization p4) hp4 hM1 hup
    have hU := up_step (up_step (up_step hu1 hu2) hu3) hu4
    rw [← hmsq, ← hs0] at hU
    have h4p : Mup - 1 < p4 ^ (2 * m.factorization p4) :=
      lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
        (le_trans hup (Nat.le_self_pow (by linarith only [he4]) p4))
    have h123 : ud1 * ud2 * ud3 ≤
        p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) :=
      Nat.mul_le_mul (Nat.mul_le_mul hd1_le hd2_le) hd3_le
    have hDm : ud1 * ud2 * ud3 * (Mup - 1) < m ^ 2 := by
      rw [hmsq]
      calc ud1 * ud2 * ud3 * (Mup - 1)
          ≤ p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * (Mup - 1) :=
            Nat.mul_le_mul_right (Mup - 1) h123
        _ < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) :=
            Nat.mul_lt_mul_of_pos_left h4p
              (mul_pos (mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)) (pow_pos hp3.pos _))
    exact elim_upper27 heq hm0 hDm hU hr_up

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private structure Ctx (m : ℕ) : Prop where
  hm0 : m ≠ 0
  hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m
  hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m
  heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1
  hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)
  hb : HBads m
  h841 : 841 ∣ m

private lemma lb1 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hx.hm0).mp hd
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lm3 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) (hp3 : p % 3 = 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm3 p hp hd hp3)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lm7 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) (hp7 : p % 7 = 2 ∨ p % 7 = 4) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm7 p hp hd hp7)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma c3 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (hx : Ctx m) (hp4 : p4.Prime) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧
      27 * (d1 * d2 * d3 * 1) ≤ 26 * (n1 * n2 * n3 * 1)) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, hr⟩
  exact close_lo3 hx.hm0 hx.heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hd1 hd2 hd3 hl1 hl2 hl3 hr

private lemma cm4 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (Nlo Mup : ℕ) (hx : Ctx m) (hp4 : p4.Prime) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 1 < p1 ∧ 1 < p2 ∧ 1 < p3 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, h11, h21, h31, hM1, hr_lo, hr_up⟩
  exact close_mono4 Nlo Mup hx.hm0 hx.heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hd1 hd2 hd3 h11 h21 h31 hM1 hl1 hl2 hl3 hsplit hr_lo hr_up

private lemma cm4u {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 un1 ud1 un2 ud2 un3 ud3 : ℕ}
    (Nlo Mup : ℕ) (hx : Ctx m) (hp4 : p4.Prime) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, hM1, hr_lo, hr_up⟩
  exact close_mono4_u Nlo Mup hx.hm0 hx.heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hd1 hd2 hd3 hM1 hl1 hl2 hl3 hu1.1 hu2.1 hu3.1 hu1.2 hu2.2 hu3.2 hsplit hr_lo hr_up

private lemma up_29_2 {m : ℕ} (ha : m.factorization 29 = 2) :
    707281 * sigma 1 (29 ^ (2 * m.factorization 29)) ≤ 732541 * 29 ^ (2 * m.factorization 29) ∧
    707281 ≤ 29 ^ (2 * m.factorization 29) := by
  rw [ha, show 2 * 2 = 4 by rfl, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma up_eq1 {m p : ℕ} (hp : p.Prime) (ha : m.factorization p = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ≤ (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ∧
    p ^ 2 ≤ p ^ (2 * m.factorization p) := by
  rw [ha, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  constructor
  · ring_nf; exact le_rfl
  · exact le_rfl

private lemma lo_gt1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hne : m.factorization p ≠ 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤
      p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization p := by omega
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma gp_1493_1499 {q : ℕ} (hq : q.Prime) : q ≤ 1493 ∨ 1499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1499_1511 {q : ℕ} (hq : q.Prime) : q ≤ 1499 ∨ 1511 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1511_1523 {q : ℕ} (hq : q.Prime) : q ≤ 1511 ∨ 1523 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1523_1531 {q : ℕ} (hq : q.Prime) : q ≤ 1523 ∨ 1531 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1531_1543 {q : ℕ} (hq : q.Prime) : q ≤ 1531 ∨ 1543 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1549_1553 {q : ℕ} (hq : q.Prime) : q ≤ 1549 ∨ 1553 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1553_1559 {q : ℕ} (hq : q.Prime) : q ≤ 1553 ∨ 1559 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1559_1567 {q : ℕ} (hq : q.Prime) : q ≤ 1559 ∨ 1567 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1571_1579 {q : ℕ} (hq : q.Prime) : q ≤ 1571 ∨ 1579 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1579_1583 {q : ℕ} (hq : q.Prime) : q ≤ 1579 ∨ 1583 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1583_1597 {q : ℕ} (hq : q.Prime) : q ≤ 1583 ∨ 1597 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1601_1607 {q : ℕ} (hq : q.Prime) : q ≤ 1601 ∨ 1607 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1613_1619 {q : ℕ} (hq : q.Prime) : q ≤ 1613 ∨ 1619 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1637_1657 {q : ℕ} (hq : q.Prime) : q ≤ 1637 ∨ 1657 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1657_1663 {q : ℕ} (hq : q.Prime) : q ≤ 1657 ∨ 1663 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1669_1693 {q : ℕ} (hq : q.Prime) : q ≤ 1669 ∨ 1693 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1723_1733 {q : ℕ} (hq : q.Prime) : q ≤ 1723 ∨ 1733 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1733_1741 {q : ℕ} (hq : q.Prime) : q ≤ 1733 ∨ 1741 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1753_1759 {q : ℕ} (hq : q.Prime) : q ≤ 1753 ∨ 1759 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1759_1777 {q : ℕ} (hq : q.Prime) : q ≤ 1759 ∨ 1777 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1777_1783 {q : ℕ} (hq : q.Prime) : q ≤ 1777 ∨ 1783 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1787_1789 {q : ℕ} (hq : q.Prime) : q ≤ 1787 ∨ 1789 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1789_1801 {q : ℕ} (hq : q.Prime) : q ≤ 1789 ∨ 1801 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1801_1811 {q : ℕ} (hq : q.Prime) : q ≤ 1801 ∨ 1811 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1811_1823 {q : ℕ} (hq : q.Prime) : q ≤ 1811 ∨ 1823 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1847_1861 {q : ℕ} (hq : q.Prime) : q ≤ 1847 ∨ 1861 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1873_1877 {q : ℕ} (hq : q.Prime) : q ≤ 1873 ∨ 1877 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1901_1907 {q : ℕ} (hq : q.Prime) : q ≤ 1901 ∨ 1907 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1913_1931 {q : ℕ} (hq : q.Prime) : q ≤ 1913 ∨ 1931 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1933_1949 {q : ℕ} (hq : q.Prime) : q ≤ 1933 ∨ 1949 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1951_1973 {q : ℕ} (hq : q.Prime) : q ≤ 1951 ∨ 1973 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1993_1997 {q : ℕ} (hq : q.Prime) : q ≤ 1993 ∨ 1997 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2017_2027 {q : ℕ} (hq : q.Prime) : q ≤ 2017 ∨ 2027 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2029_2039 {q : ℕ} (hq : q.Prime) : q ≤ 2029 ∨ 2039 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2053_2063 {q : ℕ} (hq : q.Prime) : q ≤ 2053 ∨ 2063 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2083_2087 {q : ℕ} (hq : q.Prime) : q ≤ 2083 ∨ 2087 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2099_2111 {q : ℕ} (hq : q.Prime) : q ≤ 2099 ∨ 2111 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2143_2153 {q : ℕ} (hq : q.Prime) : q ≤ 2143 ∨ 2153 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2221_2237 {q : ℕ} (hq : q.Prime) : q ≤ 2221 ∨ 2237 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2251_2267 {q : ℕ} (hq : q.Prime) : q ≤ 2251 ∨ 2267 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2281_2287 {q : ℕ} (hq : q.Prime) : q ≤ 2281 ∨ 2287 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2311_2333 {q : ℕ} (hq : q.Prime) : q ≤ 2311 ∨ 2333 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2341_2347 {q : ℕ} (hq : q.Prime) : q ≤ 2341 ∨ 2347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2357_2371 {q : ℕ} (hq : q.Prime) : q ≤ 2357 ∨ 2371 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2383_2389 {q : ℕ} (hq : q.Prime) : q ≤ 2383 ∨ 2389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2393_2399 {q : ℕ} (hq : q.Prime) : q ≤ 2393 ∨ 2399 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2417_2423 {q : ℕ} (hq : q.Prime) : q ≤ 2417 ∨ 2423 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2503_2521 {q : ℕ} (hq : q.Prime) : q ≤ 2503 ∨ 2521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2543_2549 {q : ℕ} (hq : q.Prime) : q ≤ 2543 ∨ 2549 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2551_2557 {q : ℕ} (hq : q.Prime) : q ≤ 2551 ∨ 2557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2557_2579 {q : ℕ} (hq : q.Prime) : q ≤ 2557 ∨ 2579 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2609_2617 {q : ℕ} (hq : q.Prime) : q ≤ 2609 ∨ 2617 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2617_2621 {q : ℕ} (hq : q.Prime) : q ≤ 2617 ∨ 2621 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2621_2633 {q : ℕ} (hq : q.Prime) : q ≤ 2621 ∨ 2633 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2693_2699 {q : ℕ} (hq : q.Prime) : q ≤ 2693 ∨ 2699 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2731_2741 {q : ℕ} (hq : q.Prime) : q ≤ 2731 ∨ 2741 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2749_2753 {q : ℕ} (hq : q.Prime) : q ≤ 2749 ∨ 2753 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2819_2833 {q : ℕ} (hq : q.Prime) : q ≤ 2819 ∨ 2833 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2837_2843 {q : ℕ} (hq : q.Prime) : q ≤ 2837 ∨ 2843 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2879_2887 {q : ℕ} (hq : q.Prime) : q ≤ 2879 ∨ 2887 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2887_2897 {q : ℕ} (hq : q.Prime) : q ≤ 2887 ∨ 2897 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2917_2927 {q : ℕ} (hq : q.Prime) : q ≤ 2917 ∨ 2927 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3023_3037 {q : ℕ} (hq : q.Prime) : q ≤ 3023 ∨ 3037 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3079_3083 {q : ℕ} (hq : q.Prime) : q ≤ 3079 ∨ 3083 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3137_3163 {q : ℕ} (hq : q.Prime) : q ≤ 3137 ∨ 3163 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3221_3229 {q : ℕ} (hq : q.Prime) : q ≤ 3221 ∨ 3229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3271_3299 {q : ℕ} (hq : q.Prime) : q ≤ 3271 ∨ 3299 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3331_3343 {q : ℕ} (hq : q.Prime) : q ≤ 3331 ∨ 3343 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3517_3527 {q : ℕ} (hq : q.Prime) : q ≤ 3517 ∨ 3527 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3593_3607 {q : ℕ} (hq : q.Prime) : q ≤ 3593 ∨ 3607 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3691_3697 {q : ℕ} (hq : q.Prime) : q ≤ 3691 ∨ 3697 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3739_3761 {q : ℕ} (hq : q.Prime) : q ≤ 3739 ∨ 3761 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3889_3907 {q : ℕ} (hq : q.Prime) : q ≤ 3889 ∨ 3907 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_4073_4079 {q : ℕ} (hq : q.Prime) : q ≤ 4073 ∨ 4079 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_4231_4241 {q : ℕ} (hq : q.Prime) : q ≤ 4231 ∨ 4241 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_4241_4243 {q : ℕ} (hq : q.Prime) : q ≤ 4241 ∨ 4243 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_4327_4337 {q : ℕ} (hq : q.Prime) : q ≤ 4327 ∨ 4337 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_4831_4861 {q : ℕ} (hq : q.Prime) : q ≤ 4831 ∨ 4861 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_4973_4987 {q : ℕ} (hq : q.Prime) : q ≤ 4973 ∨ 4987 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_5039_5051 {q : ℕ} (hq : q.Prime) : q ≤ 5039 ∨ 5051 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_5171_5179 {q : ℕ} (hq : q.Prime) : q ≤ 5171 ∨ 5179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_5717_5737 {q : ℕ} (hq : q.Prime) : q ≤ 5717 ∨ 5737 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_5903_5923 {q : ℕ} (hq : q.Prime) : q ≤ 5903 ∨ 5923 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_5987_6007 {q : ℕ} (hq : q.Prime) : q ≤ 5987 ∨ 6007 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_6203_6211 {q : ℕ} (hq : q.Prime) : q ≤ 6203 ∨ 6211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_7057_7069 {q : ℕ} (hq : q.Prime) : q ≤ 7057 ∨ 7069 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_7853_7867 {q : ℕ} (hq : q.Prime) : q ≤ 7853 ∨ 7867 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_7867_7873 {q : ℕ} (hq : q.Prime) : q ≤ 7867 ∨ 7873 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_8039_8053 {q : ℕ} (hq : q.Prime) : q ≤ 8039 ∨ 8053 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_8053_8059 {q : ℕ} (hq : q.Prime) : q ≤ 8053 ∨ 8059 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_8447_8461 {q : ℕ} (hq : q.Prime) : q ≤ 8447 ∨ 8461 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_8663_8669 {q : ℕ} (hq : q.Prime) : q ≤ 8663 ∨ 8669 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_8669_8677 {q : ℕ} (hq : q.Prime) : q ≤ 8669 ∨ 8677 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_9967_9973 {q : ℕ} (hq : q.Prime) : q ≤ 9967 ∨ 9973 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_10273_10289 {q : ℕ} (hq : q.Prime) : q ≤ 10273 ∨ 10289 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_12713_12721 {q : ℕ} (hq : q.Prime) : q ≤ 12713 ∨ 12721 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_12721_12739 {q : ℕ} (hq : q.Prime) : q ≤ 12721 ∨ 12739 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_15937_15959 {q : ℕ} (hq : q.Prime) : q ≤ 15937 ∨ 15959 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_15959_15971 {q : ℕ} (hq : q.Prime) : q ≤ 15959 ∨ 15971 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_25219_25229 {q : ℕ} (hq : q.Prime) : q ≤ 25219 ∨ 25229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_25229_25237 {q : ℕ} (hq : q.Prime) : q ≤ 25229 ∨ 25237 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_25253_25261 {q : ℕ} (hq : q.Prime) : q ≤ 25253 ∨ 25261 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_25261_25301 {q : ℕ} (hq : q.Prime) : q ≤ 25261 ∨ 25301 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_30391_30403 {q : ℕ} (hq : q.Prime) : q ≤ 30391 ∨ 30403 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_30431_30449 {q : ℕ} (hq : q.Prime) : q ≤ 30431 ∨ 30449 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma psl_763_808 {q : ℕ} (h1 : 763 ≤ q) (h2 : q ≤ 808) (hq : q.Prime) :
    q ∈ ({769, 773, 787, 797} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_809_854 {q : ℕ} (h1 : 809 ≤ q) (h2 : q ≤ 854) (hq : q.Prime) :
    q ∈ ({809, 811, 821, 823, 827, 829, 839, 853} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_763_854 {q : ℕ} (h1 : 763 ≤ q) (h2 : q ≤ 854) (hq : q.Prime) :
    q ∈ ({769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853} : Finset ℕ) := by
  by_cases hm : q ≤ 808
  · have h := psl_763_808 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_809_854 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_855_900 {q : ℕ} (h1 : 855 ≤ q) (h2 : q ≤ 900) (hq : q.Prime) :
    q ∈ ({857, 859, 863, 877, 881, 883, 887} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_901_945 {q : ℕ} (h1 : 901 ≤ q) (h2 : q ≤ 945) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_855_945 {q : ℕ} (h1 : 855 ≤ q) (h2 : q ≤ 945) (hq : q.Prime) :
    q ∈ ({857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941} : Finset ℕ) := by
  by_cases hm : q ≤ 900
  · have h := psl_855_900 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_901_945 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_763_945 {q : ℕ} (h1 : 763 ≤ q) (h2 : q ≤ 945) (hq : q.Prime) :
    q ∈ ({769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941} : Finset ℕ) := by
  by_cases hm : q ≤ 854
  · have h := psl_763_854 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_855_945 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_946_991 {q : ℕ} (h1 : 946 ≤ q) (h2 : q ≤ 991) (hq : q.Prime) :
    q ∈ ({947, 953, 967, 971, 977, 983, 991} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_992_1037 {q : ℕ} (h1 : 992 ≤ q) (h2 : q ≤ 1037) (hq : q.Prime) :
    q ∈ ({997, 1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_946_1037 {q : ℕ} (h1 : 946 ≤ q) (h2 : q ≤ 1037) (hq : q.Prime) :
    q ∈ ({947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  by_cases hm : q ≤ 991
  · have h := psl_946_991 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_992_1037 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1038_1083 {q : ℕ} (h1 : 1038 ≤ q) (h2 : q ≤ 1083) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1084_1128 {q : ℕ} (h1 : 1084 ≤ q) (h2 : q ≤ 1128) (hq : q.Prime) :
    q ∈ ({1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1038_1128 {q : ℕ} (h1 : 1038 ≤ q) (h2 : q ≤ 1128) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123} : Finset ℕ) := by
  by_cases hm : q ≤ 1083
  · have h := psl_1038_1083 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1084_1128 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_946_1128 {q : ℕ} (h1 : 946 ≤ q) (h2 : q ≤ 1128) (hq : q.Prime) :
    q ∈ ({947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123} : Finset ℕ) := by
  by_cases hm : q ≤ 1037
  · have h := psl_946_1037 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1038_1128 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_763_1128 {q : ℕ} (h1 : 763 ≤ q) (h2 : q ≤ 1128) (hq : q.Prime) :
    q ∈ ({769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123} : Finset ℕ) := by
  by_cases hm : q ≤ 945
  · have h := psl_763_945 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_946_1128 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1129_1174 {q : ℕ} (h1 : 1129 ≤ q) (h2 : q ≤ 1174) (hq : q.Prime) :
    q ∈ ({1129, 1151, 1153, 1163, 1171} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1175_1220 {q : ℕ} (h1 : 1175 ≤ q) (h2 : q ≤ 1220) (hq : q.Prime) :
    q ∈ ({1181, 1187, 1193, 1201, 1213, 1217} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1129_1220 {q : ℕ} (h1 : 1129 ≤ q) (h2 : q ≤ 1220) (hq : q.Prime) :
    q ∈ ({1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217} : Finset ℕ) := by
  by_cases hm : q ≤ 1174
  · have h := psl_1129_1174 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1175_1220 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1221_1266 {q : ℕ} (h1 : 1221 ≤ q) (h2 : q ≤ 1266) (hq : q.Prime) :
    q ∈ ({1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1267_1311 {q : ℕ} (h1 : 1267 ≤ q) (h2 : q ≤ 1311) (hq : q.Prime) :
    q ∈ ({1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1221_1311 {q : ℕ} (h1 : 1221 ≤ q) (h2 : q ≤ 1311) (hq : q.Prime) :
    q ∈ ({1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1266
  · have h := psl_1221_1266 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1267_1311 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1129_1311 {q : ℕ} (h1 : 1129 ≤ q) (h2 : q ≤ 1311) (hq : q.Prime) :
    q ∈ ({1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1220
  · have h := psl_1129_1220 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1221_1311 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1312_1357 {q : ℕ} (h1 : 1312 ≤ q) (h2 : q ≤ 1357) (hq : q.Prime) :
    q ∈ ({1319, 1321, 1327} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1358_1402 {q : ℕ} (h1 : 1358 ≤ q) (h2 : q ≤ 1402) (hq : q.Prime) :
    q ∈ ({1361, 1367, 1373, 1381, 1399} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1312_1402 {q : ℕ} (h1 : 1312 ≤ q) (h2 : q ≤ 1402) (hq : q.Prime) :
    q ∈ ({1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399} : Finset ℕ) := by
  by_cases hm : q ≤ 1357
  · have h := psl_1312_1357 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1358_1402 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1403_1448 {q : ℕ} (h1 : 1403 ≤ q) (h2 : q ≤ 1448) (hq : q.Prime) :
    q ∈ ({1409, 1423, 1427, 1429, 1433, 1439, 1447} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1449_1493 {q : ℕ} (h1 : 1449 ≤ q) (h2 : q ≤ 1493) (hq : q.Prime) :
    q ∈ ({1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1403_1493 {q : ℕ} (h1 : 1403 ≤ q) (h2 : q ≤ 1493) (hq : q.Prime) :
    q ∈ ({1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493} : Finset ℕ) := by
  by_cases hm : q ≤ 1448
  · have h := psl_1403_1448 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1449_1493 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1312_1493 {q : ℕ} (h1 : 1312 ≤ q) (h2 : q ≤ 1493) (hq : q.Prime) :
    q ∈ ({1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493} : Finset ℕ) := by
  by_cases hm : q ≤ 1402
  · have h := psl_1312_1402 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1403_1493 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1129_1493 {q : ℕ} (h1 : 1129 ≤ q) (h2 : q ≤ 1493) (hq : q.Prime) :
    q ∈ ({1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493} : Finset ℕ) := by
  by_cases hm : q ≤ 1311
  · have h := psl_1129_1311 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1312_1493 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_763_1493 {q : ℕ} (h1 : 763 ≤ q) (h2 : q ≤ 1493) (hq : q.Prime) :
    q ∈ ({769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493} : Finset ℕ) := by
  by_cases hm : q ≤ 1128
  · have h := psl_763_1128 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1129_1493 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma lo_811_5 {m : ℕ} (hx : Ctx m) (hd : 811 ∣ m) :
    123237925029945549681541051061 * 811 ^ (2 * m.factorization 811) ≤ 123085967045938218547531752601 * sigma 1 (811 ^ (2 * m.factorization 811)) := by
  have hsq : 811 ^ 2 ∣ m := hx.hm3 811 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 811 := ((by norm_num : Nat.Prime 811).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 811 := by
    by_contra hlt
    have heqk : m.factorization 811 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (811 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 811), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 811 := by
    by_contra hlt
    have heqk : m.factorization 811 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 281 ∣ sigma 1 (811 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 811), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 281 (by norm_num) (by norm_num) euler_bad_281 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 811 := by
    by_contra hlt
    have heqk : m.factorization 811 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (811 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 811), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 811) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_821_5 {m : ℕ} (hx : Ctx m) (hd : 821 ∣ m) :
    139303130397786313066993951111 * 821 ^ (2 * m.factorization 821) ≤ 139133455452113004524890426201 * sigma 1 (821 ^ (2 * m.factorization 821)) := by
  have hsq : 821 ^ 2 ∣ m := hx.hm7 821 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 821 := ((by norm_num : Nat.Prime 821).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 821 := by
    by_contra hlt
    have heqk : m.factorization 821 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (821 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 821), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 821 := by
    by_contra hlt
    have heqk : m.factorization 821 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (821 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 821), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 821 := by
    by_contra hlt
    have heqk : m.factorization 821 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (821 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 821), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 821) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_823_3 {m : ℕ} (hx : Ctx m) (hd : 823 ∣ m) :
    311119354403376793 * 823 ^ (2 * m.factorization 823) ≤ 310741323596082289 * sigma 1 (823 ^ (2 * m.factorization 823)) := by
  have hsq : 823 ^ 2 ∣ m := hx.hm3 823 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 823 := ((by norm_num : Nat.Prime 823).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 823 := by
    by_contra hlt
    have heqk : m.factorization 823 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 271 ∣ sigma 1 (823 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 823), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 271 (by norm_num) (by norm_num) euler_bad_271 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 823) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_829_3 {m : ℕ} (hx : Ctx m) (hd : 829 ∣ m) :
    324976066035776611 * 829 ^ (2 * m.factorization 829) ≤ 324584056305938521 * sigma 1 (829 ^ (2 * m.factorization 829)) := by
  have hsq : 829 ^ 2 ∣ m := hx.hm3 829 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 829 := ((by norm_num : Nat.Prime 829).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 829 := by
    by_contra hlt
    have heqk : m.factorization 829 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 461 ∣ sigma 1 (829 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 829), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 461 (by norm_num) (by norm_num) euler_bad_461 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 829) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_853_3 {m : ℕ} (hx : Ctx m) (hd : 853 ∣ m) :
    385659135509482843 * 853 ^ (2 * m.factorization 853) ≤ 385207014600327529 * sigma 1 (853 ^ (2 * m.factorization 853)) := by
  have hsq : 853 ^ 2 ∣ m := hx.hm3 853 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 853 := ((by norm_num : Nat.Prime 853).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 853 := by
    by_contra hlt
    have heqk : m.factorization 853 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (853 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 853), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 853) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_877_5 {m : ℕ} (hx : Ctx m) (hd : 877 ∣ m) :
    269458210250114253815773020047 * 877 ^ (2 * m.factorization 877) ≤ 269150960295439095031490496649 * sigma 1 (877 ^ (2 * m.factorization 877)) := by
  have hsq : 877 ^ 2 ∣ m := hx.hm3 877 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 877 := ((by norm_num : Nat.Prime 877).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (877 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (877 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (877 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 877) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_881_5 {m : ℕ} (hx : Ctx m) (hd : 881 ∣ m) :
    282002085693354792001351504411 * 881 ^ (2 * m.factorization 881) ≤ 281681992520036568627910696801 * sigma 1 (881 ^ (2 * m.factorization 881)) := by
  have he1 : 1 ≤ m.factorization 881 := ((by norm_num : Nat.Prime 881).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (881 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (881 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (881 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (881 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 881) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_907_5 {m : ℕ} (hx : Ctx m) (hd : 907 ∣ m) :
    377182869332354606600241676757 * 907 ^ (2 * m.factorization 907) ≤ 376767011703542749261101388249 * sigma 1 (907 ^ (2 * m.factorization 907)) := by
  have hsq : 907 ^ 2 ∣ m := hx.hm3 907 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 907 := ((by norm_num : Nat.Prime 907).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (907 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (907 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (907 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 907) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_971_3 {m : ℕ} (hx : Ctx m) (hd : 971 ∣ m) :
    839001766234416877 * 971 ^ (2 * m.factorization 971) ≤ 838137706742929321 * sigma 1 (971 ^ (2 * m.factorization 971)) := by
  have he1 : 1 ≤ m.factorization 971 := ((by norm_num : Nat.Prime 971).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 971 := by
    by_contra hlt
    have heqk : m.factorization 971 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 79 ∣ sigma 1 (971 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 971), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 971 := by
    by_contra hlt
    have heqk : m.factorization 971 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (971 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 971), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 971) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_977_5 {m : ℕ} (hx : Ctx m) (hd : 977 ∣ m) :
    793214022767771541397334146747 * 977 ^ (2 * m.factorization 977) ≤ 792402135334027660597541583649 * sigma 1 (977 ^ (2 * m.factorization 977)) := by
  have hsq : 977 ^ 2 ∣ m := hx.hm7 977 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 977 := ((by norm_num : Nat.Prime 977).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (977 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (977 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (977 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 977) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_983_2 {m : ℕ} (hx : Ctx m) (hd : 983 ∣ m) :
    934665260881 * 983 ^ (2 * m.factorization 983) ≤ 933714431521 * sigma 1 (983 ^ (2 * m.factorization 983)) := by
  have he1 : 1 ≤ m.factorization 983 := ((by norm_num : Nat.Prime 983).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 983 := by
    by_contra hlt
    have heqk : m.factorization 983 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 103 ∣ sigma 1 (983 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 983), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 103 (by norm_num) (by norm_num) euler_bad_103 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 983) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_991_3 {m : ℕ} (hx : Ctx m) (hd : 991 ∣ m) :
    948157286261299297 * 991 ^ (2 * m.factorization 991) ≤ 947200518061237441 * sigma 1 (991 ^ (2 * m.factorization 991)) := by
  have hsq : 991 ^ 2 ∣ m := hx.hm3 991 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 991 := ((by norm_num : Nat.Prime 991).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 991 := by
    by_contra hlt
    have heqk : m.factorization 991 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (991 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 991), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 991) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1021_5 {m : ℕ} (hx : Ctx m) (hd : 1021 ∣ m) :
    1232205069420837021133426682111 * 1021 ^ (2 * m.factorization 1021) ≤ 1230998208432178023071591788201 * sigma 1 (1021 ^ (2 * m.factorization 1021)) := by
  have hsq : 1021 ^ 2 ∣ m := hx.hm3 1021 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1021 := ((by norm_num : Nat.Prime 1021).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1021 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 197 ∣ sigma 1 (1021 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 197 (by norm_num) (by norm_num) euler_bad_197 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1021 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1021) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1031_5 {m : ℕ} (hx : Ctx m) (hd : 1031 ∣ m) :
    1358338760044481087714791835161 * 1031 ^ (2 * m.factorization 1031) ≤ 1357021263671984015854738690801 * sigma 1 (1031 ^ (2 * m.factorization 1031)) := by
  have hsq : 1031 ^ 2 ∣ m := hx.hm7 1031 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1031 := ((by norm_num : Nat.Prime 1031).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1031 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1031 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1031 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1031) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1039_5 {m : ℕ} (hx : Ctx m) (hd : 1039 ∣ m) :
    1467484996098689051884268954801 * 1039 ^ (2 * m.factorization 1039) ≤ 1466072594754994452219317781601 * sigma 1 (1039 ^ (2 * m.factorization 1039)) := by
  have hsq : 1039 ^ 2 ∣ m := hx.hm3 1039 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1039 := ((by norm_num : Nat.Prime 1039).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1039 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1039 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1039 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1039) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1049_2 {m : ℕ} (hx : Ctx m) (hd : 1049 ∣ m) :
    1212037782901 * 1049 ^ (2 * m.factorization 1049) ≤ 1210882360801 * sigma 1 (1049 ^ (2 * m.factorization 1049)) := by
  have he1 : 1 ≤ m.factorization 1049 := ((by norm_num : Nat.Prime 1049).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1049 := by
    by_contra hlt
    have heqk : m.factorization 1049 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 439 ∣ sigma 1 (1049 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1049), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 439 (by norm_num) (by norm_num) euler_bad_439 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1049) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1051_5 {m : ℕ} (hx : Ctx m) (hd : 1051 ∣ m) :
    1646040729817004980277960720261 * 1051 ^ (2 * m.factorization 1051) ≤ 1644474563565989751942777123001 * sigma 1 (1051 ^ (2 * m.factorization 1051)) := by
  have hsq : 1051 ^ 2 ∣ m := hx.hm3 1051 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1051 := ((by norm_num : Nat.Prime 1051).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1051 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1051 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1051 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1051) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1061_3 {m : ℕ} (hx : Ctx m) (hd : 1061 ∣ m) :
    1427913245040268267 * 1061 ^ (2 * m.factorization 1061) ≤ 1426567426713180361 * sigma 1 (1061 ^ (2 * m.factorization 1061)) := by
  have hsq : 1061 ^ 2 ∣ m := hx.hm7 1061 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1061 := ((by norm_num : Nat.Prime 1061).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1061 := by
    by_contra hlt
    have heqk : m.factorization 1061 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1061 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1061), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1061) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1087_3 {m : ℕ} (hx : Ctx m) (hd : 1087 ∣ m) :
    1651113709150307137 * 1087 ^ (2 * m.factorization 1087) ≤ 1649594745296443009 * sigma 1 (1087 ^ (2 * m.factorization 1087)) := by
  have hsq : 1087 ^ 2 ∣ m := hx.hm3 1087 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1087 := ((by norm_num : Nat.Prime 1087).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1087 := by
    by_contra hlt
    have heqk : m.factorization 1087 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1087 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1087), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1087) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1093_5 {m : ℕ} (hx : Ctx m) (hd : 1093 ∣ m) :
    2435561739614584773669373665143 * 1093 ^ (2 * m.factorization 1093) ≤ 2433333412313930990710847248249 * sigma 1 (1093 ^ (2 * m.factorization 1093)) := by
  have hsq : 1093 ^ 2 ∣ m := hx.hm3 1093 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1093 := ((by norm_num : Nat.Prime 1093).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1093 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1093 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1093 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1093) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1103_3 {m : ℕ} (hx : Ctx m) (hd : 1103 ∣ m) :
    1802382626809496593 * 1103 ^ (2 * m.factorization 1103) ≤ 1800748553711754529 * sigma 1 (1103 ^ (2 * m.factorization 1103)) := by
  have hsq : 1103 ^ 2 ∣ m := hx.hm7 1103 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1103 := ((by norm_num : Nat.Prime 1103).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1103 := by
    by_contra hlt
    have heqk : m.factorization 1103 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1103 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1103) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1109_2 {m : ℕ} (hx : Ctx m) (hd : 1109 ∣ m) :
    1513972443181 * 1109 ^ (2 * m.factorization 1109) ≤ 1512607274161 * sigma 1 (1109 ^ (2 * m.factorization 1109)) := by
  have he1 : 1 ≤ m.factorization 1109 := ((by norm_num : Nat.Prime 1109).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1109 := by
    by_contra hlt
    have heqk : m.factorization 1109 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1109 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1109) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1117_3 {m : ℕ} (hx : Ctx m) (hd : 1117 ∣ m) :
    1944052625982187267 * 1117 ^ (2 * m.factorization 1117) ≤ 1942312202861343769 * sigma 1 (1117 ^ (2 * m.factorization 1117)) := by
  have hsq : 1117 ^ 2 ∣ m := hx.hm3 1117 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1117 := ((by norm_num : Nat.Prime 1117).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1117 := by
    by_contra hlt
    have heqk : m.factorization 1117 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1117 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1117), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1117) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1123_5 {m : ℕ} (hx : Ctx m) (hd : 1123 ∣ m) :
    3192893714737489561249798235933 * 1123 ^ (2 * m.factorization 1123) ≤ 3190050532444758047838177756649 * sigma 1 (1123 ^ (2 * m.factorization 1123)) := by
  have hsq : 1123 ^ 2 ∣ m := hx.hm3 1123 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1123 := ((by norm_num : Nat.Prime 1123).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1123 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (1123 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1123 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1123) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1151_6 {m : ℕ} (hx : Ctx m) (hd : 1151 ∣ m) :
    5411047755429177909534014023847699713 * 1151 ^ (2 * m.factorization 1151) ≤ 5406346584486146477814175610273548801 * sigma 1 (1151 ^ (2 * m.factorization 1151)) := by
  have he1 : 1 ≤ m.factorization 1151 := ((by norm_num : Nat.Prime 1151).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1151 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1151 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1151 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1151 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 463 ∣ sigma 1 (1151 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 463 (by norm_num) (by norm_num) euler_bad_463 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1151) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1171_3 {m : ℕ} (hx : Ctx m) (hd : 1171 ∣ m) :
    2580550745754701077 * 1171 ^ (2 * m.factorization 1171) ≤ 2578347030344150521 * sigma 1 (1171 ^ (2 * m.factorization 1171)) := by
  have hsq : 1171 ^ 2 ∣ m := hx.hm3 1171 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1171 := ((by norm_num : Nat.Prime 1171).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1171 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1171) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1201_3 {m : ℕ} (hx : Ctx m) (hd : 1201 ∣ m) :
    3003445846130425207 * 1201 ^ (2 * m.factorization 1201) ≤ 3000945058581607201 * sigma 1 (1201 ^ (2 * m.factorization 1201)) := by
  have hsq : 1201 ^ 2 ∣ m := hx.hm3 1201 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1201 := ((by norm_num : Nat.Prime 1201).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1201 := by
    by_contra hlt
    have heqk : m.factorization 1201 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1201 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1201), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1201) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1213_5 {m : ℕ} (hx : Ctx m) (hd : 1213 ∣ m) :
    6901860700121203154729787223103 * 1213 ^ (2 * m.factorization 1213) ≤ 6896170790228275534651691767849 * sigma 1 (1213 ^ (2 * m.factorization 1213)) := by
  have hsq : 1213 ^ 2 ∣ m := hx.hm3 1213 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1213 := ((by norm_num : Nat.Prime 1213).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1213 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1213 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1213 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1213) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1223_2 {m : ℕ} (hx : Ctx m) (hd : 1223 ∣ m) :
    2239036014961 * 1223 ^ (2 * m.factorization 1223) ≤ 2237205241441 * sigma 1 (1223 ^ (2 * m.factorization 1223)) := by
  have he1 : 1 ≤ m.factorization 1223 := ((by norm_num : Nat.Prime 1223).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1223 := by
    by_contra hlt
    have heqk : m.factorization 1223 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1223 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1223) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1231_8 {m : ℕ} (hx : Ctx m) (hd : 1231 ∣ m) :
    27827986781526675197594881267427724530922506279297 * 1231 ^ (2 * m.factorization 1231) ≤ 27805380780891803812381562923587409563797467687681 * sigma 1 (1231 ^ (2 * m.factorization 1231)) := by
  have hsq : 1231 ^ 2 ∣ m := hx.hm3 1231 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1231 := ((by norm_num : Nat.Prime 1231).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1231 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 379 ∣ sigma 1 (1231 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 379 (by norm_num) (by norm_num) euler_bad_379 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1231 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1231 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (1231 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (1231 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1231) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1279_3 {m : ℕ} (hx : Ctx m) (hd : 1279 ∣ m) :
    4380896142571925761 * 1279 ^ (2 * m.factorization 1279) ≤ 4377470891483128321 * sigma 1 (1279 ^ (2 * m.factorization 1279)) := by
  have hsq : 1279 ^ 2 ∣ m := hx.hm3 1279 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1279 := ((by norm_num : Nat.Prime 1279).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1279 := by
    by_contra hlt
    have heqk : m.factorization 1279 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1279 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1279), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1279) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1289_5 {m : ℕ} (hx : Ctx m) (hd : 1289 ∣ m) :
    12672614616704105816141363266051 * 1289 ^ (2 * m.factorization 1289) ≤ 12662783263238858255384077491601 * sigma 1 (1289 ^ (2 * m.factorization 1289)) := by
  have he1 : 1 ≤ m.factorization 1289 := ((by norm_num : Nat.Prime 1289).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 127 ∣ sigma 1 (1289 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 127 (by norm_num) (by norm_num) euler_bad_127 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1289 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1289 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1289 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1289) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1291_3 {m : ℕ} (hx : Ctx m) (hd : 1291 ∣ m) :
    4633338027872695597 * 1291 ^ (2 * m.factorization 1291) ≤ 4629749075101299241 * sigma 1 (1291 ^ (2 * m.factorization 1291)) := by
  have hsq : 1291 ^ 2 ∣ m := hx.hm3 1291 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1291 := ((by norm_num : Nat.Prime 1291).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1291 := by
    by_contra hlt
    have heqk : m.factorization 1291 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1291 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1291), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1291) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1307_3 {m : ℕ} (hx : Ctx m) (hd : 1307 ∣ m) :
    4988683322107922557 * 1307 ^ (2 * m.factorization 1307) ≤ 4984866425916562249 * sigma 1 (1307 ^ (2 * m.factorization 1307)) := by
  have he1 : 1 ≤ m.factorization 1307 := ((by norm_num : Nat.Prime 1307).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1307 := by
    by_contra hlt
    have heqk : m.factorization 1307 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 31 ∣ sigma 1 (1307 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1307), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1307 := by
    by_contra hlt
    have heqk : m.factorization 1307 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (1307 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1307), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1307) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1319_2 {m : ℕ} (hx : Ctx m) (hd : 1319 ∣ m) :
    3029064822961 * 1319 ^ (2 * m.factorization 1319) ≤ 3026768337121 * sigma 1 (1319 ^ (2 * m.factorization 1319)) := by
  have he1 : 1 ≤ m.factorization 1319 := ((by norm_num : Nat.Prime 1319).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1319 := by
    by_contra hlt
    have heqk : m.factorization 1319 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 79 ∣ sigma 1 (1319 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1319), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1319) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1321_5 {m : ℕ} (hx : Ctx m) (hd : 1321 ∣ m) :
    16194109165415342056977240528611 * 1321 ^ (2 * m.factorization 1321) ≤ 16181850188000190397585130581201 * sigma 1 (1321 ^ (2 * m.factorization 1321)) := by
  have hsq : 1321 ^ 2 ∣ m := hx.hm3 1321 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1321 := ((by norm_num : Nat.Prime 1321).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1321 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1321 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1321 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1321) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1367_3 {m : ℕ} (hx : Ctx m) (hd : 1367 ∣ m) :
    6530236388683625017 * 1367 ^ (2 * m.factorization 1367) ≤ 6525459332071566769 * sigma 1 (1367 ^ (2 * m.factorization 1367)) := by
  have hsq : 1367 ^ 2 ∣ m := hx.hm7 1367 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1367 := ((by norm_num : Nat.Prime 1367).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1367 := by
    by_contra hlt
    have heqk : m.factorization 1367 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 151 ∣ sigma 1 (1367 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1367), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 151 (by norm_num) (by norm_num) euler_bad_151 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1367) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1381_3 {m : ℕ} (hx : Ctx m) (hd : 1381 ∣ m) :
    6941872992977362987 * 1381 ^ (2 * m.factorization 1381) ≤ 6936846292765214281 * sigma 1 (1381 ^ (2 * m.factorization 1381)) := by
  have hsq : 1381 ^ 2 ∣ m := hx.hm3 1381 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1381 := ((by norm_num : Nat.Prime 1381).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1381 := by
    by_contra hlt
    have heqk : m.factorization 1381 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1381 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1381), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1381) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1399_6 {m : ℕ} (hx : Ctx m) (hd : 1399 ∣ m) :
    56250076443089006243099285889070551601 * 1399 ^ (2 * m.factorization 1399) ≤ 56209869097525683150716798908449343201 * sigma 1 (1399 ^ (2 * m.factorization 1399)) := by
  have hsq : 1399 ^ 2 ∣ m := hx.hm3 1399 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1399 := ((by norm_num : Nat.Prime 1399).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1399 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1399 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1399 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1399 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1399) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1423_5 {m : ℕ} (hx : Ctx m) (hd : 1423 ∣ m) :
    34068601357460608351406856342833 * 1423 ^ (2 * m.factorization 1423) ≤ 34044659965080101950597715895649 * sigma 1 (1423 ^ (2 * m.factorization 1423)) := by
  have hsq : 1423 ^ 2 ∣ m := hx.hm3 1423 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1423 := ((by norm_num : Nat.Prime 1423).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1423 := by
    by_contra hlt
    have heqk : m.factorization 1423 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 151 ∣ sigma 1 (1423 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1423), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 151 (by norm_num) (by norm_num) euler_bad_151 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1423 := by
    by_contra hlt
    have heqk : m.factorization 1423 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (1423 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1423), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1423 := by
    by_contra hlt
    have heqk : m.factorization 1423 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1423 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1423), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1423) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1451_3 {m : ℕ} (hx : Ctx m) (hd : 1451 ∣ m) :
    9339075466469242957 * 1451 ^ (2 * m.factorization 1451) ≤ 9332639163597796201 * sigma 1 (1451 ^ (2 * m.factorization 1451)) := by
  have hsq : 1451 ^ 2 ∣ m := hx.hm7 1451 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1451 := ((by norm_num : Nat.Prime 1451).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1451 := by
    by_contra hlt
    have heqk : m.factorization 1451 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1451 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1451), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1451) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1453_3 {m : ℕ} (hx : Ctx m) (hd : 1453 ∣ m) :
    9416568797781805843 * 1453 ^ (2 * m.factorization 1453) ≤ 9410088020907902329 * sigma 1 (1453 ^ (2 * m.factorization 1453)) := by
  have hsq : 1453 ^ 2 ∣ m := hx.hm3 1453 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1453 := ((by norm_num : Nat.Prime 1453).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1453 := by
    by_contra hlt
    have heqk : m.factorization 1453 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1453 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1453), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1453) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1459_3 {m : ℕ} (hx : Ctx m) (hd : 1459 ∣ m) :
    9652271277473572021 * 1459 ^ (2 * m.factorization 1459) ≤ 9645655601478045241 * sigma 1 (1459 ^ (2 * m.factorization 1459)) := by
  have hsq : 1459 ^ 2 ∣ m := hx.hm3 1459 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1459 := ((by norm_num : Nat.Prime 1459).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1459 := by
    by_contra hlt
    have heqk : m.factorization 1459 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1459 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1459), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1459) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1471_6 {m : ℕ} (hx : Ctx m) (hd : 1471 ∣ m) :
    102718202448455962998021356542005747073 * 1471 ^ (2 * m.factorization 1471) ≤ 102648373622862179202645407285349047041 * sigma 1 (1471 ^ (2 * m.factorization 1471)) := by
  have hsq : 1471 ^ 2 ∣ m := hx.hm3 1471 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1471 := ((by norm_num : Nat.Prime 1471).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1471 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1471 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1471 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1471 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1471) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1481_3 {m : ℕ} (hx : Ctx m) (hd : 1481 ∣ m) :
    10559021988076375087 * 1481 ^ (2 * m.factorization 1481) ≤ 10551892331095904881 * sigma 1 (1481 ^ (2 * m.factorization 1481)) := by
  have hsq : 1481 ^ 2 ∣ m := hx.hm7 1481 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1481 := ((by norm_num : Nat.Prime 1481).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1481 := by
    by_contra hlt
    have heqk : m.factorization 1481 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1481 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1481), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1481) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma e_29_761 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 761 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 761 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 761, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lb1 hx (by norm_num) h2d
  by_cases h3_cut : 1499 ≤ p3
  · have h4_cut : 1511 ≤ p4 := (gp_1499_1511 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 763 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1493 := (gp_1493_1499 hp3).resolve_right h3_cut
    have hp3_list := psl_763_1493 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 30391 30403 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_30391_30403 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 30431 30449 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_30431_30449 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 30391 30403 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_30391_30403 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 30431 30449 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_30431_30449 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_2 : m.factorization 773 = 1
        ·
          by_cases ha_7_0 : m.factorization 29 = 2
          ·
            exact cm4u 25219 25229 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_7_0) (up_eq1 (by norm_num) ha_1_1) (up_eq1 (by norm_num) ha_3_2) (gp_25219_25229 hp4) (by norm_num)
          · have hlb_7_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_7_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 25253 25261 hx hp4 h34 hpf hlb_7_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_eq1 (by norm_num) ha_3_2) (gp_25253_25261 hp4) (by norm_num)
        · have hlb_3_2 := lo_gt1 hx.hm0 (by norm_num) h3d ha_3_2
          by_cases ha_8_0 : m.factorization 29 = 2
          ·
            exact cm4u 25229 25237 hx hp4 h34 hpf hl1 hl2 hlb_3_2 (up_29_2 ha_8_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_25229_25237 hp4) (by norm_num)
          · have hlb_8_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_8_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 25261 25301 hx hp4 h34 hpf hlb_8_0 hl2 hlb_3_2 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_25261_25301 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_2 : m.factorization 773 = 1
        ·
          by_cases ha_9_0 : m.factorization 29 = 2
          ·
            exact cm4u 25229 25237 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_9_0) (up_std hx.hm0 (by norm_num) h2d) (up_eq1 (by norm_num) ha_4_2) (gp_25229_25237 hp4) (by norm_num)
          · have hlb_9_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_9_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 25261 25301 hx hp4 h34 hpf hlb_9_0 hlb_1_1 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_eq1 (by norm_num) ha_4_2) (gp_25261_25301 hp4) (by norm_num)
        · have hlb_4_2 := lo_gt1 hx.hm0 (by norm_num) h3d ha_4_2
          by_cases ha_10_0 : m.factorization 29 = 2
          ·
            exact cm4u 25229 25237 hx hp4 h34 hpf hl1 hlb_1_1 hlb_4_2 (up_29_2 ha_10_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_25229_25237 hp4) (by norm_num)
          · have hlb_10_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_10_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4 25261 25301 hx hp4 h34 hpf hlb_10_0 hlb_1_1 hlb_4_2 (gp_25261_25301 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 15937 15959 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_15937_15959 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 15959 15971 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_15959_15971 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 15937 15959 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_15937_15959 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 15959 15971 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_15959_15971 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_2 : m.factorization 797 = 1
        ·
          by_cases ha_7_0 : m.factorization 29 = 2
          ·
            exact cm4u 12713 12721 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_7_0) (up_eq1 (by norm_num) ha_1_1) (up_eq1 (by norm_num) ha_3_2) (gp_12713_12721 hp4) (by norm_num)
          · have hlb_7_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_7_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 12721 12739 hx hp4 h34 hpf hlb_7_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_eq1 (by norm_num) ha_3_2) (gp_12721_12739 hp4) (by norm_num)
        · have hlb_3_2 := lo_gt1 hx.hm0 (by norm_num) h3d ha_3_2
          by_cases ha_8_0 : m.factorization 29 = 2
          ·
            exact cm4u 12713 12721 hx hp4 h34 hpf hl1 hl2 hlb_3_2 (up_29_2 ha_8_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_12713_12721 hp4) (by norm_num)
          · have hlb_8_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_8_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 12721 12739 hx hp4 h34 hpf hlb_8_0 hl2 hlb_3_2 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_12721_12739 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_2 : m.factorization 797 = 1
        ·
          by_cases ha_9_0 : m.factorization 29 = 2
          ·
            exact cm4u 12713 12721 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_9_0) (up_std hx.hm0 (by norm_num) h2d) (up_eq1 (by norm_num) ha_4_2) (gp_12713_12721 hp4) (by norm_num)
          · have hlb_9_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_9_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 12721 12739 hx hp4 h34 hpf hlb_9_0 hlb_1_1 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_eq1 (by norm_num) ha_4_2) (gp_12721_12739 hp4) (by norm_num)
        · have hlb_4_2 := lo_gt1 hx.hm0 (by norm_num) h3d ha_4_2
          by_cases ha_10_0 : m.factorization 29 = 2
          ·
            exact cm4u 12713 12721 hx hp4 h34 hpf hl1 hlb_1_1 hlb_4_2 (up_29_2 ha_10_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_12713_12721 hp4) (by norm_num)
          · have hlb_10_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_10_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4 12721 12739 hx hp4 h34 hpf hlb_10_0 hlb_1_1 hlb_4_2 (gp_12721_12739 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 10273 10289 hx hp4 h34 hpf hl1 hl2 hl3 (gp_10273_10289 hp4) (by norm_num)
    ·
      have hl3 := lo_811_5 hx h3d
      exact cm4 9967 9973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_9967_9973 hp4) (by norm_num)
    ·
      have hl3 := lo_821_5 hx h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 8663 8669 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_8663_8669 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 8669 8677 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_8669_8677 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 8663 8669 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_8663_8669 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 8669 8677 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_8669_8677 hp4) (by norm_num)
    ·
      have hl3 := lo_823_3 hx h3d
      exact cm4 8447 8461 hx hp4 h34 hpf hl1 hl2 hl3 (gp_8447_8461 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_2 : m.factorization 827 = 1
        ·
          by_cases ha_7_0 : m.factorization 29 = 2
          ·
            exact cm4u 8039 8053 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_7_0) (up_eq1 (by norm_num) ha_1_1) (up_eq1 (by norm_num) ha_3_2) (gp_8039_8053 hp4) (by norm_num)
          · have hlb_7_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_7_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 8053 8059 hx hp4 h34 hpf hlb_7_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_eq1 (by norm_num) ha_3_2) (gp_8053_8059 hp4) (by norm_num)
        · have hlb_3_2 := lo_gt1 hx.hm0 (by norm_num) h3d ha_3_2
          by_cases ha_8_0 : m.factorization 29 = 2
          ·
            exact cm4u 8039 8053 hx hp4 h34 hpf hl1 hl2 hlb_3_2 (up_29_2 ha_8_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_8039_8053 hp4) (by norm_num)
          · have hlb_8_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_8_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 8053 8059 hx hp4 h34 hpf hlb_8_0 hl2 hlb_3_2 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_8053_8059 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_2 : m.factorization 827 = 1
        ·
          by_cases ha_9_0 : m.factorization 29 = 2
          ·
            exact cm4u 8039 8053 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_9_0) (up_std hx.hm0 (by norm_num) h2d) (up_eq1 (by norm_num) ha_4_2) (gp_8039_8053 hp4) (by norm_num)
          · have hlb_9_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_9_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4u 8053 8059 hx hp4 h34 hpf hlb_9_0 hlb_1_1 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_eq1 (by norm_num) ha_4_2) (gp_8053_8059 hp4) (by norm_num)
        · have hlb_4_2 := lo_gt1 hx.hm0 (by norm_num) h3d ha_4_2
          by_cases ha_10_0 : m.factorization 29 = 2
          ·
            exact cm4u 8039 8053 hx hp4 h34 hpf hl1 hlb_1_1 hlb_4_2 (up_29_2 ha_10_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_8039_8053 hp4) (by norm_num)
          · have hlb_10_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_10_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
            exact cm4 8053 8059 hx hp4 h34 hpf hlb_10_0 hlb_1_1 hlb_4_2 (gp_8053_8059 hp4) (by norm_num)
    ·
      have hl3 := lo_829_3 hx h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 7853 7867 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_7853_7867 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 7867 7873 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_7867_7873 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 7853 7867 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_7853_7867 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 7867 7873 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_7867_7873 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 7057 7069 hx hp4 h34 hpf hl1 hl2 hl3 (gp_7057_7069 hp4) (by norm_num)
    ·
      have hl3 := lo_853_3 hx h3d
      exact cm4 6203 6211 hx hp4 h34 hpf hl1 hl2 hl3 (gp_6203_6211 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 5987 6007 hx hp4 h34 hpf hl1 hl2 hl3 (gp_5987_6007 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 5903 5923 hx hp4 h34 hpf hl1 hl2 hl3 (gp_5903_5923 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 5717 5737 hx hp4 h34 hpf hl1 hl2 hl3 (gp_5717_5737 hp4) (by norm_num)
    ·
      have hl3 := lo_877_5 hx h3d
      exact cm4 5171 5179 hx hp4 h34 hpf hl1 hl2 hl3 (gp_5171_5179 hp4) (by norm_num)
    ·
      have hl3 := lo_881_5 hx h3d
      exact cm4 5039 5051 hx hp4 h34 hpf hl1 hl2 hl3 (gp_5039_5051 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 4973 4987 hx hp4 h34 hpf hl1 hl2 hl3 (gp_4973_4987 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 4831 4861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_4831_4861 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 4327 4337 hx hp4 h34 hpf hl1 hl2 hl3 (gp_4327_4337 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 4231 4241 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_4231_4241 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 4241 4243 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_4241_4243 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 4231 4241 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_4231_4241 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 4241 4243 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_4241_4243 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 4073 4079 hx hp4 h34 hpf hl1 hl2 hl3 (gp_4073_4079 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 3889 3907 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3889_3907 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 3739 3761 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3739_3761 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 3691 3697 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3691_3697 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 3593 3607 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3593_3607 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 3517 3527 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3517_3527 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 3331 3343 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3331_3343 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 3271 3299 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3271_3299 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 3221 3229 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3221_3229 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 3137 3163 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3137_3163 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 3079 3083 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3079_3083 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 3023 3037 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3023_3037 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2917 2927 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2917_2927 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 2879 2887 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_2879_2887 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 2887 2897 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_2887_2897 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 2879 2887 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_2879_2887 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 2887 2897 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_2887_2897 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2837 2843 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2837_2843 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 2819 2833 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2819_2833 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 2749 2753 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2749_2753 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2731 2741 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2731_2741 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 2693 2699 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2693_2699 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 2621 2633 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2621_2633 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 2609 2617 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_2609_2617 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 2617 2621 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_2617_2621 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 2609 2617 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_2609_2617 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 2617 2621 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_2617_2621 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      by_cases ha_1_1 : m.factorization 761 = 1
      ·
        by_cases ha_3_0 : m.factorization 29 = 2
        ·
          exact cm4u 2551 2557 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_3_0) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_2551_2557 hp4) (by norm_num)
        · have hlb_3_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_3_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4u 2557 2579 hx hp4 h34 hpf hlb_3_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_1_1) (up_std hx.hm0 (by norm_num) h3d) (gp_2557_2579 hp4) (by norm_num)
      · have hlb_1_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_1_1
        by_cases ha_4_0 : m.factorization 29 = 2
        ·
          exact cm4u 2551 2557 hx hp4 h34 hpf hl1 hlb_1_1 hl3 (up_29_2 ha_4_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_2551_2557 hp4) (by norm_num)
        · have hlb_4_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_4_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
          exact cm4 2557 2579 hx hp4 h34 hpf hlb_4_0 hlb_1_1 hl3 (gp_2557_2579 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2543 2549 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2543_2549 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2503 2521 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2503_2521 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 2417 2423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2417_2423 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2393 2399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2393_2399 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 2383 2389 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2383_2389 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2357 2371 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2357_2371 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 2341 2347 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2341_2347 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 2311 2333 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2311_2333 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 2281 2287 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2281_2287 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 2251 2267 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2251_2267 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2221 2237 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2221_2237 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 2143 2153 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2143_2153 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2143 2153 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2143_2153 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2099 2111 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2099_2111 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 2083 2087 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2083_2087 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2053 2063 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2053_2063 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2029 2039 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2029_2039 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2017 2027 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2017_2027 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1993 1997 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1993_1997 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1933 1949 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1933_1949 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1901 1907 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1901_1907 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1873 1877 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1873_1877 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1811 1823 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1811_1823 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1811 1823 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1811_1823 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1801 1811 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1801_1811 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1789 1801 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1789_1801 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1787 1789 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1787_1789 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1777 1783 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1777_1783 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1753 1759 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1753_1759 hp4) (by norm_num)
    ·
      have hl3 := lo_1319_2 hx h3d
      exact cm4 1733 1741 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1733_1741 hp4) (by norm_num)
    ·
      have hl3 := lo_1321_5 hx h3d
      exact cm4 1733 1741 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1733_1741 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1367_3 hx h3d
      exact cm4 1657 1663 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1657_1663 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1381_3 hx h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1399_6 hx h3d
      exact cm4 1613 1619 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1613_1619 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1601 1607 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1601_1607 hp4) (by norm_num)
    ·
      have hl3 := lo_1423_5 hx h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1579 1583 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1579_1583 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1571 1579 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1571_1579 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1571 1579 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1571_1579 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1559 1567 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1559_1567 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1553 1559 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1553_1559 hp4) (by norm_num)
    ·
      have hl3 := lo_1451_3 hx h3d
      exact cm4 1549 1553 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1549_1553 hp4) (by norm_num)
    ·
      have hl3 := lo_1453_3 hx h3d
      exact cm4 1549 1553 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1549_1553 hp4) (by norm_num)
    ·
      have hl3 := lo_1459_3 hx h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lo_1471_6 hx h3d
      exact cm4 1523 1531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1523_1531 hp4) (by norm_num)
    ·
      have hl3 := lo_1481_3 hx h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)

/-- Subcase `701 ≤ p2 ≤ 719` in `p1 = 29`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 701 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 719) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `727 ≤ p2 ≤ 739` in `p1 = 29`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 727 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 739) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `743 ≤ p2 ≤ 757` in `p1 = 29`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 743 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 757) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 m hodd hc4 h29d h841d hge_band hq_hi hm3 hm7 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf, _, _⟩ :=
    omega4_decompose hm0 hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp2_o := hodd_p hp2 h2d; have hp3_o := hodd_p hp3 h3d; have hp4_o := hodd_p hp4 h4d
  have hp1_eq : p1 = 29 := by
    have hmem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h29d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 29 := by rcases hmem with rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34]
    rcases hge_band p1 hp1 h1d with h | h
    · exact h
    · exfalso; linarith only [hle, h]
  subst hp1_eq
  have hp2_hi : p2 ≤ 761 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_hi
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · linarith only [h23, hqhi]
    · linarith only [h23, h34, hqhi]
  have hge_sub : ∀ lo : ℕ, lo ≤ p2 → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ lo ≤ q := by
    intro lo hlo q hqp hqd
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hlo
    · exact Or.inr (by linarith only [hlo, h23])
    · exact Or.inr (by linarith only [hlo, h23, h34])
  by_cases hb1 : p2 ≤ 719
  · exact h1 m hodd hc4 h29d h841d hge_band ⟨p2, hp2, h2d, ne_of_gt h12, hb1⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp2_b2 : 727 ≤ p2 := by
      have hgt : 721 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge hb1) (by decide) hp2_o
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
    by_cases hb2 : p2 ≤ 739
    · exact h2 m hodd hc4 h29d h841d (hge_sub 727 hp2_b2) ⟨p2, hp2, h2d, ne_of_gt h12, hb2⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp2_b3 : 743 ≤ p2 := by
        have hgt : 741 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge hb2) (by decide) hp2_o
        by_contra hlt; push Not at hlt
        interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
      by_cases hb3 : p2 ≤ 757
      · exact h3 m hodd hc4 h29d h841d (hge_sub 743 hp2_b3) ⟨p2, hp2, h2d, ne_of_gt h12, hb3⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · have hp2_lo : 761 ≤ p2 := by
          have hgt : 759 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge hb3) (by decide) hp2_o
          by_contra hlt; push Not at hlt
          interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
        have hp2_eq : p2 = 761 := le_antisymm hp2_hi hp2_lo
        subst hp2_eq
        have hbads : HBads m := ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩
        have hx : Ctx m := ⟨hm0, hm3, hm7, heq, hs_e, hbads, h841d⟩
        exact e_29_761 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

namespace Child0

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) < p ^ k * p := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ]
  have hpos : 0 < p ^ k * p := Nat.mul_pos (pow_pos hp.pos k) hp.pos
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p ^ k * p :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma sub_one_lt_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 < p ^ k := by
  have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have h2 : 1 ≤ p := hp.one_le
  omega

private lemma sub_one_le_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 ≤ p ^ k :=
  (sub_one_lt_pow hp hk).le

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_ub_exact {p e a v : ℕ} (hp : p.Prime) (hae : e = a)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * a) ≤ p ^ (2 * e) * v := by
  subst hae
  rw [sigma_prime_pow_val p (2 * e) v hp hv, mul_comm]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_ub_one {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ p ^ (2 * e) * (p ^ 2 + p + 1) := by
  refine prime_pow_sigma_ub_exact hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]
  ring

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private lemma prime_pow_sigma_lower2_le {p u e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ (2 * e) ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hmono := quad_ratio_mono hpu
  have hmul : (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2 ≤ (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2
        = ((u ^ 2 + u + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (u ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = u ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ u ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) :=
          Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma force_exp_succ {m p e a q v : ℕ} (hp : p.Prime) (ha : a ≤ e)
    (hdvd_sig : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hnot : ¬ q ∣ sigma 1 (m ^ 2))
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1)
    (hqv : q ∣ v) : a + 1 ≤ e := by
  by_contra hlt
  have hea : e = a := by omega
  rw [hea, sigma_prime_pow_val p (2 * a) v hp hv] at hdvd_sig
  exact hnot (dvd_trans hqv hdvd_sig)

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : sigma 1 (m ^ 2) * M < m ^ 2 * N) :
    27 * M ≤ 26 * N := by
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * M) := by ring
      _ < 26 * (m ^ 2 * N) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [hm1]
    ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private lemma elim_lower_prefix {m B0 S0 p3 p4 e3 e4 L0 D0 L3 D3 L4 D4 : ℕ}
    (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : L0 * B0 ≤ D0 * S0)
    (hl3 : L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : L4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D3 * D4)
    (hbig : 27 * (D0 * D3 * D4) ≤ 26 * (L0 * L3 * L4)) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have h123 : (L0 * B0) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) ≤
      (D0 * S0) * (D3 * sigma 1 (p3 ^ (2 * e3))) * (D4 * sigma 1 (p4 ^ (2 * e4))) :=
    Nat.mul_le_mul (Nat.mul_le_mul hl0 hl3) hl4
  have hcomb : (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * sigma 1 (m ^ 2) := by
    calc (L0 * L3 * L4) * m ^ 2
        = (L0 * B0) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) := by rw [hm2]; ring
      _ ≤ _ := h123
      _ = (D0 * D3 * D4) * sigma 1 (m ^ 2) := by rw [hsig]; ring
  have h1 : 26 * (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 26 hcomb
    calc 26 * (L0 * L3 * L4) * m ^ 2 = 26 * ((L0 * L3 * L4) * m ^ 2) := by ring
      _ ≤ 26 * ((D0 * D3 * D4) * sigma 1 (m ^ 2)) := hm
      _ = (D0 * D3 * D4) * (26 * sigma 1 (m ^ 2)) := by ring
      _ = (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D3 * D4) * (27 * m ^ 2 - 1) < 27 * (D0 * D3 * D4) * m ^ 2 := by
    have hlt : 27 * m ^ 2 - 1 < 27 * m ^ 2 := by omega
    calc (D0 * D3 * D4) * (27 * m ^ 2 - 1)
        < (D0 * D3 * D4) * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 27 * (D0 * D3 * D4) * m ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def p3SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
private def p4SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma p3SmallDivs_ge2 : ∀ d ∈ p3SmallDivs, 2 ≤ d := by decide
private lemma p4SmallDivs_ge2 : ∀ d ∈ p4SmallDivs, 2 ≤ d := by decide

private def lbFails (N D w : ℕ) : Bool :=
  decide (27 * D * w ^ 2 ≤ 26 * N * (w ^ 2 + w + 1))

private def branchOk (U V N D : ℕ) : Bool :=
  let num := 27 * V
  let prod := 26 * U
  if num ≤ prod then false
  else
    let den := num - prod
    let u0 := num / den
    let u := if u0 % 2 == 0 then u0 - 1 else u0
    if u == 0 then false
    else if lbFails N D u then true
    else if hasSmallDiv u p4SmallDivs && 2 < u && lbFails N D (u - 2) then true
    else false

private lemma false_of_branchOk {m B0 S0 p3 p4 e3 e4 U0 V0 N0 D0 U3 V3 N3 D3 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1) (he4 : 1 ≤ e4)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hlb0 : N0 * B0 ≤ D0 * S0) (hD0_pos : 0 < D0)
    (hub3 : sigma 1 (p3 ^ (2 * e3)) * V3 ≤ p3 ^ (2 * e3) * U3)
    (hV3_le : V3 ≤ p3 ^ (2 * e3)) (hU3_pos : 0 < U3)
    (hlb3 : N3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3))) (hD3_pos : 0 < D3)
    (hok : branchOk (U0 * U3) (V0 * V3) (N0 * N3) (D0 * D3) = true) : False := by
  set U := U0 * U3
  set V := V0 * V3
  set N := N0 * N3
  set D := D0 * D3
  have hlt4 := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h03 : (S0 * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3) ≤
      (B0 * U0) * (p3 ^ (2 * e3) * U3) := Nat.mul_le_mul hub0 hub3
  have hpos03 : 0 < (B0 * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_pos (Nat.mul_pos hB0_pos hU0_pos) (Nat.mul_pos (pow_pos hp3.pos _) hU3_pos)
  have hstrict : sigma 1 (m ^ 2) * (V * (p4 - 1)) < m ^ 2 * (U * p4) := by
    calc sigma 1 (m ^ 2) * (V * (p4 - 1))
        = ((S0 * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := by rw [hsig]; ring
      _ ≤ ((B0 * U0) * (p3 ^ (2 * e3) * U3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := Nat.mul_le_mul_right _ h03
      _ < ((B0 * U0) * (p3 ^ (2 * e3) * U3)) * (p4 ^ (2 * e4) * p4) :=
          Nat.mul_lt_mul_of_pos_left hlt4 hpos03
      _ = m ^ 2 * (U * p4) := by rw [hm2]; ring
  have hMlt : V * (p4 - 1) < m ^ 2 := by
    have h4lt : p4 - 1 < p4 ^ (2 * e4) := sub_one_lt_pow hp4 (by omega)
    have hVle : V ≤ B0 * p3 ^ (2 * e3) := Nat.mul_le_mul hV0_le hV3_le
    have hB03 : 0 < B0 * p3 ^ (2 * e3) := Nat.mul_pos hB0_pos (pow_pos hp3.pos _)
    calc V * (p4 - 1) ≤ (B0 * p3 ^ (2 * e3)) * (p4 - 1) := Nat.mul_le_mul_right _ hVle
      _ < (B0 * p3 ^ (2 * e3)) * p4 ^ (2 * e4) := Nat.mul_lt_mul_of_pos_left h4lt hB03
      _ = m ^ 2 := hm2.symm
  have hup : 27 * V * (p4 - 1) ≤ 26 * U * p4 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  have hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2 := by
    by_contra hge
    have hDpos : 0 < D0 * D3 * p4 ^ 2 := Nat.mul_pos (Nat.mul_pos hD0_pos hD3_pos) (pow_pos hp4.pos 2)
    have hge' : 27 * (D0 * D3) * p4 ^ 2 ≤ 26 * (N0 * N3) * (p4 ^ 2 + p4 + 1) := by
      simpa [N, D] using Nat.le_of_not_lt hge
    exact elim_lower_prefix hm0 hm2 hsig heq hlb0 hlb3 (prime_pow_sigma_lower2 hp4 he4) hDpos
      (by linarith only [hge'])
  unfold branchOk at hok
  set num := 27 * V
  set prod := 26 * U
  by_cases hle : num ≤ prod
  · simp [hle] at hok
  simp only [hle, ↓reduceIte] at hok
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p4 ≤ num := by
    have hp4_1 : 1 ≤ p4 := hp4.one_le
    have hmul' : (num - prod) * p4 ≤ num := by
      zify [hp4_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp4_le_u0 : p4 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp4_le_u : p4 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp4_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp4.one_le hp4_le_u0
      omega
    · simp only [beq_iff_eq] at hev; omega
  have hu_ne : (u == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hok
  simp only [hu_ne, Bool.false_eq_true, ↓reduceIte] at hok
  have hmono_fail : ∀ w : ℕ, p4 ≤ w → lbFails N D w = false := by
    intro w hpw
    simp only [lbFails, decide_eq_false_iff_not, not_le]
    have hq := quad_ratio_mono hpw
    have h1 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 ≤ 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by
      calc 26 * N * (w ^ 2 + w + 1) * p4 ^ 2
          = (26 * N) * ((w ^ 2 + w + 1) * p4 ^ 2) := by ring
        _ ≤ (26 * N) * (w ^ 2 * (p4 ^ 2 + p4 + 1)) := Nat.mul_le_mul_left _ hq
        _ = 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by ring
    have h2 : 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 < 27 * D * p4 ^ 2 * w ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp4.pos hpw) 2)
    have h3 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 < 27 * D * w ^ 2 * p4 ^ 2 := by
      have : 27 * D * p4 ^ 2 * w ^ 2 = 27 * D * w ^ 2 * p4 ^ 2 := by ring
      exact lt_of_le_of_lt h1 (this ▸ h2)
    exact Nat.lt_of_mul_lt_mul_right h3
  rw [hmono_fail u hp4_le_u] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hcond : (hasSmallDiv u p4SmallDivs && decide (2 < u) && lbFails N D (u - 2)) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hok
    simp at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hdiv4, h2u⟩, hlb2⟩
  have hne_u : p4 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv4 p4SmallDivs_ge2 (h ▸ hp4)
  have hp4_le_u2 : p4 ≤ u - 2 := by omega
  have hfalse := hmono_fail (u - 2) hp4_le_u2
  rw [hfalse] at hlb2
  simp at hlb2

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 p3SmallDivs then true
  else if p3 % 3 == 1 || p3 % 7 == 2 || p3 % 7 == 4 then
    branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 4)
  else
    let L1 := p3 ^ 2 + p3 + 1
    let R1 := p3 ^ 2
    if branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * L1) (D0 * R1) then true
    else
      branchOk (U0 * L1) (V0 * R1) (N0 * L1) (D0 * R1) &&
      branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 4)

private lemma false_of_p3Elim {m B0 S0 p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hm3 : p3 % 3 = 1 → 2 ≤ e3)
    (hm7 : p3 % 7 = 2 ∨ p3 % 7 = 4 → 2 ≤ e3)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hlb0 : N0 * B0 ≤ D0 * S0) (hD0_pos : 0 < D0)
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  by_cases hdiv3 : hasSmallDiv p3 p3SmallDivs = true
  · exact absurd hp3 (not_prime_of_hasSmallDiv hdiv3 p3SmallDivs_ge2)
  have hdiv3' : hasSmallDiv p3 p3SmallDivs = false := Bool.eq_false_iff.mpr hdiv3
  rw [hdiv3'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hub3_inf := sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3
  have hV3_inf := sub_one_le_pow hp3 (show 1 ≤ 2 * e3 by omega)
  by_cases hmod : (p3 % 3 == 1 || p3 % 7 == 2 || p3 % 7 == 4) = true
  · rw [hmod] at hcheck
    simp only [↓reduceIte] at hcheck
    simp only [Bool.or_eq_true, beq_iff_eq] at hmod
    have he3_2 : 2 ≤ e3 := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 h3
      · exact hm7 (Or.inl h72)
      · exact hm7 (Or.inr h74)
    exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
      hlb0 hD0_pos hub3_inf hV3_inf hp3.pos (prime_pow_sigma_lower4 hp3 he3_2)
      (pow_pos hp3.pos 4) hcheck
  · have hmod' : (p3 % 3 == 1 || p3 % 7 == 2 || p3 % 7 == 4) = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hfast : branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = true
    · exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
        hlb0 hD0_pos hub3_inf hV3_inf hp3.pos (prime_pow_sigma_lower2 hp3 he3)
        (pow_pos hp3.pos 2) hfast
    · have hfast' : branchOk (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = false :=
        Bool.eq_false_iff.mpr hfast
      rw [hfast'] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      by_cases he3_1 : e3 = 1
      · exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
          hlb0 hD0_pos (prime_pow_sigma_ub_one hp3 he3_1) (by rw [he3_1]) (by omega)
          (prime_pow_sigma_lower2 hp3 he3) (pow_pos hp3.pos 2) hcheck.1
      · have he3_2 : 2 ≤ e3 := by omega
        exact false_of_branchOk hm0 hp3 hp4 hp4o he4 hm2 hsig heq hB0_pos hub0 hV0_le hU0_pos
          hlb0 hD0_pos hub3_inf hV3_inf hp3.pos (prime_pow_sigma_lower4 hp3 he3_2)
          (pow_pos hp3.pos 4) hcheck.2

private def allP3ElimPow (U0 V0 N0 D0 hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p3Elim U0 V0 N0 D0 lo else true
  | d + 1, lo => allP3ElimPow U0 V0 N0 D0 hi d lo && allP3ElimPow U0 V0 N0 D0 hi d (lo + 2 ^ (d + 1))

private lemma p3Elim_of_allP3ElimPow {U0 V0 N0 D0 hi : ℕ} :
    ∀ (d lo p3 : ℕ), allP3ElimPow U0 V0 N0 D0 hi d lo = true →
      lo ≤ p3 → p3 < lo + 2 ^ (d + 1) → p3 < hi → p3 % 2 = lo % 2 →
      p3Elim U0 V0 N0 D0 p3 = true := by
  intro d
  induction d with
  | zero =>
    intro lo p3 h hlo hpow hhi hpar
    have heq : p3 = lo := by omega
    subst heq
    simp only [allP3ElimPow, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p3 h hlo hpow hhi hpar
    simp only [allP3ElimPow, Bool.and_eq_true] at h
    by_cases hlt : p3 < lo + 2 ^ (d + 1)
    · exact ih lo p3 h.1 hlo hlt hhi hpar
    · have h2dvd : 2 ∣ 2 ^ (d + 1) := dvd_pow_self 2 (by omega)
      exact ih (lo + 2 ^ (d + 1)) p3 h.2 (by omega)
        (by rw [pow_succ] at hpow; omega) hhi (by omega)

private lemma p3_gt_of_lb {m B0 S0 p3 p4 e3 e4 N0 D0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : N0 * B0 ≤ D0 * S0)
    (hDpos : 0 < D0 * B ^ 2 * 1)
    (hfail : 27 * (D0 * B ^ 2 * 1) ≤ 26 * (N0 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p3 := by
  by_contra hlt
  have hle : p3 ≤ B := by omega
  have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simp only [one_mul]
    exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  exact elim_lower_prefix hm0 hm2 hsig heq hl0 (prime_pow_sigma_lower2_le hp3 he3 hle) hl4 hDpos hfail

private lemma p3_lt_of_ub {m B0 S0 p3 p4 e3 e4 U0 V0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hB : 2 ≤ B)
    (hfail : 26 * U0 * B * (B + 2) < 27 * V0 * (B - 1) * (B + 1)) :
    p3 < B := by
  have h3lt := sigma_prime_pow_mul_sub_lt p3 (2 * e3) hp3
  have h4lt := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h34lt : (sigma 1 (p3 ^ (2 * e3)) * (p3 - 1)) * (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) <
      (p3 ^ (2 * e3) * p3) * (p4 ^ (2 * e4) * p4) := Nat.mul_lt_mul'' h3lt h4lt
  have hstrict : sigma 1 (m ^ 2) * (V0 * (p3 - 1) * (p4 - 1)) < m ^ 2 * (U0 * p3 * p4) := by
    calc sigma 1 (m ^ 2) * (V0 * (p3 - 1) * (p4 - 1))
        = (S0 * V0) * ((sigma 1 (p3 ^ (2 * e3)) * (p3 - 1)) * (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1))) := by
          rw [hsig]; ring
      _ ≤ (B0 * U0) * ((sigma 1 (p3 ^ (2 * e3)) * (p3 - 1)) * (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1))) :=
          Nat.mul_le_mul_right _ hub0
      _ < (B0 * U0) * ((p3 ^ (2 * e3) * p3) * (p4 ^ (2 * e4) * p4)) :=
          Nat.mul_lt_mul_of_pos_left h34lt (Nat.mul_pos hB0_pos hU0_pos)
      _ = m ^ 2 * (U0 * p3 * p4) := by rw [hm2]; ring
  have hMlt : V0 * (p3 - 1) * (p4 - 1) < m ^ 2 := by
    have h34p : (p3 - 1) * (p4 - 1) < p3 ^ (2 * e3) * p4 ^ (2 * e4) :=
      Nat.mul_lt_mul'' (sub_one_lt_pow hp3 (by omega)) (sub_one_lt_pow hp4 (by omega))
    calc V0 * (p3 - 1) * (p4 - 1) = V0 * ((p3 - 1) * (p4 - 1)) := by ring
      _ ≤ B0 * ((p3 - 1) * (p4 - 1)) := Nat.mul_le_mul_right _ hV0_le
      _ < B0 * (p3 ^ (2 * e3) * p4 ^ (2 * e4)) := Nat.mul_lt_mul_of_pos_left h34p hB0_pos
      _ = m ^ 2 := by rw [hm2]; ring
  have hup : 27 * V0 * (p3 - 1) * (p4 - 1) ≤ 26 * U0 * p3 * p4 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  by_contra hge
  have hp3B : B ≤ p3 := by omega
  have hp4B : B + 2 ≤ p4 := by omega
  have r1 : (B - 1) * p3 ≤ B * (p3 - 1) := by
    zify [show 1 ≤ B by omega, hp3.one_le]; nlinarith
  have r2 : (B + 1) * p4 ≤ (B + 2) * (p4 - 1) := by
    zify [hp4.one_le]; nlinarith
  have r12 : (B - 1) * (B + 1) * (p3 * p4) ≤ B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have h := Nat.mul_le_mul r1 r2; linarith only [h]
  have h1 : 27 * V0 * (B - 1) * (B + 1) * (p3 * p4) ≤
      27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have := Nat.mul_le_mul_left (27 * V0) r12; linarith only [this]
  have h2 : 27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) ≤
      26 * U0 * B * (B + 2) * (p3 * p4) := by
    have := Nat.mul_le_mul_left (B * (B + 2)) hup; linarith only [this]
  have h3 : 26 * U0 * B * (B + 2) * (p3 * p4) <
      27 * V0 * (B - 1) * (B + 1) * (p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp3.pos hp4.pos)
  linarith only [h1, h2, h3]

private lemma elim_prefix_band {m B0 S0 p3 p4 e3 e4 U0 V0 N0 D0 B_lo lo hi d : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hm3 : p3 % 3 = 1 → 2 ≤ e3) (hm7 : p3 % 7 = 2 ∨ p3 % 7 = 4 → 2 ≤ e3)
    (hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB0_pos : 0 < B0)
    (hub0 : S0 * V0 ≤ B0 * U0) (hV0_le : V0 ≤ B0) (hU0_pos : 0 < U0)
    (hlb0 : N0 * B0 ≤ D0 * S0) (hD0_pos : 0 < D0)
    (hBlo_pos : 0 < D0 * B_lo ^ 2 * 1)
    (hlo_fail : 27 * (D0 * B_lo ^ 2 * 1) ≤ 26 * (N0 * (B_lo ^ 2 + B_lo + 1) * 1))
    (hlo_odd : lo % 2 = 1) (hlo_le : lo ≤ B_lo + 2)
    (hhi_ge : 2 ≤ hi)
    (hhi_fail : 26 * U0 * hi * (hi + 2) < 27 * V0 * (hi - 1) * (hi + 1))
    (hcov : hi ≤ lo + 2 ^ (d + 1))
    (hall : allP3ElimPow U0 V0 N0 D0 hi d lo = true) : False := by
  have hge := p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hBlo_pos hlo_fail
  have hlo_p3 : lo ≤ p3 := by omega
  have hhi_p3 := p3_lt_of_ub hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm2 hsig heq hB0_pos
    hub0 hV0_le hU0_pos hhi_ge hhi_fail
  exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hm3 hm7 hm2 hsig heq hB0_pos
    hub0 hV0_le hU0_pos hlb0 hD0_pos
    (p3Elim_of_allP3ElimPow d lo p3 hall hlo_p3 (lt_of_lt_of_le hhi_p3 hcov) hhi_p3 (by omega))

private lemma hall_701_2_1 :
    allP3ElimPow 360485623723 347558590681 360485623723 347558590681 1637 9 821 = true := by decide

private lemma hall_701_5_1 :
    allP3ElimPow 14270987 13759228 214425266329754824153 206735955150952071601 1637 9 821 = true := by decide

private lemma hall_701_2_2 :
    allP3ElimPow 513511241 495096700 177142996497349705 170790639019234081 1637 9 821 = true := by decide

private lemma hall_701_5_2 :
    allP3ElimPow 20329 19600 105368790605592059469518755 101590255097132998936803001 1637 9 821 = true := by decide

private lemma hall_709_2_2 :
    allP3ElimPow 519371569 500754948 185365904724853721 178721554127787841 1616 9 809 = true := by decide

private lemma hall_709_5_2 :
    allP3ElimPow 20561 19824 110259968424218571630277331 106307748360572021967039961 1616 9 809 = true := by decide

private lemma hall_719_2_1 :
    allP3ElimPow 379222557421 365636693041 379222557421 365636693041 1591 9 797 = true := by decide

private lemma hall_719_5_1 :
    allP3ElimPow 15012749 14474908 225570432000727098031 217489232034105209161 1591 9 797 = true := by decide

private lemma hall_719_2_2 :
    allP3ElimPow 526696979 507827758 196043273034347101 189019910471168401 1591 9 797 = true := by decide

private lemma hall_719_5_2 :
    allP3ElimPow 20851 20104 116611116411255275300496511 112433450881583063033079721 1591 9 797 = true := by decide

private lemma mul_ub {S1 V1 B1 U1 S2 V2 B2 U2 : ℕ}
    (h1 : S1 * V1 ≤ B1 * U1) (h2 : S2 * V2 ≤ B2 * U2) :
    (S1 * S2) * (V1 * V2) ≤ (B1 * B2) * (U1 * U2) := by
  calc (S1 * S2) * (V1 * V2) = (S1 * V1) * (S2 * V2) := by ring
    _ ≤ (B1 * U1) * (B2 * U2) := Nat.mul_le_mul h1 h2
    _ = (B1 * B2) * (U1 * U2) := by ring

private lemma mul_lb {N1 B1 D1 S1 N2 B2 D2 S2 : ℕ}
    (h1 : N1 * B1 ≤ D1 * S1) (h2 : N2 * B2 ≤ D2 * S2) :
    (N1 * N2) * (B1 * B2) ≤ (D1 * D2) * (S1 * S2) := by
  calc (N1 * N2) * (B1 * B2) = (N1 * B1) * (N2 * B2) := by ring
    _ ≤ (D1 * S1) * (D2 * S2) := Nat.mul_le_mul h1 h2
    _ = (D1 * D2) * (S1 * S2) := by ring

private lemma p2_cases {p2 : ℕ} (hp2 : p2.Prime) (hlo : 701 ≤ p2) (hhi : p2 ≤ 719) :
    p2 = 701 ∨ p2 = 709 ∨ p2 = 719 := by
  interval_cases p2 <;> first
    | (simp; done)
    | exact absurd hp2 (by norm_num)

theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro m hodd hc4 h29d h841d hge_band hq_hi hm3 hm7 _hs_e
    _hs3 _hs5 hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have heq27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢
    linarith only [heq]
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hc4]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩ <;>
    try (rw [hL] at hlen; simp at hlen)
  subst hlen
  rw [hL] at hnd hsorted
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have hpf : m.primeFactors = {p1, p2, p3, p4} := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change L.toFinset = _
    rw [hL]; ext x; simp
  have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq => by
    rw [← hpf] at hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩
  obtain ⟨hp1, h1d⟩ := hpr p1 (by simp)
  obtain ⟨hp2, h2d⟩ := hpr p2 (by simp)
  obtain ⟨hp3, h3d⟩ := hpr p3 (by simp)
  obtain ⟨hp4, h4d⟩ := hpr p4 (by simp)
  have hodd_p : ∀ {p : ℕ}, p ∣ m → p % 2 = 1 := fun hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp3o : p3 % 2 = 1 := hodd_p h3d
  have hp4o : p4 % 2 = 1 := hodd_p h4d
  have hp1_eq : p1 = 29 := by
    have hmem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h29d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 29 := by rcases hmem with rfl | rfl | rfl | rfl <;> omega
    rcases hge_band p1 hp1 h1d with h | h
    · exact h
    · omega
  subst hp1_eq
  have hp2_lo : 701 ≤ p2 := by
    rcases hge_band p2 hp2 h2d with h | h
    · omega
    · exact h
  have hp2_hi : p2 ≤ 719 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_hi
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · omega
    · omega
  set e1 := m.factorization 29
  set e2 := m.factorization p2
  set e3 := m.factorization p3
  set e4 := m.factorization p4
  have he1_2 : 2 ≤ e1 := by
    rw [← hp1.pow_dvd_iff_le_factorization hm0]
    exact h841d
  have he2 : 1 ≤ e2 := (hp2.dvd_iff_one_le_factorization hm0).mp h2d
  have he3 : 1 ≤ e3 := (hp3.dvd_iff_one_le_factorization hm0).mp h3d
  have he4 : 1 ≤ e4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
  have hm3_p3 : p3 % 3 = 1 → 2 ≤ e3 := fun h => by
    rw [← hp3.pow_dvd_iff_le_factorization hm0]; exact hm3 p3 hp3 h3d h
  have hm7_p3 : p3 % 7 = 2 ∨ p3 % 7 = 4 → 2 ≤ e3 := fun h => by
    rw [← hp3.pow_dvd_iff_le_factorization hm0]; exact hm7 p3 hp3 h3d h
  have hm_eq : m = 29 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have hfac := Nat.prod_factorization_pow_eq_self hm0
    have hprod : m.factorization.prod (fun x k => x ^ k) = 29 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  set B0 := 29 ^ (2 * e1) * p2 ^ (2 * e2)
  set S0 := sigma 1 (29 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))
  have hB0_pos : 0 < B0 := Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hm2 : m ^ 2 = B0 * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    rw [hm_eq]; dsimp only [B0]; ring
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((Nat.coprime_primes ha hb).mpr hlt.ne).pow x y
  have hcop12 : Nat.Coprime (29 ^ (2 * e1)) (p2 ^ (2 * e2)) := hcop hp1 hp2 h12 _ _
  have hcop03 : Nat.Coprime B0 (p3 ^ (2 * e3)) :=
    Nat.Coprime.mul_left (hcop hp1 hp3 (h12.trans h23) _ _) (hcop hp2 hp3 h23 _ _)
  have hcop034 : Nat.Coprime (B0 * p3 ^ (2 * e3)) (p4 ^ (2 * e4)) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (hcop hp1 hp4 ((h12.trans h23).trans h34) _ _)
        (hcop hp2 hp4 (h23.trans h34) _ _))
      (hcop hp3 hp4 h34 _ _)
  have hsig : sigma 1 (m ^ 2) = S0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) := by
    rw [hm2, isMultiplicative_sigma.map_mul_of_coprime hcop034,
      isMultiplicative_sigma.map_mul_of_coprime hcop03]
    dsimp only [B0, S0]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop12]
  have hd1 : sigma 1 (29 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; dsimp only [S0]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  by_cases he1_eq2 : e1 = 2
  · have hub1 : sigma 1 (29 ^ (2 * e1)) * 707281 ≤ 29 ^ (2 * e1) * 732541 := by
      simpa using prime_pow_sigma_ub_exact hp1 he1_eq2 (v := 732541) (by norm_num)
    have hV1 : 707281 ≤ 29 ^ (2 * e1) := by rw [he1_eq2]; norm_num
    have hlb1 : 732541 * 29 ^ (2 * e1) ≤ 707281 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_2 (v := 732541) (by norm_num)
    rcases p2_cases hp2 hp2_lo hp2_hi with rfl | rfl | rfl
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (701 ^ (2 * e2)) * 491401 ≤ 701 ^ (2 * e2) * 492103 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 492103) (by norm_num)
        have hV2 : 491401 ≤ 701 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 492103 * 701 ^ (2 * e2) ≤ 491401 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 492103) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_2_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (701 ^ (2 * e2)) * 700 ≤ 701 ^ (2 * e2) * 701 :=
          sigma_prime_pow_mul_sub_le 701 (2 * e2) hp2
        have hV2 : 700 ≤ 701 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 241819907005 * 701 ^ (2 * e2) ≤ 241474942801 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 241819907005) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_2_2
    · have he2_2 : 2 ≤ e2 := by
        rw [← hp2.pow_dvd_iff_le_factorization hm0]; exact hm3 709 hp2 h2d (by decide)
      have hub2 : sigma 1 (709 ^ (2 * e2)) * 708 ≤ 709 ^ (2 * e2) * 709 :=
        sigma_prime_pow_mul_sub_le 709 (2 * e2) hp2
      have hV2 : 708 ≤ 709 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
      have hlb2 : 253045091981 * 709 ^ (2 * e2) ≤ 252688187761 * sigma 1 (709 ^ (2 * e2)) := by
        simpa using prime_pow_sigma_lb hp2 he2_2 (v := 253045091981) (by norm_num)
      exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
        hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
        (mul_lb hlb1 hlb2) (by decide) (B_lo := 808) (lo := 809) (hi := 1616) (d := 9)
        (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
        (by decide) hall_709_2_2
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (719 ^ (2 * e2)) * 516961 ≤ 719 ^ (2 * e2) * 517681 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 517681) (by norm_num)
        have hV2 : 516961 ≤ 719 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 517681 * 719 ^ (2 * e2) ≤ 516961 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 517681) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_2_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (719 ^ (2 * e2)) * 718 ≤ 719 ^ (2 * e2) * 719 :=
          sigma_prime_pow_mul_sub_le 719 (2 * e2) hp2
        have hV2 : 718 ≤ 719 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 267620888161 * 719 ^ (2 * e2) ≤ 267248675521 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 267620888161) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_2_2
  · have he1_3 : 3 ≤ e1 := by omega
    have he1_4 : 4 ≤ e1 := force_exp_succ hp1 he1_3 hd1 hs7
      (v := 616067011) (by norm_num) ⟨88009573, by norm_num⟩
    have he1_5 : 5 ≤ e1 := force_exp_succ hp1 he1_4 hd1 hs67
      (v := 518112356281) (by norm_num) ⟨7733020243, by norm_num⟩
    have hub1 : sigma 1 (29 ^ (2 * e1)) * 28 ≤ 29 ^ (2 * e1) * 29 :=
      sigma_prime_pow_mul_sub_le 29 (2 * e1) hp1
    have hV1 : 28 ≤ 29 ^ (2 * e1) := sub_one_le_pow hp1 (by omega)
    have hlb1 : 435732491632351 * 29 ^ (2 * e1) ≤ 420707233300201 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 435732491632351) (by norm_num)
    rcases p2_cases hp2 hp2_lo hp2_hi with rfl | rfl | rfl
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (701 ^ (2 * e2)) * 491401 ≤ 701 ^ (2 * e2) * 492103 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 492103) (by norm_num)
        have hV2 : 491401 ≤ 701 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 492103 * 701 ^ (2 * e2) ≤ 491401 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 492103) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_5_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (701 ^ (2 * e2)) * 700 ≤ 701 ^ (2 * e2) * 701 :=
          sigma_prime_pow_mul_sub_le 701 (2 * e2) hp2
        have hV2 : 700 ≤ 701 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 241819907005 * 701 ^ (2 * e2) ≤ 241474942801 * sigma 1 (701 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 241819907005) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 819) (lo := 821) (hi := 1637) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_701_5_2
    · have he2_2 : 2 ≤ e2 := by
        rw [← hp2.pow_dvd_iff_le_factorization hm0]; exact hm3 709 hp2 h2d (by decide)
      have hub2 : sigma 1 (709 ^ (2 * e2)) * 708 ≤ 709 ^ (2 * e2) * 709 :=
        sigma_prime_pow_mul_sub_le 709 (2 * e2) hp2
      have hV2 : 708 ≤ 709 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
      have hlb2 : 253045091981 * 709 ^ (2 * e2) ≤ 252688187761 * sigma 1 (709 ^ (2 * e2)) := by
        simpa using prime_pow_sigma_lb hp2 he2_2 (v := 253045091981) (by norm_num)
      exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
        hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
        (mul_lb hlb1 hlb2) (by decide) (B_lo := 808) (lo := 809) (hi := 1616) (d := 9)
        (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
        (by decide) hall_709_5_2
    · by_cases he2_eq1 : e2 = 1
      · have hub2 : sigma 1 (719 ^ (2 * e2)) * 516961 ≤ 719 ^ (2 * e2) * 517681 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 517681) (by norm_num)
        have hV2 : 516961 ≤ 719 ^ (2 * e2) := by rw [he2_eq1]; norm_num
        have hlb2 : 517681 * 719 ^ (2 * e2) ≤ 516961 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2 (v := 517681) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_5_1
      · have he2_2 : 2 ≤ e2 := by omega
        have hub2 : sigma 1 (719 ^ (2 * e2)) * 718 ≤ 719 ^ (2 * e2) * 719 :=
          sigma_prime_pow_mul_sub_le 719 (2 * e2) hp2
        have hV2 : 718 ≤ 719 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
        have hlb2 : 267620888161 * 719 ^ (2 * e2) ≤ 267248675521 * sigma 1 (719 ^ (2 * e2)) := by
          simpa using prime_pow_sigma_lb hp2 he2_2 (v := 267620888161) (by norm_num)
        exact elim_prefix_band hm0 hp3 hp4 h34 hp3o hp4o he3 he4 hm3_p3 hm7_p3 hm2 hsig heq27
          hB0_pos (mul_ub hub1 hub2) (Nat.mul_le_mul hV1 hV2) (by decide)
          (mul_lb hlb1 hlb2) (by decide) (B_lo := 795) (lo := 797) (hi := 1591) (d := 9)
          (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) hall_719_5_2

end Child0

namespace Child1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) < p ^ k * p := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ]
  have hpos : 0 < p ^ k * p := Nat.mul_pos (pow_pos hp.pos k) hp.pos
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p ^ k * p :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma sub_one_lt_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 < p ^ k := by
  have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have h2 : 1 ≤ p := hp.one_le
  omega

private lemma sub_one_le_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 ≤ p ^ k :=
  (sub_one_lt_pow hp hk).le

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_ub_exact {p e a v : ℕ} (hp : p.Prime) (hae : e = a)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * a) ≤ p ^ (2 * e) * v := by
  subst hae
  rw [sigma_prime_pow_val p (2 * e) v hp hv, mul_comm]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]
  ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ p ^ (2 * e) * (p ^ 2 + p + 1) := by
  refine prime_pow_sigma_ub_exact hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private lemma prime_pow_sigma_lower2_le {p u e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ (2 * e) ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hmono := quad_ratio_mono hpu
  have hmul : (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2 ≤ (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2
        = ((u ^ 2 + u + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (u ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = u ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ u ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) :=
          Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma force_exp_succ {m p e a q v : ℕ} (hp : p.Prime) (ha : a ≤ e)
    (hdvd_sig : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hnot : ¬ q ∣ sigma 1 (m ^ 2))
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1)
    (hqv : q ∣ v) : a + 1 ≤ e := by
  by_contra hlt
  have hea : e = a := by omega
  rw [hea, sigma_prime_pow_val p (2 * a) v hp hv] at hdvd_sig
  exact hnot (dvd_trans hqv hdvd_sig)

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : sigma 1 (m ^ 2) * M < m ^ 2 * N) :
    27 * M ≤ 26 * N := by
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * M) := by ring
      _ < 26 * (m ^ 2 * N) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [hm1]
    ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private lemma elim_lower_3 {m A SA p3 p4 e3 e4 L0 D0 L3 D3 L4 D4 : ℕ}
    (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : L0 * A ≤ D0 * SA)
    (hl3 : L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : L4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D3 * D4)
    (hbig : 27 * (D0 * D3 * D4) ≤ 26 * (L0 * L3 * L4)) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have h123 : (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) ≤
      (D0 * SA) * (D3 * sigma 1 (p3 ^ (2 * e3))) * (D4 * sigma 1 (p4 ^ (2 * e4))) :=
    Nat.mul_le_mul (Nat.mul_le_mul hl0 hl3) hl4
  have hcomb : (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * sigma 1 (m ^ 2) := by
    calc (L0 * L3 * L4) * m ^ 2
        = (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) := by rw [hm2]; ring
      _ ≤ _ := h123
      _ = (D0 * D3 * D4) * sigma 1 (m ^ 2) := by rw [hsig]; ring
  have h1 : 26 * (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 26 hcomb
    calc 26 * (L0 * L3 * L4) * m ^ 2 = 26 * ((L0 * L3 * L4) * m ^ 2) := by ring
      _ ≤ 26 * ((D0 * D3 * D4) * sigma 1 (m ^ 2)) := hm
      _ = (D0 * D3 * D4) * (26 * sigma 1 (m ^ 2)) := by ring
      _ = (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D3 * D4) * (27 * m ^ 2 - 1) < 27 * (D0 * D3 * D4) * m ^ 2 := by
    have hlt : 27 * m ^ 2 - 1 < 27 * m ^ 2 := by omega
    calc (D0 * D3 * D4) * (27 * m ^ 2 - 1)
        < (D0 * D3 * D4) * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 27 * (D0 * D3 * D4) * m ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma upper_ratio_3 {m A SA p3 p4 e3 e4 U0 V0 U3 V3 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hV0 : V0 ≤ A) (hU3 : 0 < U3) (hV3 : V3 ≤ p3 ^ (2 * e3))
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hub0 : SA * V0 ≤ A * U0)
    (hub3 : sigma 1 (p3 ^ (2 * e3)) * V3 ≤ p3 ^ (2 * e3) * U3) :
    27 * (V0 * V3) * (p4 - 1) ≤ 26 * (U0 * U3) * p4 := by
  have hlt4 := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h03 : (SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3) ≤ (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_le_mul hub0 hub3
  have hpos03 : 0 < (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_pos (Nat.mul_pos hA hU0) (Nat.mul_pos (pow_pos hp3.pos _) hU3)
  have hstrict : sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1)) < m ^ 2 * (U0 * U3 * p4) := by
    calc sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1))
        = ((SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := by rw [hsig]; ring
      _ ≤ ((A * U0) * (p3 ^ (2 * e3) * U3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := Nat.mul_le_mul_right _ h03
      _ < ((A * U0) * (p3 ^ (2 * e3) * U3)) * (p4 ^ (2 * e4) * p4) :=
          Nat.mul_lt_mul_of_pos_left hlt4 hpos03
      _ = m ^ 2 * (U0 * U3 * p4) := by rw [hm2]; ring
  have hMlt : V0 * V3 * (p4 - 1) < m ^ 2 := by
    have h4lt : p4 - 1 < p4 ^ (2 * e4) := sub_one_lt_pow hp4 (by omega)
    have h03' : V0 * V3 ≤ A * p3 ^ (2 * e3) := Nat.mul_le_mul hV0 hV3
    have h03_pos : 0 < A * p3 ^ (2 * e3) := Nat.mul_pos hA (pow_pos hp3.pos _)
    calc V0 * V3 * (p4 - 1) ≤ (A * p3 ^ (2 * e3)) * (p4 - 1) := Nat.mul_le_mul_right _ h03'
      _ < (A * p3 ^ (2 * e3)) * p4 ^ (2 * e4) := Nat.mul_lt_mul_of_pos_left h4lt h03_pos
      _ = m ^ 2 := hm2.symm
  have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
  linarith only [hrat]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def p3SmallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
private def p4SmallDivs : List ℕ := [3, 5, 7, 11]

private lemma p3SmallDivs_ge2 : ∀ d ∈ p3SmallDivs, 2 ≤ d := by decide
private lemma p4SmallDivs_ge2 : ∀ d ∈ p4SmallDivs, 2 ≤ d := by decide

private def checkUbLb (U V N D : ℕ) : Bool :=
  let num := 27 * V
  let prod := 26 * U
  if num ≤ prod then false
  else
    let den := num - prod
    let u0 := num / den
    let u := if u0 % 2 == 0 then u0 - 1 else u0
    if u == 0 then false
    else if decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) then true
    else if hasSmallDiv u p4SmallDivs && decide (2 < u) &&
            decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1)) then true
    else false

private lemma false_of_checkUbLb {U V N D p4 : ℕ}
    (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (hup : 27 * V * (p4 - 1) ≤ 26 * U * p4)
    (hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2)
    (hcheck : checkUbLb U V N D = true) : False := by
  unfold checkUbLb at hcheck
  set num := 27 * V
  set prod := 26 * U
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p4 ≤ num := by
    have hp4_1 : 1 ≤ p4 := hp4.one_le
    have hmul' : (num - prod) * p4 ≤ num := by
      zify [hp4_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp4_le_u0 : p4 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp4_le_u : p4 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      omega
    · exact hp4_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp4.one_le hp4_le_u0
      omega
    · simp only [beq_iff_eq] at hev
      omega
  have hu_ne : (u == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hcheck
  simp only [hu_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hmono_fail : ∀ w : ℕ, p4 ≤ w → ¬ (27 * D * w ^ 2 ≤ 26 * N * (w ^ 2 + w + 1)) := by
    intro w hpw
    apply not_le_of_gt
    have hq := quad_ratio_mono hpw
    have h1 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 ≤ 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by
      calc 26 * N * (w ^ 2 + w + 1) * p4 ^ 2
          = (26 * N) * ((w ^ 2 + w + 1) * p4 ^ 2) := by ring
        _ ≤ (26 * N) * (w ^ 2 * (p4 ^ 2 + p4 + 1)) := Nat.mul_le_mul_left _ hq
        _ = 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by ring
    have h2 : 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 < 27 * D * p4 ^ 2 * w ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp4.pos hpw) 2)
    have h3 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 < 27 * D * w ^ 2 * p4 ^ 2 := by
      have : 27 * D * p4 ^ 2 * w ^ 2 = 27 * D * w ^ 2 * p4 ^ 2 := by ring
      exact lt_of_le_of_lt h1 (this ▸ h2)
    exact Nat.lt_of_mul_lt_mul_right h3
  have hfail_u : decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) = false :=
    decide_eq_false (hmono_fail u hp4_le_u)
  rw [hfail_u] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcond : (hasSmallDiv u p4SmallDivs && decide (2 < u) &&
      decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1))) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hcheck
    simp at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hdiv4, h2u⟩, hlb2⟩
  have hne_u : p4 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv4 p4SmallDivs_ge2 (h ▸ hp4)
  have hp4_le_u2 : p4 ≤ u - 2 := by omega
  exact hmono_fail (u - 2) hp4_le_u2 hlb2

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 p3SmallDivs then true
  else
    let s1 := p3 ^ 2 + p3 + 1
    let k1 := p3 ^ 2
    if checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s1) (D0 * k1) then true
    else
      let s2 := p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1
      let k2 := p3 ^ 4
      checkUbLb (U0 * s1) (V0 * k1) (N0 * s1) (D0 * k1) &&
      checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s2) (D0 * k2)

private lemma false_of_p3Elim {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  by_cases hdiv3 : hasSmallDiv p3 p3SmallDivs = true
  · exact absurd hp3 (not_prime_of_hasSmallDiv hdiv3 p3SmallDivs_ge2)
  have hdiv3' : hasSmallDiv p3 p3SmallDivs = false := Bool.eq_false_iff.mpr hdiv3
  rw [hdiv3'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hlo_of : ∀ L3 D3 : ℕ, 0 < D3 →
      L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)) →
      26 * (N0 * L3) * (p4 ^ 2 + p4 + 1) < 27 * (D0 * D3) * p4 ^ 2 := by
    intro L3 D3 hD3 hL3
    by_contra hge
    have hDpos : 0 < D0 * D3 * p4 ^ 2 := Nat.mul_pos (Nat.mul_pos hD0 hD3) (pow_pos hp4.pos 2)
    exact elim_lower_3 hm0 hm2 hsig heq hlb0 hL3 (prime_pow_sigma_lower2 hp4 he4) hDpos
      (by linarith only [Nat.le_of_not_lt hge])
  have hlo1 := hlo_of (p3 ^ 2 + p3 + 1) (p3 ^ 2) (pow_pos hp3.pos 2) (prime_pow_sigma_lower2 hp3 he3)
  by_cases hfast : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = true
  · exact false_of_checkUbLb hp4 hp4o hup_gen hlo1 hfast
  have hfast' : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = false :=
    Bool.eq_false_iff.mpr hfast
  simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
  by_cases he3_1 : e3 = 1
  · have hup1 : 27 * (V0 * p3 ^ 2) * (p4 - 1) ≤ 26 * (U0 * (p3 ^ 2 + p3 + 1)) * p4 :=
      upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 (by positivity) (by rw [he3_1])
        hm2 hsig heq hub0 (prime_pow_sigma_ub1 hp3 he3_1)
    exact false_of_checkUbLb hp4 hp4o hup1 hlo1 hcheck.1
  · have he3_2 : 2 ≤ e3 := by omega
    have hlo2 := hlo_of (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) (p3 ^ 4) (pow_pos hp3.pos 4)
      (prime_pow_sigma_lower4 hp3 he3_2)
    exact false_of_checkUbLb hp4 hp4o hup_gen hlo2 hcheck.2

private def allP3ElimOdd (U0 V0 N0 D0 hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p3Elim U0 V0 N0 D0 lo else true
  | d + 1, lo => allP3ElimOdd U0 V0 N0 D0 hi d lo &&
      allP3ElimOdd U0 V0 N0 D0 hi d (lo + 2 ^ (d + 1))

private lemma p3Elim_of_allP3ElimOdd {U0 V0 N0 D0 hi : ℕ} :
    ∀ (d lo p3 : ℕ), allP3ElimOdd U0 V0 N0 D0 hi d lo = true →
      lo ≤ p3 → p3 < lo + 2 ^ (d + 1) → lo % 2 = p3 % 2 → p3 < hi →
      p3Elim U0 V0 N0 D0 p3 = true := by
  intro d
  induction d with
  | zero =>
    intro lo p3 h hlo hpow hpar hhi
    have heq : p3 = lo := by omega
    subst heq
    simp only [allP3ElimOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p3 h hlo hpow hpar hhi
    simp only [allP3ElimOdd, Bool.and_eq_true] at h
    by_cases hlt : p3 < lo + 2 ^ (d + 1)
    · exact ih lo p3 h.1 hlo hlt hpar hhi
    · have hpow' : p3 < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p3 % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p3 h.2 (by omega) hpow' hpar' hhi

private lemma p3_gt_of_lb {m A SA p3 p4 e3 e4 N0 D0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : N0 * A ≤ D0 * SA)
    (hDpos : 0 < D0 * B ^ 2 * 1)
    (hfail : 27 * (D0 * B ^ 2 * 1) ≤ 26 * (N0 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p3 := by
  by_contra hlt
  have hle : p3 ≤ B := by omega
  have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simp only [one_mul]
    exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  exact elim_lower_3 hm0 hm2 hsig heq hl0 (prime_pow_sigma_lower2_le hp3 he3 hle) hl4 hDpos hfail

private lemma p3_lt_of_ub {U0 V0 p3 p4 B : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (hup : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4)
    (hB : 2 ≤ B)
    (hfail : 26 * U0 * B * (B + 2) < 27 * V0 * (B - 1) * (B + 1)) :
    p3 < B := by
  by_contra hge
  have hp3B : B ≤ p3 := by omega
  have hp4B : B + 2 ≤ p4 := by omega
  have r1 : (B - 1) * p3 ≤ B * (p3 - 1) := by
    zify [show 1 ≤ B by omega, hp3.one_le]
    nlinarith
  have r2 : (B + 1) * p4 ≤ (B + 2) * (p4 - 1) := by
    zify [hp4.one_le]
    nlinarith
  have r12 : (B - 1) * (B + 1) * (p3 * p4) ≤ B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have h := Nat.mul_le_mul r1 r2
    linarith only [h]
  have h1 : 27 * V0 * (B - 1) * (B + 1) * (p3 * p4) ≤
      27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have := Nat.mul_le_mul_left (27 * V0) r12
    linarith only [this]
  have h2 : 27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) ≤
      26 * U0 * B * (B + 2) * (p3 * p4) := by
    have := Nat.mul_le_mul_left (B * (B + 2)) hup
    linarith only [this]
  have h3 : 26 * U0 * B * (B + 2) * (p3 * p4) <
      27 * V0 * (B - 1) * (B + 1) * (p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp3.pos hp4.pos)
  linarith only [h1, h2, h3]

private lemma elim_branch {m A SA p3 p4 e3 e4 U0 V0 N0 D0 B_lo lo hi : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hlo_step : lo = B_lo + 1 ∨ (lo = B_lo + 2 ∧ B_lo % 2 = 1))
    (hlo_odd : lo % 2 = 1) (hhi2 : 2 ≤ hi) (hcov : hi ≤ lo + 2 ^ 10)
    (hDpos : 0 < D0 * B_lo ^ 2 * 1)
    (hfail_lo : 27 * (D0 * B_lo ^ 2 * 1) ≤ 26 * (N0 * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi : 26 * U0 * hi * (hi + 2) < 27 * V0 * (hi - 1) * (hi + 1))
    (hall : allP3ElimOdd U0 V0 N0 D0 hi 9 lo = true) : False := by
  have hge := p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hDpos hfail_lo
  have hlo_p3 : lo ≤ p3 := by
    rcases hlo_step with rfl | ⟨rfl, hoddB⟩
    · exact hge
    · omega
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hhi_p3 := p3_lt_of_ub hp3 hp4 h34 hp3o hp4o hup_gen hhi2 hfail_hi
  have helim := p3Elim_of_allP3ElimOdd 9 lo p3 hall hlo_p3
    (lt_of_lt_of_le hhi_p3 hcov) (by omega) hhi_p3
  exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA hU0 hD0 hV0 hub0 hlb0 hm2 hsig heq helim

private lemma factor_m4 {m p1 p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4}) :
    m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) ∧
    sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2))) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, mul_assoc]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 : p1 < p3 := h12.trans h23
  have h14 : p1 < p4 := h13.trans h34
  have h24 : p2 < p4 := h23.trans h34
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
    hcop hp3 hp4 h34 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma omega4_decompose {m : ℕ} (hcard : m.primeFactors.card = 4) :
    ∃ p1 p2 p3 p4 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp)
    exact ⟨p1, p2, p3, p4, h12, h23, h34,
      h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, hpf_eq⟩

private lemma hall_727_2 :
    allP3ElimOdd 532557307 513486006 204911989805953421 197573928371566321 1572 9 787 = true := by
  decide

private lemma hall_727_5 :
    allP3ElimOdd 21083 20328 121886436231543343550854031 117521580216991201028972041 1572 9 787 = true := by
  decide

private lemma hall_733_2 :
    allP3ElimOdd 536952553 517729692 211758440106538121 204177503882282401 1558 9 781 = true := by
  decide

private lemma hall_733_5 :
    allP3ElimOdd 21257 20496 125958864734945651109765731 121449540932749610822673721 1558 9 781 = true := by
  decide

private lemma hall_739_2 :
    allP3ElimOdd 541347799 521973378 218775037587986261 210945247404393121 1544 9 773 = true := by
  decide

private lemma hall_739_5 :
    allP3ElimOdd 21431 20664 130132500754462206174271271 125475152610247746222774841 1545 9 773 = true := by
  decide

private lemma mul_ub {A1 S1 U1 V1 A2 S2 U2 V2 : ℕ}
    (h1 : S1 * V1 ≤ A1 * U1) (h2 : S2 * V2 ≤ A2 * U2) :
    (S1 * S2) * (V1 * V2) ≤ (A1 * A2) * (U1 * U2) := by
  calc (S1 * S2) * (V1 * V2) = (S1 * V1) * (S2 * V2) := by ring
    _ ≤ (A1 * U1) * (A2 * U2) := Nat.mul_le_mul h1 h2
    _ = (A1 * A2) * (U1 * U2) := by ring

private lemma mul_lb {A1 S1 N1 D1 A2 S2 N2 D2 : ℕ}
    (h1 : N1 * A1 ≤ D1 * S1) (h2 : N2 * A2 ≤ D2 * S2) :
    (N1 * N2) * (A1 * A2) ≤ (D1 * D2) * (S1 * S2) := by
  calc (N1 * N2) * (A1 * A2) = (N1 * A1) * (N2 * A2) := by ring
    _ ≤ (D1 * S1) * (D2 * S2) := Nat.mul_le_mul h1 h2
    _ = (D1 * D2) * (S1 * S2) := by ring

private lemma elim_p2_fixed {m p2 p3 p4 e1 e2 e3 e4 N2 D2 B_lo lo hi2 hi5 : ℕ}
    (hm0 : m ≠ 0) (hp1 : Nat.Prime 29) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he1_2 : 2 ≤ e1) (he2_2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2))
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hN2 : (p2 - 1) * N2 = p2 ^ 5 - 1) (hD2 : D2 = p2 ^ 4)
    (hlo_step : lo = B_lo + 1 ∨ (lo = B_lo + 2 ∧ B_lo % 2 = 1))
    (hlo_odd : lo % 2 = 1) (hhi2_ge : 2 ≤ hi2) (hhi5_ge : 2 ≤ hi5)
    (hcov2 : hi2 ≤ lo + 2 ^ 10) (hcov5 : hi5 ≤ lo + 2 ^ 10)
    (hDpos2 : 0 < (707281 * D2) * B_lo ^ 2 * 1)
    (hfail_lo2 : 27 * ((707281 * D2) * B_lo ^ 2 * 1) ≤
      26 * ((732541 * N2) * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi2 : 26 * (732541 * p2) * hi2 * (hi2 + 2) <
      27 * (707281 * (p2 - 1)) * (hi2 - 1) * (hi2 + 1))
    (hall2 : allP3ElimOdd (732541 * p2) (707281 * (p2 - 1)) (732541 * N2) (707281 * D2) hi2 9 lo = true)
    (hDpos5 : 0 < (420707233300201 * D2) * B_lo ^ 2 * 1)
    (hfail_lo5 : 27 * ((420707233300201 * D2) * B_lo ^ 2 * 1) ≤
      26 * ((435732491632351 * N2) * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi5 : 26 * (29 * p2) * hi5 * (hi5 + 2) <
      27 * (28 * (p2 - 1)) * (hi5 - 1) * (hi5 + 1))
    (hall5 : allP3ElimOdd (29 * p2) (28 * (p2 - 1)) (435732491632351 * N2) (420707233300201 * D2) hi5 9 lo = true) :
    False := by
  have hA : 0 < 29 ^ (2 * e1) * p2 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub2 := sigma_prime_pow_mul_sub_le p2 (2 * e2) hp2
  have hV2 : p2 - 1 ≤ p2 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
  have hlb2 : N2 * p2 ^ (2 * e2) ≤ D2 * sigma 1 (p2 ^ (2 * e2)) := by
    rw [hD2]
    exact prime_pow_sigma_lb hp2 he2_2 hN2
  have hD2_pos : 0 < D2 := by rw [hD2]; exact pow_pos hp2.pos 4
  by_cases he1_eq2 : e1 = 2
  · have hub1 : sigma 1 (29 ^ (2 * e1)) * 707281 ≤ 29 ^ (2 * e1) * 732541 := by
      simpa using prime_pow_sigma_ub_exact hp1 he1_eq2 (v := 732541) (by norm_num)
    have hlb1 : 732541 * 29 ^ (2 * e1) ≤ 707281 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_2 (v := 732541) (by norm_num)
    have hV1 : 707281 ≤ 29 ^ (2 * e1) := by rw [he1_eq2]; norm_num
    exact elim_branch hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
      (Nat.mul_pos (by decide) hp2.pos) (Nat.mul_pos (by decide) hD2_pos)
      (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
      hm2 hsig heq hlo_step hlo_odd hhi2_ge hcov2 hDpos2 hfail_lo2 hfail_hi2 hall2
  · have hd1 : sigma 1 (29 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have he1_3 : 3 ≤ e1 := by omega
    have he1_4 : 4 ≤ e1 := force_exp_succ hp1 he1_3 hd1 hs7
      (v := 616067011) (by norm_num) ⟨88009573, by norm_num⟩
    have he1_5 : 5 ≤ e1 := force_exp_succ hp1 he1_4 hd1 hs67
      (v := 518112356281) (by norm_num) ⟨7733020243, by norm_num⟩
    have hub1 : sigma 1 (29 ^ (2 * e1)) * 28 ≤ 29 ^ (2 * e1) * 29 :=
      sigma_prime_pow_mul_sub_le 29 (2 * e1) hp1
    have hlb1 : 435732491632351 * 29 ^ (2 * e1) ≤ 420707233300201 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 435732491632351) (by norm_num)
    have hV1 : 28 ≤ 29 ^ (2 * e1) := sub_one_le_pow hp1 (by omega)
    exact elim_branch hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
      (Nat.mul_pos (by decide) hp2.pos) (Nat.mul_pos (by decide) hD2_pos)
      (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
      hm2 hsig heq hlo_step hlo_odd hhi5_ge hcov5 hDpos5 hfail_lo5 hfail_hi5 hall5

theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro m hodd hc4 h29d h841d hge_band hq_hi hm3 _hm7 _hs_e
    _hs3 _hs5 hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf⟩ :=
    omega4_decompose hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp1_eq : p1 = 29 := by
    have hmem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h29d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 29 := by rcases hmem with rfl | rfl | rfl | rfl <;> omega
    rcases hge_band p1 hp1 h1d with h | h
    · exact h
    · omega
  subst hp1_eq
  have hp2_lo : 727 ≤ p2 := by
    rcases hge_band p2 hp2 h2d with h | h
    · omega
    · exact h
  have hp2_hi : p2 ≤ 739 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_hi
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · omega
    · omega
  have ⟨hm2, hsig⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have he1_2 : 2 ≤ m.factorization 29 := by
    have hpow : 29 ^ 2 ∣ m := by simpa using h841d
    exact (hp1.pow_dvd_iff_le_factorization hm0).mp hpow
  have he3_1 : 1 ≤ m.factorization p3 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp3, h3d, hm0⟩))
  have he4_1 : 1 ≤ m.factorization p4 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp4, h4d, hm0⟩))
  have hp2_cases : p2 = 727 ∨ p2 = 733 ∨ p2 = 739 := by
    interval_cases p2 <;> first
      | (simp; done)
      | exact absurd hp2_o (by decide)
      | exact absurd hp2 (by norm_num)
  rcases hp2_cases with rfl | rfl | rfl
  · have he2_2 : 2 ≤ m.factorization 727 :=
      (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 727 hp2 h2d (by decide))
    exact elim_p2_fixed hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_2 he2_2 he3_1 he4_1
      hs7 hs67 hm2 hsig heq (N2 := 279727673681) (D2 := 279342903841)
      (B_lo := 786) (lo := 787) (hi2 := 1572) (hi5 := 1572)
      (by norm_num) (by norm_num) (Or.inl rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hall_727_2
      (by decide) (by norm_num) (by norm_num) hall_727_5
  · have he2_2 : 2 ≤ m.factorization 733 :=
      (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 733 hp2 h2d (by decide))
    exact elim_p2_fixed hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_2 he2_2 he3_1 he4_1
      hs7 hs67 hm2 hsig heq (N2 := 289073840381) (D2 := 288679469521)
      (B_lo := 779) (lo := 781) (hi2 := 1558) (hi5 := 1558)
      (by norm_num) (by norm_num) (Or.inr ⟨rfl, by decide⟩) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hall_733_2
      (by decide) (by norm_num) (by norm_num) hall_733_5
  · have he2_2 : 2 ≤ m.factorization 739 :=
      (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 739 hp2 h2d (by decide))
    exact elim_p2_fixed hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_2 he2_2 he3_1 he4_1
      hs7 hs67 hm2 hsig heq (N2 := 298652276921) (D2 := 298248146641)
      (B_lo := 772) (lo := 773) (hi2 := 1544) (hi5 := 1545)
      (by norm_num) (by norm_num) (Or.inl rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hall_739_2
      (by decide) (by norm_num) (by norm_num) hall_739_5

end Child1

namespace Child2

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) < p ^ k * p := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ]
  have hpos : 0 < p ^ k * p := Nat.mul_pos (pow_pos hp.pos k) hp.pos
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p ^ k * p :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma sub_one_lt_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 < p ^ k := by
  have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have h2 : 1 ≤ p := hp.one_le
  omega

private lemma sub_one_le_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 ≤ p ^ k :=
  (sub_one_lt_pow hp hk).le

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_ub_exact {p e a v : ℕ} (hp : p.Prime) (hae : e = a)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * a) ≤ p ^ (2 * e) * v := by
  subst hae
  rw [sigma_prime_pow_val p (2 * e) v hp hv, mul_comm]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]
  ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ p ^ (2 * e) * (p ^ 2 + p + 1) := by
  refine prime_pow_sigma_ub_exact hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private lemma prime_pow_sigma_lower2_le {p u e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ (2 * e) ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hmono := quad_ratio_mono hpu
  have hmul : (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2 ≤ (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2
        = ((u ^ 2 + u + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (u ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = u ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ u ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) :=
          Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma force_exp_succ {m p e a q v : ℕ} (hp : p.Prime) (ha : a ≤ e)
    (hdvd_sig : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hnot : ¬ q ∣ sigma 1 (m ^ 2))
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1)
    (hqv : q ∣ v) : a + 1 ≤ e := by
  by_contra hlt
  have hea : e = a := by omega
  rw [hea, sigma_prime_pow_val p (2 * a) v hp hv] at hdvd_sig
  exact hnot (dvd_trans hqv hdvd_sig)

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : sigma 1 (m ^ 2) * M < m ^ 2 * N) :
    27 * M ≤ 26 * N := by
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * M) := by ring
      _ < 26 * (m ^ 2 * N) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [hm1]
    ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private lemma elim_lower_3 {m A SA p3 p4 e3 e4 L0 D0 L3 D3 L4 D4 : ℕ}
    (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : L0 * A ≤ D0 * SA)
    (hl3 : L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : L4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D3 * D4)
    (hbig : 27 * (D0 * D3 * D4) ≤ 26 * (L0 * L3 * L4)) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have h123 : (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) ≤
      (D0 * SA) * (D3 * sigma 1 (p3 ^ (2 * e3))) * (D4 * sigma 1 (p4 ^ (2 * e4))) :=
    Nat.mul_le_mul (Nat.mul_le_mul hl0 hl3) hl4
  have hcomb : (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * sigma 1 (m ^ 2) := by
    calc (L0 * L3 * L4) * m ^ 2
        = (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) := by rw [hm2]; ring
      _ ≤ _ := h123
      _ = (D0 * D3 * D4) * sigma 1 (m ^ 2) := by rw [hsig]; ring
  have h1 : 26 * (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 26 hcomb
    calc 26 * (L0 * L3 * L4) * m ^ 2 = 26 * ((L0 * L3 * L4) * m ^ 2) := by ring
      _ ≤ 26 * ((D0 * D3 * D4) * sigma 1 (m ^ 2)) := hm
      _ = (D0 * D3 * D4) * (26 * sigma 1 (m ^ 2)) := by ring
      _ = (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D3 * D4) * (27 * m ^ 2 - 1) < 27 * (D0 * D3 * D4) * m ^ 2 := by
    have hlt : 27 * m ^ 2 - 1 < 27 * m ^ 2 := by omega
    calc (D0 * D3 * D4) * (27 * m ^ 2 - 1)
        < (D0 * D3 * D4) * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 27 * (D0 * D3 * D4) * m ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma upper_ratio_3 {m A SA p3 p4 e3 e4 U0 V0 U3 V3 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hV0 : V0 ≤ A) (hU3 : 0 < U3) (hV3 : V3 ≤ p3 ^ (2 * e3))
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hub0 : SA * V0 ≤ A * U0)
    (hub3 : sigma 1 (p3 ^ (2 * e3)) * V3 ≤ p3 ^ (2 * e3) * U3) :
    27 * (V0 * V3) * (p4 - 1) ≤ 26 * (U0 * U3) * p4 := by
  have hlt4 := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h03 : (SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3) ≤ (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_le_mul hub0 hub3
  have hpos03 : 0 < (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_pos (Nat.mul_pos hA hU0) (Nat.mul_pos (pow_pos hp3.pos _) hU3)
  have hstrict : sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1)) < m ^ 2 * (U0 * U3 * p4) := by
    calc sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1))
        = ((SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := by rw [hsig]; ring
      _ ≤ ((A * U0) * (p3 ^ (2 * e3) * U3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := Nat.mul_le_mul_right _ h03
      _ < ((A * U0) * (p3 ^ (2 * e3) * U3)) * (p4 ^ (2 * e4) * p4) :=
          Nat.mul_lt_mul_of_pos_left hlt4 hpos03
      _ = m ^ 2 * (U0 * U3 * p4) := by rw [hm2]; ring
  have hMlt : V0 * V3 * (p4 - 1) < m ^ 2 := by
    have h4lt : p4 - 1 < p4 ^ (2 * e4) := sub_one_lt_pow hp4 (by omega)
    have h03' : V0 * V3 ≤ A * p3 ^ (2 * e3) := Nat.mul_le_mul hV0 hV3
    have h03_pos : 0 < A * p3 ^ (2 * e3) := Nat.mul_pos hA (pow_pos hp3.pos _)
    calc V0 * V3 * (p4 - 1) ≤ (A * p3 ^ (2 * e3)) * (p4 - 1) := Nat.mul_le_mul_right _ h03'
      _ < (A * p3 ^ (2 * e3)) * p4 ^ (2 * e4) := Nat.mul_lt_mul_of_pos_left h4lt h03_pos
      _ = m ^ 2 := hm2.symm
  have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
  linarith only [hrat]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def p3SmallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
private def p4SmallDivs : List ℕ := [3, 5, 7, 11]

private lemma p3SmallDivs_ge2 : ∀ d ∈ p3SmallDivs, 2 ≤ d := by decide
private lemma p4SmallDivs_ge2 : ∀ d ∈ p4SmallDivs, 2 ≤ d := by decide

private def checkUbLb (U V N D : ℕ) : Bool :=
  let num := 27 * V
  let prod := 26 * U
  if num ≤ prod then false
  else
    let den := num - prod
    let u0 := num / den
    let u := if u0 % 2 == 0 then u0 - 1 else u0
    if u == 0 then false
    else if decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) then true
    else if hasSmallDiv u p4SmallDivs && decide (2 < u) &&
            decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1)) then true
    else false

private lemma false_of_checkUbLb {U V N D p4 : ℕ}
    (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (hup : 27 * V * (p4 - 1) ≤ 26 * U * p4)
    (hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2)
    (hcheck : checkUbLb U V N D = true) : False := by
  unfold checkUbLb at hcheck
  set num := 27 * V
  set prod := 26 * U
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p4 ≤ num := by
    have hp4_1 : 1 ≤ p4 := hp4.one_le
    have hmul' : (num - prod) * p4 ≤ num := by
      zify [hp4_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp4_le_u0 : p4 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp4_le_u : p4 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      omega
    · exact hp4_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp4.one_le hp4_le_u0
      omega
    · simp only [beq_iff_eq] at hev
      omega
  have hu_ne : (u == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hcheck
  simp only [hu_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hmono_fail : ∀ w : ℕ, p4 ≤ w → ¬ (27 * D * w ^ 2 ≤ 26 * N * (w ^ 2 + w + 1)) := by
    intro w hpw
    apply not_le_of_gt
    have hq := quad_ratio_mono hpw
    have h1 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 ≤ 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by
      calc 26 * N * (w ^ 2 + w + 1) * p4 ^ 2
          = (26 * N) * ((w ^ 2 + w + 1) * p4 ^ 2) := by ring
        _ ≤ (26 * N) * (w ^ 2 * (p4 ^ 2 + p4 + 1)) := Nat.mul_le_mul_left _ hq
        _ = 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by ring
    have h2 : 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 < 27 * D * p4 ^ 2 * w ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp4.pos hpw) 2)
    have h3 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 < 27 * D * w ^ 2 * p4 ^ 2 := by
      have : 27 * D * p4 ^ 2 * w ^ 2 = 27 * D * w ^ 2 * p4 ^ 2 := by ring
      exact lt_of_le_of_lt h1 (this ▸ h2)
    exact Nat.lt_of_mul_lt_mul_right h3
  have hfail_u : decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) = false :=
    decide_eq_false (hmono_fail u hp4_le_u)
  rw [hfail_u] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcond : (hasSmallDiv u p4SmallDivs && decide (2 < u) &&
      decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1))) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hcheck
    simp at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hdiv4, h2u⟩, hlb2⟩
  have hne_u : p4 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv4 p4SmallDivs_ge2 (h ▸ hp4)
  have hp4_le_u2 : p4 ≤ u - 2 := by omega
  exact hmono_fail (u - 2) hp4_le_u2 hlb2

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 p3SmallDivs then true
  else
    let s1 := p3 ^ 2 + p3 + 1
    let k1 := p3 ^ 2
    if checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s1) (D0 * k1) then true
    else
      let s2 := p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1
      let k2 := p3 ^ 4
      checkUbLb (U0 * s1) (V0 * k1) (N0 * s1) (D0 * k1) &&
      checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s2) (D0 * k2)

private lemma false_of_p3Elim {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  by_cases hdiv3 : hasSmallDiv p3 p3SmallDivs = true
  · exact absurd hp3 (not_prime_of_hasSmallDiv hdiv3 p3SmallDivs_ge2)
  have hdiv3' : hasSmallDiv p3 p3SmallDivs = false := Bool.eq_false_iff.mpr hdiv3
  rw [hdiv3'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hlo_of : ∀ L3 D3 : ℕ, 0 < D3 →
      L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)) →
      26 * (N0 * L3) * (p4 ^ 2 + p4 + 1) < 27 * (D0 * D3) * p4 ^ 2 := by
    intro L3 D3 hD3 hL3
    by_contra hge
    have hDpos : 0 < D0 * D3 * p4 ^ 2 := Nat.mul_pos (Nat.mul_pos hD0 hD3) (pow_pos hp4.pos 2)
    exact elim_lower_3 hm0 hm2 hsig heq hlb0 hL3 (prime_pow_sigma_lower2 hp4 he4) hDpos
      (by linarith only [Nat.le_of_not_lt hge])
  have hlo1 := hlo_of (p3 ^ 2 + p3 + 1) (p3 ^ 2) (pow_pos hp3.pos 2) (prime_pow_sigma_lower2 hp3 he3)
  by_cases hfast : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = true
  · exact false_of_checkUbLb hp4 hp4o hup_gen hlo1 hfast
  have hfast' : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = false :=
    Bool.eq_false_iff.mpr hfast
  simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
  by_cases he3_1 : e3 = 1
  · have hup1 : 27 * (V0 * p3 ^ 2) * (p4 - 1) ≤ 26 * (U0 * (p3 ^ 2 + p3 + 1)) * p4 :=
      upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 (by positivity) (by rw [he3_1])
        hm2 hsig heq hub0 (prime_pow_sigma_ub1 hp3 he3_1)
    exact false_of_checkUbLb hp4 hp4o hup1 hlo1 hcheck.1
  · have he3_2 : 2 ≤ e3 := by omega
    have hlo2 := hlo_of (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) (p3 ^ 4) (pow_pos hp3.pos 4)
      (prime_pow_sigma_lower4 hp3 he3_2)
    exact false_of_checkUbLb hp4 hp4o hup_gen hlo2 hcheck.2

private def allP3ElimOdd (U0 V0 N0 D0 hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p3Elim U0 V0 N0 D0 lo else true
  | d + 1, lo => allP3ElimOdd U0 V0 N0 D0 hi d lo &&
      allP3ElimOdd U0 V0 N0 D0 hi d (lo + 2 ^ (d + 1))

private lemma p3Elim_of_allP3ElimOdd {U0 V0 N0 D0 hi : ℕ} :
    ∀ (d lo p3 : ℕ), allP3ElimOdd U0 V0 N0 D0 hi d lo = true →
      lo ≤ p3 → p3 < lo + 2 ^ (d + 1) → lo % 2 = p3 % 2 → p3 < hi →
      p3Elim U0 V0 N0 D0 p3 = true := by
  intro d
  induction d with
  | zero =>
    intro lo p3 h hlo hpow hpar hhi
    have heq : p3 = lo := by omega
    subst heq
    simp only [allP3ElimOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p3 h hlo hpow hpar hhi
    simp only [allP3ElimOdd, Bool.and_eq_true] at h
    by_cases hlt : p3 < lo + 2 ^ (d + 1)
    · exact ih lo p3 h.1 hlo hlt hpar hhi
    · have hpow' : p3 < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p3 % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p3 h.2 (by omega) hpow' hpar' hhi

private lemma p3_gt_of_lb {m A SA p3 p4 e3 e4 N0 D0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : N0 * A ≤ D0 * SA)
    (hDpos : 0 < D0 * B ^ 2 * 1)
    (hfail : 27 * (D0 * B ^ 2 * 1) ≤ 26 * (N0 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p3 := by
  by_contra hlt
  have hle : p3 ≤ B := by omega
  have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simp only [one_mul]
    exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  exact elim_lower_3 hm0 hm2 hsig heq hl0 (prime_pow_sigma_lower2_le hp3 he3 hle) hl4 hDpos hfail

private lemma p3_lt_of_ub {U0 V0 p3 p4 B : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (hup : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4)
    (hB : 2 ≤ B)
    (hfail : 26 * U0 * B * (B + 2) < 27 * V0 * (B - 1) * (B + 1)) :
    p3 < B := by
  by_contra hge
  have hp3B : B ≤ p3 := by omega
  have hp4B : B + 2 ≤ p4 := by omega
  have r1 : (B - 1) * p3 ≤ B * (p3 - 1) := by
    zify [show 1 ≤ B by omega, hp3.one_le]
    nlinarith
  have r2 : (B + 1) * p4 ≤ (B + 2) * (p4 - 1) := by
    zify [hp4.one_le]
    nlinarith
  have r12 : (B - 1) * (B + 1) * (p3 * p4) ≤ B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have h := Nat.mul_le_mul r1 r2
    linarith only [h]
  have h1 : 27 * V0 * (B - 1) * (B + 1) * (p3 * p4) ≤
      27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have := Nat.mul_le_mul_left (27 * V0) r12
    linarith only [this]
  have h2 : 27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) ≤
      26 * U0 * B * (B + 2) * (p3 * p4) := by
    have := Nat.mul_le_mul_left (B * (B + 2)) hup
    linarith only [this]
  have h3 : 26 * U0 * B * (B + 2) * (p3 * p4) <
      27 * V0 * (B - 1) * (B + 1) * (p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp3.pos hp4.pos)
  linarith only [h1, h2, h3]

private lemma elim_branch {m A SA p3 p4 e3 e4 U0 V0 N0 D0 B_lo lo hi : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hlo_step : lo = B_lo + 1 ∨ (lo = B_lo + 2 ∧ B_lo % 2 = 1))
    (hlo_odd : lo % 2 = 1) (hhi2 : 2 ≤ hi) (hcov : hi ≤ lo + 2 ^ 10)
    (hDpos : 0 < D0 * B_lo ^ 2 * 1)
    (hfail_lo : 27 * (D0 * B_lo ^ 2 * 1) ≤ 26 * (N0 * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi : 26 * U0 * hi * (hi + 2) < 27 * V0 * (hi - 1) * (hi + 1))
    (hall : allP3ElimOdd U0 V0 N0 D0 hi 9 lo = true) : False := by
  have hge := p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hDpos hfail_lo
  have hlo_p3 : lo ≤ p3 := by
    rcases hlo_step with rfl | ⟨rfl, hoddB⟩
    · exact hge
    · omega
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hhi_p3 := p3_lt_of_ub hp3 hp4 h34 hp3o hp4o hup_gen hhi2 hfail_hi
  have helim := p3Elim_of_allP3ElimOdd 9 lo p3 hall hlo_p3
    (lt_of_lt_of_le hhi_p3 hcov) (by omega) hhi_p3
  exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA hU0 hD0 hV0 hub0 hlb0 hm2 hsig heq helim

private lemma factor_m4 {m p1 p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4}) :
    m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) ∧
    sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2))) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, mul_assoc]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 : p1 < p3 := h12.trans h23
  have h14 : p1 < p4 := h13.trans h34
  have h24 : p2 < p4 := h23.trans h34
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
    hcop hp3 hp4 h34 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma omega4_decompose {m : ℕ} (hcard : m.primeFactors.card = 4) :
    ∃ p1 p2 p3 p4 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp)
    exact ⟨p1, p2, p3, p4, h12, h23, h34,
      h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, hpf_eq⟩

private lemma hall_743_1_2 :
    allP3ElimOdd 404943537013 390453768769 404943537013 390453768769 1536 9 769 = true := by
  decide

private lemma hall_743_1_5 :
    allP3ElimOdd 16030997 15457372 240869871246922206343 232251007436142661849 1536 9 769 = true := by
  decide

private lemma hall_743_2_2 :
    allP3ElimOdd 544277963 524802502 223548675209500141 215549612595157681 1536 9 769 = true := by
  decide

private lemma hall_743_2_5 :
    allP3ElimOdd 21547 20776 132971971876177130863915951 128213936404115120331078601 1536 9 769 = true := by
  decide

private lemma hall_751_2 :
    allP3ElimOdd 550138291 530460750 233329880493970205 224984054789675281 1519 9 761 = true := by
  decide

private lemma hall_751_5 :
    allP3ElimOdd 21779 21000 138790061170523330659544255 133825762642040607156028201 1519 9 761 = true := by
  decide

private lemma hall_757_2 :
    allP3ElimOdd 554533537 534704436 240873786081142841 232260581804455681 1507 9 755 = true := by
  decide

private lemma hall_757_5 :
    allP3ElimOdd 21953 21168 143277352363969085331665651 138154010606318500769736601 1507 9 755 = true := by
  decide

private lemma mul_ub {A1 S1 U1 V1 A2 S2 U2 V2 : ℕ}
    (h1 : S1 * V1 ≤ A1 * U1) (h2 : S2 * V2 ≤ A2 * U2) :
    (S1 * S2) * (V1 * V2) ≤ (A1 * A2) * (U1 * U2) := by
  calc (S1 * S2) * (V1 * V2) = (S1 * V1) * (S2 * V2) := by ring
    _ ≤ (A1 * U1) * (A2 * U2) := Nat.mul_le_mul h1 h2
    _ = (A1 * A2) * (U1 * U2) := by ring

private lemma mul_lb {A1 S1 N1 D1 A2 S2 N2 D2 : ℕ}
    (h1 : N1 * A1 ≤ D1 * S1) (h2 : N2 * A2 ≤ D2 * S2) :
    (N1 * N2) * (A1 * A2) ≤ (D1 * D2) * (S1 * S2) := by
  calc (N1 * N2) * (A1 * A2) = (N1 * A1) * (N2 * A2) := by ring
    _ ≤ (D1 * S1) * (D2 * S2) := Nat.mul_le_mul h1 h2
    _ = (D1 * D2) * (S1 * S2) := by ring

private lemma elim_p2_gen {m p2 p3 p4 e1 e2 e3 e4 U2 V2 N2 D2 B_lo lo hi2 hi5 : ℕ}
    (hm0 : m ≠ 0) (hp1 : Nat.Prime 29) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he1_2 : 2 ≤ e1) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2))
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hU2 : 0 < U2) (hD2 : 0 < D2) (hV2 : V2 ≤ p2 ^ (2 * e2))
    (hub2 : sigma 1 (p2 ^ (2 * e2)) * V2 ≤ p2 ^ (2 * e2) * U2)
    (hlb2 : N2 * p2 ^ (2 * e2) ≤ D2 * sigma 1 (p2 ^ (2 * e2)))
    (hlo_step : lo = B_lo + 1 ∨ (lo = B_lo + 2 ∧ B_lo % 2 = 1))
    (hlo_odd : lo % 2 = 1) (hhi2_ge : 2 ≤ hi2) (hhi5_ge : 2 ≤ hi5)
    (hcov2 : hi2 ≤ lo + 2 ^ 10) (hcov5 : hi5 ≤ lo + 2 ^ 10)
    (hDpos2 : 0 < (707281 * D2) * B_lo ^ 2 * 1)
    (hfail_lo2 : 27 * ((707281 * D2) * B_lo ^ 2 * 1) ≤
      26 * ((732541 * N2) * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi2 : 26 * (732541 * U2) * hi2 * (hi2 + 2) <
      27 * (707281 * V2) * (hi2 - 1) * (hi2 + 1))
    (hall2 : allP3ElimOdd (732541 * U2) (707281 * V2) (732541 * N2) (707281 * D2) hi2 9 lo = true)
    (hDpos5 : 0 < (420707233300201 * D2) * B_lo ^ 2 * 1)
    (hfail_lo5 : 27 * ((420707233300201 * D2) * B_lo ^ 2 * 1) ≤
      26 * ((435732491632351 * N2) * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi5 : 26 * (29 * U2) * hi5 * (hi5 + 2) <
      27 * (28 * V2) * (hi5 - 1) * (hi5 + 1))
    (hall5 : allP3ElimOdd (29 * U2) (28 * V2) (435732491632351 * N2) (420707233300201 * D2) hi5 9 lo = true) :
    False := by
  have hA : 0 < 29 ^ (2 * e1) * p2 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  by_cases he1_eq2 : e1 = 2
  · have hub1 : sigma 1 (29 ^ (2 * e1)) * 707281 ≤ 29 ^ (2 * e1) * 732541 := by
      simpa using prime_pow_sigma_ub_exact hp1 he1_eq2 (v := 732541) (by norm_num)
    have hlb1 : 732541 * 29 ^ (2 * e1) ≤ 707281 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_2 (v := 732541) (by norm_num)
    have hV1 : 707281 ≤ 29 ^ (2 * e1) := by rw [he1_eq2]; norm_num
    exact elim_branch hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
      (Nat.mul_pos (by decide) hU2) (Nat.mul_pos (by decide) hD2)
      (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
      hm2 hsig heq hlo_step hlo_odd hhi2_ge hcov2 hDpos2 hfail_lo2 hfail_hi2 hall2
  · have hd1 : sigma 1 (29 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have he1_3 : 3 ≤ e1 := by omega
    have he1_4 : 4 ≤ e1 := force_exp_succ hp1 he1_3 hd1 hs7
      (v := 616067011) (by norm_num) ⟨88009573, by norm_num⟩
    have he1_5 : 5 ≤ e1 := force_exp_succ hp1 he1_4 hd1 hs67
      (v := 518112356281) (by norm_num) ⟨7733020243, by norm_num⟩
    have hub1 : sigma 1 (29 ^ (2 * e1)) * 28 ≤ 29 ^ (2 * e1) * 29 :=
      sigma_prime_pow_mul_sub_le 29 (2 * e1) hp1
    have hlb1 : 435732491632351 * 29 ^ (2 * e1) ≤ 420707233300201 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 435732491632351) (by norm_num)
    have hV1 : 28 ≤ 29 ^ (2 * e1) := sub_one_le_pow hp1 (by omega)
    exact elim_branch hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
      (Nat.mul_pos (by decide) hU2) (Nat.mul_pos (by decide) hD2)
      (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
      hm2 hsig heq hlo_step hlo_odd hhi5_ge hcov5 hDpos5 hfail_lo5 hfail_hi5 hall5

private lemma elim_p2_fixed {m p2 p3 p4 e1 e2 e3 e4 N2 D2 B_lo lo hi2 hi5 : ℕ}
    (hm0 : m ≠ 0) (hp1 : Nat.Prime 29) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he1_2 : 2 ≤ e1) (he2_2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2))
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hN2 : (p2 - 1) * N2 = p2 ^ 5 - 1) (hD2 : D2 = p2 ^ 4)
    (hlo_step : lo = B_lo + 1 ∨ (lo = B_lo + 2 ∧ B_lo % 2 = 1))
    (hlo_odd : lo % 2 = 1) (hhi2_ge : 2 ≤ hi2) (hhi5_ge : 2 ≤ hi5)
    (hcov2 : hi2 ≤ lo + 2 ^ 10) (hcov5 : hi5 ≤ lo + 2 ^ 10)
    (hDpos2 : 0 < (707281 * D2) * B_lo ^ 2 * 1)
    (hfail_lo2 : 27 * ((707281 * D2) * B_lo ^ 2 * 1) ≤
      26 * ((732541 * N2) * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi2 : 26 * (732541 * p2) * hi2 * (hi2 + 2) <
      27 * (707281 * (p2 - 1)) * (hi2 - 1) * (hi2 + 1))
    (hall2 : allP3ElimOdd (732541 * p2) (707281 * (p2 - 1)) (732541 * N2) (707281 * D2) hi2 9 lo = true)
    (hDpos5 : 0 < (420707233300201 * D2) * B_lo ^ 2 * 1)
    (hfail_lo5 : 27 * ((420707233300201 * D2) * B_lo ^ 2 * 1) ≤
      26 * ((435732491632351 * N2) * (B_lo ^ 2 + B_lo + 1) * 1))
    (hfail_hi5 : 26 * (29 * p2) * hi5 * (hi5 + 2) <
      27 * (28 * (p2 - 1)) * (hi5 - 1) * (hi5 + 1))
    (hall5 : allP3ElimOdd (29 * p2) (28 * (p2 - 1)) (435732491632351 * N2) (420707233300201 * D2) hi5 9 lo = true) :
    False :=
  elim_p2_gen hm0 hp1 hp2 hp3 hp4 hp3o hp4o h34 he1_2 he3 he4 hs7 hs67 hm2 hsig heq
    hp2.pos (by rw [hD2]; exact pow_pos hp2.pos 4) (sub_one_le_pow hp2 (by omega))
    (sigma_prime_pow_mul_sub_le p2 (2 * e2) hp2) (by rw [hD2]; exact prime_pow_sigma_lb hp2 he2_2 hN2)
    hlo_step hlo_odd hhi2_ge hhi5_ge hcov2 hcov5 hDpos2 hfail_lo2 hfail_hi2 hall2
    hDpos5 hfail_lo5 hfail_hi5 hall5

theorem result : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro m hodd hc4 h29d h841d hge_band hq_hi hm3 _hm7 _hs_e
    _hs3 _hs5 hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf⟩ :=
    omega4_decompose hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp1_eq : p1 = 29 := by
    have hmem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h29d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 29 := by rcases hmem with rfl | rfl | rfl | rfl <;> omega
    rcases hge_band p1 hp1 h1d with h | h
    · exact h
    · omega
  subst hp1_eq
  have hp2_lo : 743 ≤ p2 := by
    rcases hge_band p2 hp2 h2d with h | h
    · omega
    · exact h
  have hp2_hi : p2 ≤ 757 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_hi
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · omega
    · omega
  have ⟨hm2, hsig⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have he1_2 : 2 ≤ m.factorization 29 := by
    have hpow : 29 ^ 2 ∣ m := by simpa using h841d
    exact (hp1.pow_dvd_iff_le_factorization hm0).mp hpow
  have he2_1 : 1 ≤ m.factorization p2 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp2, h2d, hm0⟩))
  have he3_1 : 1 ≤ m.factorization p3 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp3, h3d, hm0⟩))
  have he4_1 : 1 ≤ m.factorization p4 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp4, h4d, hm0⟩))
  have hp2_cases : p2 = 743 ∨ p2 = 751 ∨ p2 = 757 := by
    interval_cases p2 <;> first
      | (simp; done)
      | exact absurd hp2_o (by decide)
      | exact absurd hp2 (by norm_num)
  rcases hp2_cases with rfl | rfl | rfl
  · by_cases he2_eq1 : m.factorization 743 = 1
    · exact elim_p2_gen hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_2 he3_1 he4_1
        hs7 hs67 hm2 hsig heq (U2 := 552793) (V2 := 552049) (N2 := 552793) (D2 := 552049)
        (B_lo := 768) (lo := 769) (hi2 := 1536) (hi5 := 1536)
        (by decide) (by decide) (by rw [he2_eq1]; norm_num)
        (by simpa using prime_pow_sigma_ub1 hp2 he2_eq1)
        (by simpa using prime_pow_sigma_lower2 hp2 he2_1)
        (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num) hall_743_1_2
        (by decide) (by norm_num) (by norm_num) hall_743_1_5
    · have he2_2 : 2 ≤ m.factorization 743 := by omega
      exact elim_p2_fixed hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_2 he2_2 he3_1 he4_1
        hs7 hs67 hm2 hsig heq (N2 := 305168823601) (D2 := 304758098401)
        (B_lo := 768) (lo := 769) (hi2 := 1536) (hi5 := 1536)
        (by norm_num) (by norm_num) (Or.inl rfl) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hall_743_2_2
        (by decide) (by norm_num) (by norm_num) hall_743_2_5
  · have he2_2 : 2 ≤ m.factorization 751 :=
      (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 751 hp2 h2d (by decide))
    exact elim_p2_fixed hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_2 he2_2 he3_1 he4_1
      hs7 hs67 hm2 hsig heq (N2 := 318521257505) (D2 := 318097128001)
      (B_lo := 760) (lo := 761) (hi2 := 1519) (hi5 := 1519)
      (by norm_num) (by norm_num) (Or.inl rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hall_751_2
      (by decide) (by norm_num) (by norm_num) hall_751_5
  · have he2_2 : 2 ≤ m.factorization 757 :=
      (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 757 hp2 h2d (by decide))
    exact elim_p2_fixed hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_2 he2_2 he3_1 he4_1
      hs7 hs67 hm2 hsig heq (N2 := 328819528301) (D2 := 328385156401)
      (B_lo := 753) (lo := 755) (hi2 := 1507) (hi5 := 1507)
      (by norm_num) (by norm_num) (Or.inr ⟨rfl, by decide⟩) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hall_757_2
      (by decide) (by norm_num) (by norm_num) hall_757_5

end Child2

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.main Child0.result Child1.result Child2.result
