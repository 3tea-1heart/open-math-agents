import OMAReductions.R_arxiv_2511_19744_R1_H1_R3_H1_R1

-- Proof of arxiv-2511.19744.R1.H1.R3.H1.R1.H1
-- The odd integer m = 1265 = 5 * 11 * 23 is not divisible by 3, exceeds 300,
-- and satisfies 4 * m = 5060 = 4 * 1265 = 10 * 506 = 22 * 230, so
-- a^(4*m+1) = a in ZMod 1265 for all a by Fermat's little theorem and CRT.

private lemma pow_5061_eq_self_mod (p q : ℕ) (hp : p.Prime) (hq : (p - 1) * q = 5060)
    (a : ℤ) : a ^ 5061 ≡ a [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  by_cases ha : (a : ZMod p) = 0
  · simp [ha]
  · have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    have hexp : 5061 = (p - 1) * q + 1 := by omega
    rw [hexp, pow_add, pow_mul, hfermat, one_pow, one_mul, pow_one]

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1.H1 := by
  intro B hB
  refine ⟨1265, by omega, by decide, by decide, ?_⟩
  intro a
  have hcast : a = ((a.val : ℤ) : ZMod 1265) := by simp
  rw [hcast]
  have hmod : (a.val : ℤ) ^ (4 * 1265 + 1) ≡ (a.val : ℤ) [ZMOD (1265 : ℤ)] := by
    have h5 := pow_5061_eq_self_mod 5 1265 (by norm_num) (by norm_num) (a.val : ℤ)
    have h11 := pow_5061_eq_self_mod 11 506 (by norm_num) (by norm_num) (a.val : ℤ)
    have h23 := pow_5061_eq_self_mod 23 230 (by norm_num) (by norm_num) (a.val : ℤ)
    have h55 : (a.val : ℤ) ^ 5061 ≡ (a.val : ℤ) [ZMOD ((5 * 11 : ℕ) : ℤ)] := by
      have := Int.modEq_and_modEq_iff_modEq_mul (a := (a.val : ℤ) ^ 5061) (b := (a.val : ℤ))
        (m := (5 : ℤ)) (n := (11 : ℤ)) (by decide)
      exact this.mp ⟨h5, h11⟩
    have h1265 : (a.val : ℤ) ^ 5061 ≡ (a.val : ℤ) [ZMOD ((55 * 23 : ℕ) : ℤ)] := by
      have := Int.modEq_and_modEq_iff_modEq_mul (a := (a.val : ℤ) ^ 5061) (b := (a.val : ℤ))
        (m := (55 : ℤ)) (n := (23 : ℤ)) (by decide)
      exact this.mp ⟨h55, h23⟩
    simpa using h1265
  have hres : ((a.val : ℤ) : ZMod 1265) ^ (4 * 1265 + 1) = ((a.val : ℤ) : ZMod 1265) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ 1265).mpr hmod
    simpa using this
  simpa using hres
