import OMAReductions.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1

/- For the only possible prime 283, every common divisor of m = 2*283^a+1 and
   its hypothetical totient divides 850. The exponent class excludes these
   common factors. The totient product modulo 3 then gives a contradiction. -/

namespace A376337Small

private lemma no_common {a d : ℕ} (ha : a % 8 = 2) (hd : d ∣ 850)
    (hm : d ∣ 2*283^a+1) : d = 1 := by
  let i : Fin 10 := ⟨a%80/8, by omega⟩
  have he : a = 80*(a/80)+(8*i.val+2) := by dsimp [i]; omega
  have hpow : 283^a ≡ 283^(8*i.val+2) [MOD 850] := by
    have hh := Nat.ModEq.pow (a/80) (by decide : 283^80 ≡ 1 [MOD 850])
    rw [one_pow] at hh
    calc
      _ = (283^80)^(a/80) * 283^(8*i.val+2) := by rw [← pow_mul, ← pow_add, ← he]
      _ ≡ 1 * 283^(8*i.val+2) [MOD 850] := hh.mul_right _
      _ = _ := one_mul _
  have cop : ∀ j : Fin 10, Nat.Coprime 850 (2*283^(8*j.val+2)+1) := by decide +kernel
  exact ((cop i).coprime_dvd_left hd).eq_one_of_dvd
    ((((hpow.mul_left 2).add_right 1).dvd_iff hd).mp hm)

private lemma phi_obstruction {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m)
    (hc : ∀ d : ℕ, d ∣ m → d ∣ m.totient → d = 1) : m.totient % 3 ≠ 1 := by
  let s := m.primeFactors
  have hd : m / (∏ q ∈ s, q) = 1 := by
    apply hc
    · exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd m)
    · rw [Nat.totient_eq_div_primeFactors_mul m]
      exact dvd_mul_right _ _
  have h3m : 3 ∈ s := Nat.mem_primeFactors.mpr ⟨by decide,h3,hm⟩
  have hP : (∏ q ∈ s.erase 3, (q-1)) % 3 ≤ 1 := by
    apply Finset.prod_induction (fun q : ℕ => q-1) (fun n : ℕ => n%3 ≤ 1)
    · intro a b ha hb
      rw [Nat.mul_mod]
      exact (Nat.mod_le _ _).trans ((Nat.mul_le_mul ha hb).trans le_rfl)
    · decide
    · intro q hq
      obtain ⟨hq3,hqs⟩ := Finset.mem_erase.mp hq
      have hp := (Nat.mem_primeFactors.mp hqs).1
      have hn : ¬ 3 ∣ q := by
        intro h
        rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
      omega
  rw [Nat.totient_eq_div_primeFactors_mul m,hd,one_mul,
      ← Finset.prod_erase_mul s (fun q : ℕ => q-1) h3m]
  omega

end A376337Small

open A376337Small

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro p a hpmax hp hpmin ha ha8 hp64 _ _ hs
  have he : p = 283 := by
    have h1 : p ≠ 91 := by rintro rfl; exact (by decide +kernel : ¬ Nat.Prime 91) hp
    have h2 : p ≠ 155 := by rintro rfl; exact (by decide +kernel : ¬ Nat.Prime 155) hp
    have h3 : p ≠ 219 := by rintro rfl; exact (by decide +kernel : ¬ Nat.Prime 219) hp
    omega
  subst p
  let m := 2*283^a+1
  have ht : 283^(a-1)*282 + 2 = 2*m.totient := by
    have h : Nat.Coprime 2 (283^a) := (by decide : Nat.Coprime 2 283).pow_right a
    have ht := hs.2
    rw [Nat.totient_mul h, Nat.totient_two, one_mul, Nat.totient_prime_pow hp ha] at ht
    have hv : (↑(283^(a-1)*282 : ℕ) : ℚ) + 2 = 2*(m.totient : ℚ) := by
      change (↑(283^(a-1)*282 : ℕ) : ℚ) / 2 + 1 = (m.totient : ℚ) at ht
      linarith
    exact_mod_cast hv
  have h3 : 3 ∣ m := by
    have hh := Nat.ModEq.pow a (by decide : 283 ≡ 1 [MOD 3])
    rw [one_pow] at hh
    exact (((hh.mul_left 2).add_right 1).dvd_iff (dvd_refl 3)).mpr (by decide)
  have hc : ∀ d : ℕ, d ∣ m → d ∣ m.totient → d = 1 := by
    intro d hdm hdt
    apply no_common ha8 _ hdm
    have hu : 282*m + 850 = 1132*m.totient := by
      have hs : 283^a = 283^(a-1)*283 := by
        rw [← pow_succ, Nat.sub_add_cancel ha]
      dsimp [m] at *
      linear_combination 566*ht + 564*hs
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdm 282)).mpr
    rw [hu]
    exact dvd_mul_of_dvd_right hdt _
  apply phi_obstruction (m := m) (by unfold m; omega) h3 hc
  omega
