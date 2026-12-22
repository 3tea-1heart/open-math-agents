import OMAReductions.R_oeis_a090315_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a090315_R1_H2_R1.H1 := by
  intro p k hp hk hcard
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    simp only [Nat.divisors_one, Finset.card_singleton] at hcard
    exact hp.ne_one hcard.symm
  set q := k.minFac
  have hq : q.Prime := Nat.minFac_prime hk_ne1
  have hq_dvd : q ∣ k := Nat.minFac_dvd k
  set e := k.factorization q
  have he_pos : 1 ≤ e := hq.factorization_pos_of_dvd hk.ne' hq_dvd
  have hpow_dvd : q ^ e ∣ k := Nat.ordProj_dvd k q
  set m := k / q ^ e
  have hmul : q ^ e * m = k := Nat.mul_div_cancel' hpow_dvd
  have hnot_dvd : ¬ q ∣ m := by
    intro hd
    have hd_succ : q ^ (e + 1) ∣ k := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left (q ^ e) hd
    have hle : e + 1 ≤ e := (hq.pow_dvd_iff_le_factorization hk.ne').mp hd_succ
    omega
  have hcop : Nat.Coprime (q ^ e) m := (hq.coprime_iff_not_dvd.mpr hnot_dvd).pow_left e
  have hcard_mul : (Nat.divisors k).card = (e + 1) * (Nat.divisors m).card := by
    rw [← hmul, hcop.card_divisors_mul, Nat.divisors_prime_pow hq, Finset.card_map,
      Finset.card_range]
  rw [hcard] at hcard_mul
  have hdvd_p : e + 1 ∣ p := ⟨(Nat.divisors m).card, hcard_mul⟩
  have he1_eq_p : e + 1 = p :=
    (hp.eq_one_or_self_of_dvd (e + 1) hdvd_p).resolve_left (by omega)
  have hm_card : (Nat.divisors m).card = 1 := by
    rw [he1_eq_p] at hcard_mul
    have hp_pos := hp.pos
    nlinarith
  have hm_ne0 : m ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact hk.ne' hmul.symm
  have hm_eq1 : m = 1 := by
    by_contra hne1
    have hsub : ({1, m} : Finset ℕ) ⊆ Nat.divisors m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr hm_ne0
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm_ne0⟩
    have h2 : 2 ≤ (Nat.divisors m).card := by
      have hpair : ({1, m} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hne1)
      rw [← hpair]
      exact Finset.card_le_card hsub
    omega
  refine ⟨q, hq, ?_⟩
  have he_eq : e = p - 1 := by omega
  rw [← hmul, hm_eq1, mul_one, he_eq]
