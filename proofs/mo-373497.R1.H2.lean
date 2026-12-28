import OMAReductions.R_mo_373497_R1

private lemma R1H2_sq {a m p q t : ℕ} (hm : 1 < m) (hlt : a < m.minFac) (hp : p.Prime) (hq : q.Prime)
    (hn : a * m + 1 = p * p * t * q) (hdvd : m ∣ (p - 1) * (q - 1)) : False := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hm' : m < p * q := (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd).trans_lt
    (Nat.mul_lt_mul'' (by omega) (by omega))
  have hpa : p ≤ a := by
    by_contra h
    have : (a + 1) * (m + 1) ≤ p * (p * q) := Nat.mul_le_mul (by omega) hm'
    have := Nat.le_mul_of_pos_right (p * (p * q)) ht
    nlinarith
  have hmq := (Nat.coprime_of_lt_minFac (by omega) (show p - 1 < m.minFac by omega)).dvd_of_dvd_mul_left hdvd
  have := Nat.le_of_dvd (by omega) hmq
  have : p * p * t * (m + 1) ≤ p * p * t * q := Nat.mul_le_mul_left _ (by omega)
  have : p * p * t ≤ a := by nlinarith
  have := Nat.minFac_le (show 0 < m by omega)
  have h := ((Nat.modEq_iff_dvd' hq.one_le).mpr hmq).mul_left (p * p * t)
  rw [mul_one, ← hn, Nat.ModEq, Nat.mod_eq_of_lt (show p * p * t < m by omega), Nat.mul_add_mod',
    Nat.mod_eq_of_lt hm] at h
  simp at h
  omega

theorem OMA.solution : OMA.R_mo_373497_R1.H2 :=
  by
  intro a m _ hm hlt hdvd _ hcard
  obtain ⟨p, q, hpq, h : (a * m + 1).primeFactors = _⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hp, hq⟩ : p.Prime ∧ q.Prime := by
    simpa [h] using fun r => @Nat.prime_of_mem_primeFactors (a * m + 1) r
  obtain ⟨t, ht⟩ := Nat.prod_primeFactors_dvd (a * m + 1)
  simp only [Nat.totient_eq_div_primeFactors_mul, h, Finset.prod_pair hpq] at ht hdvd
  have hcop : m.Coprime (p * q * t) := by simp [← ht]
  rw [ht, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)] at hdvd
  replace hdvd := hcop.coprime_mul_left_right.dvd_of_dvd_mul_left hdvd
  by_cases ht1 : t = 1
  · rw [ht1, mul_one] at ht
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hp.one_le
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hq.one_le
    simp only [Nat.add_sub_cancel] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hka : k < a := by nlinarith
    have hP := Nat.minFac_prime hm.ne'
    have hs : m ∣ u + v := (Nat.dvd_add_right (dvd_mul_right m k)).mp ⟨a, by linarith⟩
    have hsP := (Nat.minFac_dvd m).trans hs
    have hu : m.minFac ∣ u := (hP.dvd_mul.mp (hk ▸ (Nat.minFac_dvd m).mul_right k)).elim id
      fun h => (Nat.dvd_add_left h).mp hsP
    have hv := (Nat.dvd_add_right hu).mp hsP
    have hc := (Nat.coprime_of_lt_minFac hk0 (hka.trans hlt)).coprime_dvd_left (Nat.minFac_dvd m)
    have := Nat.le_of_dvd (by omega)
      ((hc.mul_left hc).dvd_of_dvd_mul_right (hk ▸ mul_dvd_mul hu hv))
    have := Nat.le_of_dvd (by omega) hu
    have := Nat.le_of_dvd (by omega) hv
    have := Nat.mul_le_mul_right m.minFac (Nat.le_of_dvd (by omega) hs)
    have := Nat.mul_le_mul_left m (show k + 2 ≤ m.minFac by omega)
    nlinarith
  · obtain ⟨r, hr, s, rfl⟩ := Nat.exists_prime_and_dvd ht1
    have : r ∈ (a * m + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, ht ▸ (dvd_mul_right r s).mul_left _, by omega⟩
    simp [h] at this
    rcases this with rfl | rfl
    · exact R1H2_sq (t := s) hm hlt hp hq (by rw [ht]; ring) hdvd
    · exact R1H2_sq (t := s) hm hlt hq hp (by rw [ht]; ring) (by rwa [mul_comm])
