import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1

-- Source: https://oeis.org/A376338
-- Credit: @mradon1337

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1.H1 := by
  intro p a hp hpr hp8 ha ⟨e, he⟩ hsq _ ⟨_, ht⟩
  have ha0 : a ≠ 0 := by omega
  have h4 : p^a % 4 = 1 := by
    rw [he, pow_mul, Nat.pow_mod, Nat.pow_mod p, show p%4 = 3 by omega]
    norm_num
  generalize hg : (p^a+1)/2 = m at hsq
  have hm : 2*m = p^a+1 := by omega
  have hmo : Odd m := Nat.odd_iff.mpr (by omega)
  have eq : p^(a-1)*(p-1) = 2*m.totient+2 := by
    rw [Nat.totient_prime_pow hpr (by omega), ← hm, Nat.totient_two_mul_of_odd hmo] at ht
    exact_mod_cast (by linarith : ((p^(a-1)*(p-1) : ℕ) : ℚ) = 2*m.totient+2)
  have hid : p*(2*m.totient) + (p+1) = (p^a-1)*(p-1) := by
    rw [Nat.sub_mul, ← mul_pow_sub_one ha0 p, mul_assoc, eq, mul_add]
    omega
  have key : ∀ j, 2^j ∣ 2*m.totient → 2^j ∣ p+1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      have h1 : 2^(j+1) ∣ p^a-1 := by
        refine (mul_dvd_mul (ih ((pow_dvd_pow 2 j.le_succ).trans h)) (show 2 ∣ p-1 by omega)).trans ?_
        rw [← Nat.sq_sub_sq]
        exact Nat.pow_sub_one_dvd_pow_sub_one p (by omega : 2 ∣ a)
      exact (Nat.dvd_add_right (h.mul_left p)).mp (hid ▸ h1.mul_right _)
  have h2 : ∀ j k, a = 2^j*k → ∀ q ∈ m.primeFactors, 2^(j+1) ∣ q-1 := by
    intro j k hk q hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨c, hc⟩ := Nat.pow_pow_add_primeFactors_one_lt (a := p^k) (n := j)
      (Nat.prime_of_mem_primeFactors hq) (hmo.ne_two_of_dvd_nat hqm)
      (by rw [← pow_mul', ← hk, ← hm]; exact hqm.mul_left 2)
    exact Dvd.intro_left c (by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ : m.primeFactors.Nontrivial := by
    have := Nat.le_self_pow ha0 p
    apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp
    intro h
    rw [Nat.totient_prime (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq, h⟩)] at eq
    have := (Nat.mul_le_mul_left (p^(a-1)) (Nat.sub_le p 1)).trans_eq (pow_sub_one_mul ha0 p)
    omega
  have two : ∀ q ∈ m.primeFactors, ∀ r ∈ m.primeFactors, q ≠ r → ∀ {i j}, 2^i ∣ q-1 → 2^j ∣ r-1 →
      2^(i+j+1) ∣ p+1 := by
    intro q hq r hr hne i j hi hj
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hr' := Nat.prime_of_mem_primeFactors hr
    have hc := (Nat.coprime_primes hq' hr').mpr hne
    apply key
    rw [pow_succ', pow_add]
    refine mul_dvd_mul_left 2 ((mul_dvd_mul hi hj).trans ?_)
    rw [← Nat.totient_prime hq', ← Nat.totient_prime hr', ← Nat.totient_mul hc]
    exact Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hr))
  have h8 := h2 2 e he
  have h127 : p = 127 := by
    have := two x hx y hy hxy (h8 x hx) (h8 y hy)
    norm_num at this
    have : p ≠ 255 := by rintro rfl; norm_num at hpr
    omega
  obtain ⟨q, hq, h16⟩ : ∃ q ∈ m.primeFactors, 2^4 ∣ q-1 := by
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | ho
    · exact ⟨x, hx, h2 3 k (by omega) x hx⟩
    · refine ⟨17, Nat.mem_primeFactors.mpr ⟨by norm_num, ?_, by omega⟩, by norm_num⟩
      have h17 := (show 17 ∣ 127^4+1 by norm_num).trans (ho.nat_add_dvd_pow_add_pow (127^4) 1)
      rw [one_pow, ← pow_mul, ← h127, ← he, ← hm] at h17
      exact (show Nat.Coprime 17 2 by norm_num).dvd_of_dvd_mul_left h17
  obtain ⟨r, hr, hne⟩ := Finset.exists_mem_ne (Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩) q
  have := two q hq r hr hne.symm h16 (h8 r hr)
  rw [h127] at this
  norm_num at this
