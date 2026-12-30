import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1_H2_R1

private lemma iter_sq_mod (n r a : ℕ) :
    ((fun b : ℕ => b * b % n)^[r] a) % n = a ^ (2 ^ r) % n := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rw [Nat.mod_mod, Nat.mul_mod, ih]
    rw [← Nat.mul_mod, ← sq, ← pow_mul]
    congr 2

private lemma prime_dvd_congr_one {r k a p : ℕ}
    (hp : p.Prime)
    (hn : 1 < k * 2 ^ (r + 1) + 1)
    (hpow : (fun b : ℕ => b * b % (k * 2 ^ (r + 1) + 1))^[r] a = k * 2 ^ (r + 1) + 1 - 1)
    (hpdvd : p ∣ k * 2 ^ (r + 1) + 1) :
    p % 2 ^ (r + 1) = 1 := by
  set F := 2 ^ (r + 1) with hF_def
  set n := k * F + 1 with hn_def
  have h2F : 2 ∣ F := dvd_pow_self 2 (Nat.succ_ne_zero r)
  have hp_ne_two : p ≠ 2 := by
    intro h2
    subst h2
    have h2n : 2 ∣ k * F + 1 := hpdvd
    have h2kF : 2 ∣ k * F := dvd_mul_of_dvd_right h2F k
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2kF).mp h2n
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hmod_n : a ^ (2 ^ r) % n = n - 1 := by
    have h1 := iter_sq_mod n r a
    rw [hpow] at h1
    rw [← h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hcong_n : (a ^ (2 ^ r) + 1) % n = 0 := by
    rw [Nat.add_mod, hmod_n, Nat.mod_eq_of_lt hn]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self]
  have hpdvd_add : p ∣ a ^ (2 ^ r) + 1 := by
    have hndvd : n ∣ a ^ (2 ^ r) + 1 := Nat.dvd_of_mod_eq_zero hcong_n
    exact dvd_trans hpdvd hndvd
  have hcast_zero : ((a ^ (2 ^ r) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hpdvd_add
  have hx_pow : ((a : ZMod p) ^ (2 ^ r)) = -1 := by
    push_cast at hcast_zero
    exact eq_neg_of_add_eq_zero_left hcast_zero
  have hx_pow2 : ((a : ZMod p) ^ F) = 1 := by
    rw [hF_def, pow_succ, pow_mul, hx_pow]
    norm_num
  have hneg1_ne_1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by
      have h1 : (1 : ZMod p) + 1 = 0 := by
        have := congr_arg (fun z : ZMod p => z + 1) h
        simpa [add_comm] using this.symm
      simpa [show (2 : ZMod p) = 1 + 1 by norm_num] using h1
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
    have hge : 2 ≤ p := hp.two_le
    exact hp_ne_two (le_antisymm hle hge)
  have hx_ne_zero : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hx_pow
    have h10 : (1 : ZMod p) = 0 := by
      have := congr_arg Neg.neg hx_pow
      simpa using this.symm
    exact one_ne_zero h10
  have hord : orderOf (a : ZMod p) = F := by
    have hdvd : orderOf (a : ZMod p) ∣ 2 ^ (r + 1) := by
      rw [← hF_def]
      exact orderOf_dvd_of_pow_eq_one hx_pow2
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hj_not_le : ¬ j ≤ r := by
      intro hle
      have h1 : orderOf (a : ZMod p) ∣ 2 ^ r := by
        rw [hj_eq]
        exact pow_dvd_pow 2 hle
      have h2 : (a : ZMod p) ^ (2 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
      rw [hx_pow] at h2
      exact hneg1_ne_1 h2
    have hj_eq_r1 : j = r + 1 := by omega
    rw [hj_eq, hj_eq_r1, hF_def]
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne_zero
  have hF_dvd : F ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  obtain ⟨u, hu⟩ := hF_dvd
  have hp_eq : p = u * F + 1 := by
    have hp_pos : 1 ≤ p := hp.one_le
    rw [mul_comm]
    omega
  rw [hp_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by
    rw [hF_def]
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega))

private lemma dvd_mod_eq_one {F n d : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p % F = 1)
    (hdvd : d ∣ n)
    (hd_pos : 0 < d)
    (hF_gt : 1 < F) :
    d % F = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · subst h1
      exact Nat.mod_eq_of_lt hF_gt
    · set q := d.minFac
      have hq : q.Prime := Nat.minFac_prime h1
      have hqd : q ∣ d := Nat.minFac_dvd d
      have hqn : q ∣ n := dvd_trans hqd hdvd
      have hq_mod : q % F = 1 := hprime q hq hqn
      set d' := d / q
      have hd_eq : q * d' = d := Nat.mul_div_cancel' hqd
      have hd'_pos : 0 < d' :=
        Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hd_eq
          exact (Nat.ne_of_gt hd_pos) hd_eq.symm
      have hd'_lt : d' < d := Nat.div_lt_self hd_pos hq.one_lt
      have hd'_dvd : d' ∣ n := dvd_trans ⟨q, by rw [mul_comm, hd_eq]⟩ hdvd
      have hd'_mod : d' % F = 1 := ih d' hd'_lt hd'_dvd hd'_pos
      rw [← hd_eq, Nat.mul_mod, hq_mod, hd'_mod, one_mul]
      exact Nat.mod_eq_of_lt hF_gt

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro r k a
  dsimp only
  intro hn hpow hdisc
  set F := 2 ^ (r + 1) with hF_def
  set n := k * F + 1 with hn_def
  have hF_gt : 1 < F := by
    rw [hF_def]
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hF_pos : 0 < F := by omega
  by_contra hnotp
  set p := n.minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  set d := n / p with hd_def
  have hmul : p * d = n := Nat.mul_div_cancel' hpdvd
  have hp_lt_n : p < n := by
    have hle : p ≤ n := Nat.minFac_le (by omega)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso; exact hnotp (heq ▸ hp)
    · exact hlt
  have hd_gt : 1 < d := by
    have : p * 1 < p * d := by rw [hmul, mul_one]; exact hp_lt_n
    exact (Nat.mul_lt_mul_left hp.pos).mp this
  have hprime_mod : ∀ q : ℕ, q.Prime → q ∣ n → q % F = 1 :=
    fun q hq hqd => prime_dvd_congr_one hq hn hpow hqd
  have hp_mod : p % F = 1 := hprime_mod p hp hpdvd
  have hd_mod : d % F = 1 := by
    have hd_dvd : d ∣ n := ⟨p, by rw [mul_comm, hmul]⟩
    exact dvd_mod_eq_one hprime_mod hd_dvd (by omega) hF_gt
  set u := p / F with hu_def
  set v := d / F with hv_def
  have hp_eq : p = u * F + 1 := by
    have := Nat.div_add_mod p F
    rw [hp_mod, mul_comm] at this
    exact this.symm
  have hd_eq : d = v * F + 1 := by
    have := Nat.div_add_mod d F
    rw [hd_mod, mul_comm] at this
    exact this.symm
  have hu_pos : 1 ≤ u :=
    Nat.one_le_iff_ne_zero.mpr fun h0 => by
      rw [h0, zero_mul, zero_add] at hp_eq
      exact hp.ne_one hp_eq
  have hv_pos : 1 ≤ v :=
    Nat.one_le_iff_ne_zero.mpr fun h0 => by
      rw [h0, zero_mul, zero_add] at hd_eq
      omega
  have hk_eq : k = (u * v) * F + (u + v) := by
    have hmul' : (u * F + 1) * (v * F + 1) = k * F + 1 := by
      rw [← hp_eq, ← hd_eq, hmul]
    have hlin : ((u * v) * F + (u + v)) * F = k * F := by linarith
    exact Nat.eq_of_mul_eq_mul_right hF_pos hlin.symm
  set s := u + v with hs_def
  set t := u * v with ht_def
  set i := s / F with hi_def
  have hs_le : s ≤ t + 1 := by
    have hprod : 0 ≤ (u - 1) * (v - 1) := Nat.zero_le _
    zify [hu_pos, hv_pos] at hprod ⊢
    nlinarith
  have h4t_le : 4 * t ≤ s * s := by
    zify
    nlinarith [sq_nonneg ((u : ℤ) - v)]
  have hs_eq : s = k % F + i * F := by
    have hk_mod : k % F = s % F := by
      rw [hk_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    rw [hk_mod, hi_def, mul_comm (s / F) F, add_comm]
    exact (Nat.div_add_mod s F).symm
  have hk_div : k / F = t + i := by
    rw [hk_eq, mul_comm t F, Nat.mul_add_div hF_pos, ← hi_def]
  have ht_eq : t = k / F - i := by omega
  have hi_le : i ≤ (k / F + 1) / F := by
    have hiF : i * F ≤ k / F + 1 := by
      calc i * F ≤ s := by rw [mul_comm, hi_def]; exact Nat.mul_div_le s F
        _ ≤ t + 1 := hs_le
        _ ≤ (t + i) + 1 := Nat.add_le_add_right (Nat.le_add_right t i) 1
        _ = k / F + 1 := by rw [hk_div]
    exact (Nat.le_div_iff_mul_le hF_pos).mpr hiF
  have hsq_eq : s * s - 4 * t = (max u v - min u v) ^ 2 := by
    cases le_total u v with
    | inl h =>
      rw [min_eq_left h, max_eq_right h]
      zify [h4t_le, h]
      rw [hs_def, ht_def]
      push_cast
      ring
    | inr h =>
      rw [min_eq_right h, max_eq_left h]
      zify [h4t_le, h]
      rw [hs_def, ht_def]
      push_cast
      ring
  have hbad := hdisc i hi_le
  rw [← hs_eq, ← ht_eq] at hbad
  apply hbad hs_le h4t_le
  have hsqrt : ((max u v - min u v) ^ 2).sqrt = max u v - min u v := by
    rw [sq, Nat.sqrt_eq]
  rw [hsq_eq, hsqrt]
