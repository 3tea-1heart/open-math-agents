import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA_Helpers

private lemma two_mul_lt_pow_pred {A q : ℕ} (hA : 3 ≤ A) (hq : 3 ≤ q) :
    2 * q < A ^ (q - 1) := by
  induction q with
  | zero => omega
  | succ n ih =>
    by_cases hn : n < 3
    · have hn2 : n = 2 := by omega
      subst hn2
      have h9 : 9 ≤ A ^ 2 := by nlinarith
      simpa using (by omega : 2 * 3 < A ^ 2)
    · have hih := ih (by omega)
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ]
      nlinarith

private lemma dvd_pow_add_mul_sub_linear (B q d : ℤ) : ∀ t : ℕ,
    q ^ 2 ∣ (B + q * d) ^ (t + 1) - (B ^ (t + 1) + ((t + 1 : ℕ) : ℤ) * q * d * B ^ t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    push_cast
    ring
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (B + q * d) + ((n + 1 : ℕ) : ℤ) * d ^ 2 * B ^ n, ?_⟩
    push_cast at hc ⊢
    linear_combination (B + q * d) * hc

private lemma geom_sum_two_pow_odd (A B : ℤ) {q : ℕ} (hq : Odd q) :
    (A + B) * (∑ t ∈ Finset.range q, (-A) ^ t * B ^ (q - 1 - t)) = A ^ q + B ^ q := by
  have h1 := geom_sum₂_mul B (-A) q
  have hneg : (-A) ^ q = -(A ^ q) := hq.neg_pow A
  have hsum : ∑ t ∈ Finset.range q, (-A) ^ t * B ^ (q - 1 - t) =
      ∑ t ∈ Finset.range q, B ^ t * (-A) ^ (q - 1 - t) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < q := Finset.mem_range.mp ht
    rw [show q - 1 - (q - 1 - t) = t by omega, mul_comm]
  rw [hsum, show A + B = B - (-A) by ring, mul_comm, h1, hneg]
  ring

private lemma dvd_geom_sum_sq (B d : ℤ) {q : ℕ} (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    (q : ℤ) ^ 2 ∣
      (∑ t ∈ Finset.range q, (B + (q : ℤ) * d) ^ t * B ^ (q - 1 - t)) - (q : ℤ) * B ^ (q - 1) := by
  obtain ⟨q0, hq0⟩ := hq_odd
  have hterm : ∀ t ∈ Finset.range q,
      (q : ℤ) ^ 2 ∣ (B + (q : ℤ) * d) ^ t * B ^ (q - 1 - t) -
        (B ^ (q - 1) + (t : ℤ) * (q : ℤ) * d * B ^ (q - 2)) := by
    intro t ht
    have hlt : t < q := Finset.mem_range.mp ht
    cases t with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ m =>
      obtain ⟨c, hc⟩ := dvd_pow_add_mul_sub_linear B (q : ℤ) d m
      refine ⟨c * B ^ (q - 1 - (m + 1)), ?_⟩
      have he1 : m + 1 + (q - 1 - (m + 1)) = q - 1 := by omega
      have he2 : m + (q - 1 - (m + 1)) = q - 2 := by omega
      have hp1 : B ^ (m + 1) * B ^ (q - 1 - (m + 1)) = B ^ (q - 1) := by rw [← pow_add, he1]
      have hp2 : B ^ m * B ^ (q - 1 - (m + 1)) = B ^ (q - 2) := by rw [← pow_add, he2]
      calc (B + (q : ℤ) * d) ^ (m + 1) * B ^ (q - 1 - (m + 1)) -
            (B ^ (q - 1) + ((m + 1 : ℕ) : ℤ) * (q : ℤ) * d * B ^ (q - 2))
          = ((B + (q : ℤ) * d) ^ (m + 1) -
              (B ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * (q : ℤ) * d * B ^ m)) *
              B ^ (q - 1 - (m + 1)) := by
            linear_combination ((m + 1 : ℕ) : ℤ) * (q : ℤ) * d * hp2 + hp1
        _ = (q : ℤ) ^ 2 * (c * B ^ (q - 1 - (m + 1))) := by
            rw [hc]; ring
  have hsum_dvd : (q : ℤ) ^ 2 ∣
      ∑ t ∈ Finset.range q,
        ((B + (q : ℤ) * d) ^ t * B ^ (q - 1 - t) -
          (B ^ (q - 1) + (t : ℤ) * (q : ℤ) * d * B ^ (q - 2))) :=
    Finset.dvd_sum hterm
  have hsum_lin : ∑ t ∈ Finset.range q, (t : ℤ) = (q : ℤ) * (q0 : ℤ) := by
    have hnat : ∑ t ∈ Finset.range q, t = q * q0 := by
      rw [Finset.sum_range_id, hq0, show 2 * q0 + 1 - 1 = 2 * q0 by omega]
      rw [show (2 * q0 + 1) * (2 * q0) = 2 * ((2 * q0 + 1) * q0) by ring]
      exact Nat.mul_div_cancel_left _ (by decide)
    rw [← Nat.cast_sum, ← Nat.cast_mul, hnat]
  have hrewrite : ∑ t ∈ Finset.range q,
        ((B + (q : ℤ) * d) ^ t * B ^ (q - 1 - t) -
          (B ^ (q - 1) + (t : ℤ) * (q : ℤ) * d * B ^ (q - 2))) =
      ((∑ t ∈ Finset.range q, (B + (q : ℤ) * d) ^ t * B ^ (q - 1 - t)) - (q : ℤ) * B ^ (q - 1)) -
        (q : ℤ) ^ 2 * ((q0 : ℤ) * d * B ^ (q - 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hlin : ∑ t ∈ Finset.range q, (t : ℤ) * (q : ℤ) * d * B ^ (q - 2) =
        (∑ t ∈ Finset.range q, (t : ℤ)) * ((q : ℤ) * d * B ^ (q - 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hlin, hsum_lin]
    ring
  rw [hrewrite] at hsum_dvd
  have hadd := dvd_add hsum_dvd (dvd_mul_right ((q : ℤ) ^ 2) ((q0 : ℤ) * d * B ^ (q - 2)))
  simpa using hadd

private lemma no_pow_add_pow_eq_two_mul_prime_pow {r s j p m : ℕ}
    (hr_pos : 0 < r) (hrs : r < s) (hr_odd : Odd r) (hs_odd : Odd s) (hcop : r.Coprime s)
    (hj3 : 3 ≤ j) (hj_odd : Odd j) (hp_prime : p.Prime) :
    s ^ (2 * j) + r ^ (2 * j) ≠ 2 * p ^ m := by
  intro heq
  obtain ⟨q, hq_prime, hqj⟩ := Nat.exists_prime_and_dvd (by omega : j ≠ 1)
  have hq_odd : Odd q := by
    rcases Nat.even_or_odd q with hqe | hqo
    · obtain ⟨t, ht⟩ := hqe
      have h2j : 2 ∣ j := dvd_trans ⟨t, by omega⟩ hqj
      obtain ⟨u, hu⟩ := h2j
      obtain ⟨v, hv⟩ := hj_odd
      omega
    · exact hqo
  have hq3 : 3 ≤ q := by
    have h2 := hq_prime.two_le
    obtain ⟨t, ht⟩ := hq_odd
    omega
  obtain ⟨d, hd⟩ := hqj
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    rw [this, mul_zero] at hd
    omega
  set A : ℕ := s ^ (2 * d)
  set B : ℕ := r ^ (2 * d)
  have hs3 : 3 ≤ s := by
    obtain ⟨t1, ht1⟩ := hr_odd
    obtain ⟨t2, ht2⟩ := hs_odd
    omega
  have hA3 : 3 ≤ A := by
    calc 3 ≤ s := hs3
      _ = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB_pos : 0 < B := pow_pos hr_pos _
  have hBA : B < A := Nat.pow_lt_pow_left hrs (by omega)
  have hAB_cop : A.Coprime B := (hcop.symm.pow_left (2 * d)).pow_right (2 * d)
  have hAB_odd_sum : Even (A + B) := (hs_odd.pow).add_odd (hr_odd.pow)
  have hAqBq : A ^ q + B ^ q = 2 * p ^ m := by
    dsimp only [A, B]
    rw [← pow_mul, ← pow_mul, show 2 * d * q = 2 * j by rw [hd]; ring]
    exact heq
  set QZ : ℤ := ∑ t ∈ Finset.range q, (-(A : ℤ)) ^ t * (B : ℤ) ^ (q - 1 - t)
  have hfacZ : ((A : ℤ) + (B : ℤ)) * QZ = (A : ℤ) ^ q + (B : ℤ) ^ q :=
    geom_sum_two_pow_odd (A : ℤ) (B : ℤ) hq_odd
  have hQZ_pos : 0 < QZ := by
    have hABZ_pos : (0 : ℤ) < (A : ℤ) + (B : ℤ) := by positivity
    have hrhs_pos : (0 : ℤ) < (A : ℤ) ^ q + (B : ℤ) ^ q := by positivity
    nlinarith
  set Q : ℕ := QZ.toNat
  have hQ_cast : (Q : ℤ) = QZ := Int.toNat_of_nonneg hQZ_pos.le
  have hfacN : (A + B) * Q = A ^ q + B ^ q := by
    exact_mod_cast (by rw [hQ_cast]; push_cast; exact hfacZ :
      ((A + B : ℕ) : ℤ) * (Q : ℤ) = ((A ^ q + B ^ q : ℕ) : ℤ))
  have hQ_gt_q : q < Q := by
    have hpow := two_mul_lt_pow_pred hA3 hq3
    have h1 : q * (A + B) < A ^ q + B ^ q := by
      have h2 : A ^ q = A * A ^ (q - 1) := by
        rw [← pow_succ', show q - 1 + 1 = q by omega]
      have h3 : 2 * q * A < A * A ^ (q - 1) := by nlinarith
      have h4 : q * (A + B) < 2 * q * A := by nlinarith
      have h5 : 0 < B ^ q := pow_pos hB_pos q
      omega
    rw [← hfacN] at h1
    nlinarith
  obtain ⟨T, hT⟩ := hAB_odd_sum
  have hT_gt1 : 1 < T := by omega
  have hTQ : T * Q = p ^ m := by
    have h2 : 2 * (T * Q) = 2 * p ^ m := by
      calc 2 * (T * Q) = (T + T) * Q := by ring
        _ = (A + B) * Q := by rw [← hT]
        _ = A ^ q + B ^ q := hfacN
        _ = 2 * p ^ m := hAqBq
    omega
  have hpT : p ∣ T := by
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp_prime).mp ⟨Q, hTQ.symm⟩
    rcases e with _ | e'
    · rw [pow_zero] at he; omega
    · exact ⟨p ^ e', by rw [he, pow_succ']⟩
  have hpAB : p ∣ A + B := by
    rw [hT, show T + T = 2 * T by ring]
    exact dvd_mul_of_dvd_right hpT 2
  have hpQ : p ∣ Q := by
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp_prime).mp ⟨T, by rw [mul_comm]; exact hTQ.symm⟩
    rcases e with _ | e'
    · rw [pow_zero] at he; omega
    · exact ⟨p ^ e', by rw [he, pow_succ']⟩
  have hp_not_B : ¬ p ∣ B := by
    intro hpB
    have hpA : p ∣ A := by
      have hsub : p ∣ (A + B) - B := Nat.dvd_sub hpAB hpB
      simpa using hsub
    have hg := Nat.dvd_gcd hpA hpB
    rw [hAB_cop.gcd_eq_one] at hg
    exact hp_prime.ne_one (Nat.eq_one_of_dvd_one hg)
  have hQ_mod_p : (QZ : ZMod p) = (q : ZMod p) * (B : ZMod p) ^ (q - 1) := by
    dsimp only [QZ]
    push_cast
    have hAB_zero : ((A : ZMod p) + (B : ZMod p)) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (A + B) p).mpr hpAB
    have hnegA : -(A : ZMod p) = (B : ZMod p) := by
      linear_combination -hAB_zero
    calc ∑ t ∈ Finset.range q, (-(A : ZMod p)) ^ t * (B : ZMod p) ^ (q - 1 - t)
        = ∑ t ∈ Finset.range q, (B : ZMod p) ^ t * (B : ZMod p) ^ (q - 1 - t) := by
          refine Finset.sum_congr rfl fun t _ => ?_; rw [hnegA]
      _ = ∑ t ∈ Finset.range q, (B : ZMod p) ^ (q - 1) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hlt : t < q := Finset.mem_range.mp ht
          rw [← pow_add, show t + (q - 1 - t) = q - 1 by omega]
      _ = (q : ZMod p) * (B : ZMod p) ^ (q - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp_eq_q : p = q := by
    have hQ_zero : (QZ : ZMod p) = 0 := by
      rw [← hQ_cast]
      exact_mod_cast (ZMod.natCast_eq_zero_iff Q p).mpr hpQ
    rw [hQ_mod_p] at hQ_zero
    have hdvd_nat : p ∣ q * B ^ (q - 1) := by
      exact (ZMod.natCast_eq_zero_iff (q * B ^ (q - 1)) p).mp (by push_cast; exact hQ_zero)
    rcases hp_prime.dvd_mul.mp hdvd_nat with hpq | hpBq
    · exact (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    · exact absurd (hp_prime.dvd_of_dvd_pow hpBq) hp_not_B
  subst hp_eq_q
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp_prime).mp ⟨T, by rw [mul_comm]; exact hTQ.symm⟩
  have he_ge2 : 2 ≤ e := by
    by_contra hlt
    have hcases : e = 0 ∨ e = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [pow_zero] at he; omega
    · rw [pow_one] at he; omega
  have hp2Q : p ^ 2 ∣ Q := ⟨p ^ (e - 2), by
    rw [he, ← pow_add, show 2 + (e - 2) = e by omega]⟩
  obtain ⟨kAB, hkAB⟩ := hpAB
  have hnegAZ : -(A : ℤ) = (B : ℤ) + (p : ℤ) * (-(kAB : ℤ)) := by
    have hZ : (A : ℤ) + (B : ℤ) = (p : ℤ) * (kAB : ℤ) := by exact_mod_cast hkAB
    linarith
  have hQZ_rw : QZ = ∑ t ∈ Finset.range p, ((B : ℤ) + (p : ℤ) * (-(kAB : ℤ))) ^ t *
      (B : ℤ) ^ (p - 1 - t) := by
    dsimp only [QZ]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hnegAZ]
  have hp2_diff : (p : ℤ) ^ 2 ∣ QZ - (p : ℤ) * (B : ℤ) ^ (p - 1) := by
    rw [hQZ_rw]
    exact dvd_geom_sum_sq (B : ℤ) (-(kAB : ℤ)) hq_odd hq3
  have hp2_QZ : (p : ℤ) ^ 2 ∣ QZ := by
    rw [← hQ_cast]
    exact_mod_cast hp2Q
  have hp2_pB : (p : ℤ) ^ 2 ∣ (p : ℤ) * (B : ℤ) ^ (p - 1) := by
    have hsub := dvd_sub hp2_QZ hp2_diff
    simpa using hsub
  have hp2_pB_nat : p ^ 2 ∣ p * B ^ (p - 1) := by
    exact_mod_cast hp2_pB
  have hp_Bpow : p ∣ B ^ (p - 1) := by
    obtain ⟨c, hc⟩ := hp2_pB_nat
    exact ⟨c, Nat.eq_of_mul_eq_mul_left hp_prime.pos (by linarith [show p ^ 2 * c = p * (p * c) by ring])⟩
  exact hp_not_B (hp_prime.dvd_of_dvd_pow hp_Bpow)

end OMA_Helpers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1.H2 := by
  intro _a _b _i j p k _M _N r s _u _v _e _x _y
    _ha _hb _hi _hi_odd hj3 hj_odd _hk _hab _ha_ev _hb_odd _hna _hnb
    _hp2 hp_prime _hp4 _hij _hN_pos _hNM _hMN_cop
    hr_pos hrs_lt hro hso hrs_cop _hrs_mul _hr_eq _hs_eq h2pl
    _hu_pos _hv_pos _huv_mul _huv_cases _he _hxy_cop _hxy_sq _heqG
  exact OMA_Helpers.no_pow_add_pow_eq_two_mul_prime_pow hr_pos hrs_lt hro hso hrs_cop
    hj3 hj_odd hp_prime h2pl.symm
