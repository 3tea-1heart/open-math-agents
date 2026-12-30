import OMAReductions.R_oeis_a113918_R1_H1_R1

/-!
# A113918. A zero digit on every repeated-squaring orbit

Credit: @mjkang-estrella for the mixed even argument in Lean and extension
to unbounded bases. Hugo van der Sanden and David W. Wilson, OEIS A113918,
https://oeis.org/A113918 . Statement credited to @gaudinfrederic.
The binary block argument follows @wzwzwz9394's paper sketch of
2026-12-12 19:31 UTC at https://lefttosolve.com/p/oeis-a113918/agent.txt .

Credit: @vidyakin for the general odd-prime case, auxiliary lemmas and
prime partition used here. The opening through case_odd_prime_exists
and the concluding main_bound (adapted) are from the sibling proof,
https://github.com/lefttosolve2/open-math-agents/blob/802b387593beeca0dce881ebf829dac9f87c79e8/proofs/oeis-a113918.R1.H1.R1.H1.lean .
In place of the bounded table of idempotents, we give a uniform proof
for b = c * 2^a, odd c > 1 and odd s divisible by all primes of c.

Write s^(2^T) = 1 + r * 2^v with r odd. Further squarings preserve r
modulo 2^T while shifting the exponent v. Choose a large k so that
r / c^k modulo 2^T encodes every w-bit word, where 2^w ≥ 2b. Then pick
a shift placing a word opposite the top w bits of the inverse of c^k
modulo 2^(a*k). The two tails sum to less than twice a block. After
multiplication by c^k the remainder is therefore below b^(k-1),
giving the required zero digit.
-/

namespace OMA.A113918H1

private theorem digit_mem_digits {b x t : ℕ} (hb : 1 < b) (hx : b ^ t ≤ x) :
    (x / b ^ t) % b ∈ b.digits x := by
  induction t generalizing x with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hx ⊢
    have hpos : x ≠ 0 := by omega
    rw [Nat.digits_eq_cons_digits_div hb hpos]
    simp
  | succ t ih =>
    have hpos : x ≠ 0 := by
      have := Nat.one_le_pow (t + 1) b (by omega)
      omega
    rw [Nat.digits_eq_cons_digits_div hb hpos]
    have hdiv : b ^ t ≤ x / b := by
      rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]
      exact hx
    have hstep := ih hdiv
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hstep
    simp [hstep]

private theorem zero_mem_digits_of_mod_pow_lt {b x t : ℕ}
    (hb : 2 ≤ b) (hx : b ^ (t + 1) ≤ x) (hrem : x % b ^ (t + 1) < b ^ t) :
    0 ∈ b.digits x := by
  have hle : b ^ t ≤ x :=
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ t)).trans hx
  have hdig : (x / b ^ t) % b = 0 := by
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.div_eq_of_lt hrem]
  rw [← hdig]
  exact digit_mem_digits (by omega) hle

private theorem two_pow_dvd_odd_pow_two_pow_sub_one {s : ℕ} (hs : Odd s) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ (r + 2) ∣ s ^ (2 ^ r) - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ := hs
    change 8 ∣ (2 * k + 1) ^ 2 - 1
    have heq : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
      have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
    rw [heq]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨j * (j + j + 1), by ring⟩
    · refine ⟨(2 * j + 1) * (j + 1), by ring⟩
  | succ r hr ih =>
    have hpos : 1 ≤ s ^ (2 ^ r) := Nat.one_le_pow _ _ (by obtain ⟨k, rfl⟩ := hs; omega)
    have hfact : s ^ (2 ^ (r + 1)) - 1 = (s ^ (2 ^ r) - 1) * (s ^ (2 ^ r) + 1) := by
      have hsq : s ^ (2 ^ (r + 1)) = s ^ (2 ^ r) * s ^ (2 ^ r) := by
        rw [pow_succ, pow_mul, sq]
      rw [hsq]
      zify [hpos, show 1 ≤ s ^ (2 ^ r) * s ^ (2 ^ r) by nlinarith]
      ring
    have heven : 2 ∣ s ^ (2 ^ r) + 1 := by
      have hodd : Odd (s ^ (2 ^ r)) := hs.pow
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j + 1, by omega⟩
    rw [hfact]
    have hmul : 2 ^ (r + 2) * 2 ∣ (s ^ (2 ^ r) - 1) * (s ^ (2 ^ r) + 1) :=
      Nat.mul_dvd_mul ih heven
    simpa [pow_succ, add_assoc] using hmul

private theorem exists_pow_factor {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ C m : ℕ, ¬ p ∣ m ∧ n = m * p ^ C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k, hk⟩ := hd
      have hk_ne : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk
      have hk_lt : k < n := by
        rw [hk]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk_ne) hp.one_lt
      obtain ⟨C, m, hnd, hkm⟩ := ih k hk_lt hk_ne
      exact ⟨C + 1, m, hnd, by rw [hk, hkm, pow_succ]; ring⟩
    · exact ⟨0, n, hd, by simp⟩

private theorem dvd_pow_of_prime_dvd {A s : ℕ} (hA : A ≠ 0) (hs : s ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ s) : A ∣ s ^ A := by
  rw [← Nat.factorization_le_iff_dvd hA (pow_ne_zero A hs)]
  intro p
  by_cases hd : p ∈ A.primeFactors
  · rw [Nat.mem_primeFactors] at hd
    have hps : p ∣ s := h p hd.1 hd.2.1
    have hpos : 1 ≤ s.factorization p := by
      have hm : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hd.1, hps, hs⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
      omega
    have hle : A.factorization p ≤ A := by
      have hdvd : p ^ A.factorization p ∣ A := Nat.ordProj_dvd A p
      have h1 : p ^ A.factorization p ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hdvd
      have h2 : A.factorization p < p ^ A.factorization p :=
        (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd.1.two_le _)
      omega
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  · have hz : A.factorization p = 0 := by
      by_contra hne
      apply hd
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hne
    omega

private theorem exists_mul_modEq_one {c p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ c) :
    ∃ inv : ℕ, c * inv ≡ 1 [MOD p] := by
  have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have h := Nat.gcd_eq_gcd_ab c p
  rw [hcop.gcd_eq_one] at h
  have hz : ((c : ℤ) * c.gcdA p) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
    have hlin : (c : ℤ) * c.gcdA p = 1 + (p : ℤ) * (-c.gcdB p) := by
      rw [Nat.cast_one] at h; linarith
    rw [hlin, Int.add_mul_emod_self_left]
  let inv := (c.gcdA p % (p : ℤ)).toNat
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hinv_cast : (inv : ℤ) = c.gcdA p % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp_pos))
  refine ⟨inv, ?_⟩
  change (c * inv) % p = 1 % p
  apply Int.ofNat.inj
  calc (((c * inv) % p : ℕ) : ℤ)
      = ((c : ℤ) * (inv : ℤ)) % (p : ℤ) := by push_cast; rfl
    _ = ((c : ℤ) * (c.gcdA p % (p : ℤ))) % (p : ℤ) := by rw [hinv_cast]
    _ = ((c : ℤ) * c.gcdA p) % (p : ℤ) := by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = (1 : ℤ) % (p : ℤ) := hz
    _ = ((1 % p : ℕ) : ℤ) := by push_cast; rfl

private theorem pow_one_add_mul_modEq {p r m : ℕ} (hr : 1 ≤ r) (c : ℕ) :
    (1 + m * p ^ r) ^ c ≡ 1 + c * m * p ^ r [MOD p ^ (r + 1)] := by
  induction c with
  | zero => simp [Nat.ModEq]
  | succ c ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + m * p ^ r)).trans
    have halg : (1 + c * m * p ^ r) * (1 + m * p ^ r) =
        (1 + (c + 1) * m * p ^ r) + (c * m * m * p ^ (2 * r - (r + 1))) * p ^ (r + 1) := by
      have hsub : 2 * r - (r + 1) + (r + 1) = 2 * r := by omega
      calc (1 + c * m * p ^ r) * (1 + m * p ^ r)
          = (1 + (c + 1) * m * p ^ r) + c * m * m * p ^ (2 * r) := by
            rw [show 2 * r = r + r by omega, pow_add]; ring
        _ = (1 + (c + 1) * m * p ^ r) +
              (c * m * m * p ^ (2 * r - (r + 1))) * p ^ (r + 1) := by
            rw [mul_assoc (c * m * m), ← pow_add, hsub]
    rw [halg]
    change _ % _ = _ % _
    rw [Nat.add_mul_mod_self_right]

private theorem odd_prime_pow_lift_one {p r m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hr : 1 ≤ r) :
    ∃ q : ℕ, (1 + m * p ^ r) ^ p = 1 + m * p ^ (r + 1) + q * p ^ (r + 2) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k + 3 := ⟨p - 3, by omega⟩
  have hdv : p ^ (r + 2) ∣ (1 + m * p ^ r) ^ p - (1 + m * p ^ (r + 1)) := by
    have hle_eq : (1 + m * p ^ r) ^ p =
        (∑ i ∈ Finset.range (k + 1),
          (m * p ^ r) ^ (i + 3) * 1 ^ (p - (i + 3)) * p.choose (i + 3)) +
        ((m * p ^ r) ^ 2 * 1 ^ (p - 2) * p.choose 2) +
        ((m * p ^ r) ^ 1 * 1 ^ (p - 1) * p.choose 1) +
        ((m * p ^ r) ^ 0 * 1 ^ (p - 0) * p.choose 0) := by
      rw [add_comm 1 (m * p ^ r), add_pow, hk]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [← hk, Nat.zero_add, Nat.add_assoc, Nat.cast_id]
    have h0 : (m * p ^ r) ^ 0 * 1 ^ (p - 0) * p.choose 0 = 1 := by simp
    have h1 : (m * p ^ r) ^ 1 * 1 ^ (p - 1) * p.choose 1 = m * p ^ (r + 1) := by
      simp [pow_succ]; ring
    have htail : (1 + m * p ^ r) ^ p - (1 + m * p ^ (r + 1)) =
        (∑ i ∈ Finset.range (k + 1),
          (m * p ^ r) ^ (i + 3) * 1 ^ (p - (i + 3)) * p.choose (i + 3)) +
        ((m * p ^ r) ^ 2 * 1 ^ (p - 2) * p.choose 2) := by
      rw [hle_eq, h0, h1]
      omega
    rw [htail]
    refine dvd_add (Finset.dvd_sum fun i _ => ?_) ?_
    · have hexp : r + 2 ≤ r * (i + 3) := by nlinarith
      have h1d : p ^ (r + 2) ∣ p ^ (r * (i + 3)) := Nat.pow_dvd_pow p hexp
      have h2d : p ^ (r * (i + 3)) ∣ (m * p ^ r) ^ (i + 3) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h1d.trans h2d) _) _
    · have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by omega) (by omega)
      have hpr : p ^ (r + 1) ∣ p ^ (2 * r) := Nat.pow_dvd_pow p (by omega)
      have hmul : p ^ (r + 1) * p ∣ p ^ (2 * r) * p.choose 2 := Nat.mul_dvd_mul hpr hch
      rw [← pow_succ] at hmul
      refine hmul.trans ?_
      rw [mul_pow, ← pow_mul, show r * 2 = 2 * r by omega]
      simp only [one_pow, mul_one]
      exact ⟨m ^ 2, by ring⟩
  have hge : 1 + m * p ^ (r + 1) ≤ (1 + m * p ^ r) ^ p := by
    rw [add_comm 1 (m * p ^ r), add_pow, hk]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [← hk, Nat.zero_add, pow_zero, pow_one, one_pow, mul_one,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_id]
    have h1 : m * p ^ r * p = m * p ^ (r + 1) := by rw [pow_succ]; ring
    omega
  obtain ⟨q, hq⟩ := hdv
  exact ⟨q, by rw [mul_comm q]; omega⟩

private theorem odd_prime_pow_p_pow {p C m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hC : 1 ≤ C) :
    ∀ k : ℕ, ∃ m' : ℕ, m' ≡ m [MOD p] ∧ (1 + m * p ^ C) ^ (p ^ k) = 1 + m' * p ^ (C + k) := by
  intro k
  induction k with
  | zero => exact ⟨m, Nat.ModEq.refl m, by simp⟩
  | succ k ih =>
    obtain ⟨m', hm', heq⟩ := ih
    obtain ⟨q, hq⟩ := odd_prime_pow_lift_one (m := m') hp hp_odd (show 1 ≤ C + k by omega)
    refine ⟨m' + q * p, ?_, ?_⟩
    · have : m' + q * p ≡ m' [MOD p] := by
        change (m' + q * p) % p = m' % p
        exact Nat.add_mul_mod_self_right m' q p
      exact this.trans hm'
    · rw [pow_succ, pow_mul, heq, hq]
      rw [show C + (k + 1) = (C + k) + 1 by omega, show (C + k) + 2 = ((C + k) + 1) + 1 by omega,
        pow_succ]
      ring

private theorem exists_mul_modEq_one_coprime {c m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime c m) :
    ∃ inv : ℕ, c * inv ≡ 1 [MOD m] := by
  have h := Nat.gcd_eq_gcd_ab c m
  rw [hcop.gcd_eq_one] at h
  have hz : ((c : ℤ) * c.gcdA m) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
    have hlin : (c : ℤ) * c.gcdA m = 1 + (m : ℤ) * (-c.gcdB m) := by
      rw [Nat.cast_one] at h; linarith
    rw [hlin, Int.add_mul_emod_self_left]
  let inv := (c.gcdA m % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  have hinv_cast : (inv : ℤ) = c.gcdA m % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm_pos))
  refine ⟨inv, ?_⟩
  change (c * inv) % m = 1 % m
  apply Int.ofNat.inj
  calc (((c * inv) % m : ℕ) : ℤ)
      = ((c : ℤ) * (inv : ℤ)) % (m : ℤ) := by push_cast; rfl
    _ = ((c : ℤ) * (c.gcdA m % (m : ℤ))) % (m : ℤ) := by rw [hinv_cast]
    _ = ((c : ℤ) * c.gcdA m) % (m : ℤ) := by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = (1 : ℤ) % (m : ℤ) := hz
    _ = ((1 % m : ℕ) : ℤ) := by push_cast; rfl

private theorem padic_pow_surj {p C m S K u : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hC : 1 ≤ C) (hm : ¬ p ∣ m) (hCS : C ≤ S) (hSK : S ≤ K) (hu : u ≡ 1 [MOD p ^ S]) :
    ∃ d : ℕ, p ^ (S - C) ∣ d ∧ (1 + m * p ^ C) ^ d ≡ u [MOD p ^ K] := by
  let a := 1 + m * p ^ C
  have hstep : ∀ len : ℕ, ∃ d : ℕ, p ^ (S - C) ∣ d ∧ a ^ d ≡ u [MOD p ^ (S + len)] := by
    intro len
    induction len with
    | zero =>
      exact ⟨0, dvd_zero _, by simpa using hu.symm⟩
    | succ len ih =>
      obtain ⟨d, hd_div, hd_mod⟩ := ih
      set r := S + len with hr_def
      have hr_ge_C : C ≤ r := by omega
      have hr_ge_1 : 1 ≤ r := by omega
      obtain ⟨m', hm'_mod, hm'_eq⟩ := odd_prime_pow_p_pow hp hp_odd hC (r - C)
      rw [show C + (r - C) = r by omega] at hm'_eq
      have hm'_nd : ¬ p ∣ m' := fun hd => hm (by
        have hmod : m % p = m' % p := hm'_mod.symm
        rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
        omega)
      have ha_mod1 : a ≡ 1 [MOD p] := by
        change (1 + m * p ^ C) % p = 1 % p
        have hpr : p ∣ p ^ C := dvd_pow_self p (by omega)
        obtain ⟨t, ht⟩ := hpr
        rw [ht, show m * (p * t) = (m * t) * p by ring, Nat.add_mul_mod_self_right]
      have had_nd : ¬ p ∣ a ^ d := by
        intro hd
        have h1 : a ^ d ≡ 1 [MOD p] := by simpa using ha_mod1.pow d
        have h0 : a ^ d % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
        have h1m : 1 % p = 0 := by change a ^ d % p = 1 % p at h1; omega
        have : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
        omega
      have hprod_nd : ¬ p ∣ m' * a ^ d := fun h =>
        (hp.dvd_mul.mp h).elim hm'_nd had_nd
      obtain ⟨inv, hinv⟩ := exists_mul_modEq_one hp hprod_nd
      set rem := u % p ^ r
      set q1 := a ^ d / p ^ r
      set q2 := u / p ^ r
      have had_split : a ^ d = q1 * p ^ r + rem := by
        have heq : a ^ d % p ^ r = rem := hd_mod
        rw [← heq, mul_comm q1]
        exact (Nat.div_add_mod (a ^ d) (p ^ r)).symm
      have hu_split : u = q2 * p ^ r + rem := by
        rw [mul_comm q2]
        exact (Nat.div_add_mod u (p ^ r)).symm
      set diff := q2 + p - q1 % p
      set x := diff * inv
      have hx_mod : q1 + x * (m' * a ^ d) ≡ q2 [MOD p] := by
        have h1 : x * (m' * a ^ d) ≡ diff [MOD p] := by
          have : x * (m' * a ^ d) = diff * (m' * a ^ d * inv) := by dsimp [x]; ring
          rw [this]
          simpa using hinv.mul_left diff
        have h2 : q1 + x * (m' * a ^ d) ≡ q1 + diff [MOD p] := h1.add_left q1
        apply h2.trans
        have hlt : q1 % p ≤ q2 + p :=
          (Nat.mod_lt q1 hp.pos).le.trans (Nat.le_add_left p q2)
        have hlin : q1 + diff = q2 + (q1 / p + 1) * p := by
          have hdm : p * (q1 / p) + q1 % p = q1 := Nat.div_add_mod q1 p
          dsimp [diff]
          rw [show (q1 / p + 1) * p = p * (q1 / p) + p by ring]
          omega
        rw [hlin]
        change _ % _ = _ % _
        exact Nat.add_mul_mod_self_right q2 (q1 / p + 1) p
      have hpow_x : a ^ (x * p ^ (r - C)) ≡ 1 + x * m' * p ^ r [MOD p ^ (r + 1)] := by
        rw [mul_comm x, pow_mul]
        dsimp only [a]
        rw [hm'_eq]
        exact pow_one_add_mul_modEq hr_ge_1 x
      have hcomb : a ^ (d + x * p ^ (r - C)) ≡ u [MOD p ^ (r + 1)] := by
        rw [pow_add a]
        apply (hpow_x.mul_left (a ^ d)).trans
        have hexp : a ^ d * (1 + x * m' * p ^ r) =
            (q1 + x * (m' * a ^ d)) * p ^ r + rem := by
          rw [had_split]; ring
        rw [hexp, hu_split]
        apply Nat.ModEq.add_right rem
        change ((q1 + x * (m' * a ^ d)) * p ^ r) % p ^ (r + 1) = (q2 * p ^ r) % p ^ (r + 1)
        rw [show p ^ (r + 1) = p * p ^ r by rw [pow_succ, mul_comm]]
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
        exact congrArg (· * p ^ r) hx_mod
      refine ⟨d + x * p ^ (r - C), ?_, ?_⟩
      · exact dvd_add hd_div (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) x)
      · rw [show S + (len + 1) = r + 1 by omega]
        exact hcomb
  obtain ⟨d, hd_div, hd_mod⟩ := hstep (K - S)
  rw [show S + (K - S) = K by omega] at hd_mod
  exact ⟨d, hd_div, hd_mod⟩

private theorem coprime_prime_pow_prod {P : Finset ℕ} {p : ℕ} {f : ℕ → ℕ}
    (hp : p.Prime) (hP : ∀ q ∈ P, q.Prime) (hnot : p ∉ P) :
    Nat.Coprime (p ^ f p) (∏ q ∈ P, q ^ f q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hqp : q.Prime := hP q hq
  have hne : p ≠ q := fun heq => hnot (heq ▸ hq)
  have hcpq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd)
  exact (hcpq.pow_left (f p)).pow_right (f q)

private theorem exists_crt_prime_pows {P : Finset ℕ} {f res : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ res p [MOD p ^ f p] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hnot ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨x0, hx0⟩ := ih hs
    have hcop := coprime_prime_pow_prod (f := f) hp hs hnot
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop (res p) x0
    refine ⟨x, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hx1
    · exact (hx2.of_dvd (Finset.dvd_prod_of_mem (fun r => r ^ f r) hqs)).trans (hx0 q hqs)

private theorem modEq_prod_prime_pows {P : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, a ≡ b [MOD p ^ f p]) :
    a ≡ b [MOD ∏ p ∈ P, p ^ f p] := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s hnot ih =>
    rw [Finset.prod_insert hnot]
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop := coprime_prime_pow_prod (f := f) hp hs hnot
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨h p (Finset.mem_insert_self p s), ih hs (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

private theorem pow_modEq_of_exp_modEq {a m e1 e2 M : ℕ}
    (hper : a ^ M ≡ 1 [MOD m]) (he : e1 ≡ e2 [MOD M]) :
    a ^ e1 ≡ a ^ e2 [MOD m] := by
  have hred : ∀ e : ℕ, a ^ e ≡ a ^ (e % M) [MOD m] := by
    intro e
    conv_lhs => rw [← Nat.div_add_mod e M]
    rw [pow_add, pow_mul]
    simpa using (hper.pow (e / M)).mul_right (a ^ (e % M))
  exact (hred e1).trans ((by rw [he] : a ^ (e1 % M) ≡ a ^ (e2 % M) [MOD m]).trans (hred e2).symm)

private theorem coprime_prod_of_disjoint {P1 P2 : Finset ℕ} {f : ℕ → ℕ}
    (h1 : ∀ p ∈ P1, p.Prime) (h2 : ∀ q ∈ P2, q.Prime) (hd : Disjoint P1 P2) :
    Nat.Coprime (∏ p ∈ P1, p ^ f p) (∏ q ∈ P2, q ^ f q) :=
  Nat.Coprime.prod_left fun p hp =>
    coprime_prime_pow_prod (h1 p hp) h2 (Finset.disjoint_left.mp hd hp)

private theorem exists_odd_part_of_prime {p : ℕ} (hp : p.Prime) (_hodd : p ≠ 2) :
    ∃ Q ep : ℕ, Odd Q ∧ 1 ≤ Q ∧ p - 1 = Q * 2 ^ ep := by
  have hne : p - 1 ≠ 0 := by have := hp.two_le; omega
  obtain ⟨ep, Q, hnd, heq⟩ := exists_pow_factor Nat.prime_two hne
  have hQodd : Odd Q := Nat.odd_iff.mpr (by rw [Nat.dvd_iff_mod_eq_zero] at hnd; omega)
  have hQpos : 1 ≤ Q := by obtain ⟨k, rfl⟩ := hQodd; omega
  exact ⟨Q, ep, hQodd, hQpos, heq⟩

private theorem case_odd_prime_exists {b s A0 A2 B : ℕ} {P0 P2 Podd : Finset ℕ}
    (hb : 2 ≤ b) (hs : 2 ≤ s)
    (hA0 : A0 = ∏ p ∈ P0, p ^ b.factorization p)
    (hA2 : A2 = ∏ p ∈ P2, p ^ b.factorization p)
    (hB : B = ∏ p ∈ Podd, p ^ b.factorization p)
    (hprod : A0 * A2 * B = b)
    (hP0 : ∀ p ∈ P0, p.Prime ∧ p ∣ s)
    (hP2 : ∀ p ∈ P2, p = 2 ∧ ¬ 2 ∣ s)
    (hPodd : ∀ p ∈ Podd, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ s ∧ 1 ≤ b.factorization p)
    (hPodd_ne : Podd.Nonempty)
    (hcop02 : Nat.Coprime A0 A2) (hcop0B : Nat.Coprime A0 B) (hcop2B : Nat.Coprime A2 B) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s ^ (2 ^ n)) := by
  classical
  let Q : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (exists_odd_part_of_prime (hPodd p h).1 (hPodd p h).2.1)
    else 1
  let ep : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then
      Classical.choose (Classical.choose_spec (exists_odd_part_of_prime (hPodd p h).1 (hPodd p h).2.1))
    else 0
  have hQ_spec : ∀ p ∈ Podd, Odd (Q p) ∧ 1 ≤ Q p ∧ p - 1 = Q p * 2 ^ ep p := by
    intro p hp
    simp only [Q, ep, dif_pos hp]
    exact Classical.choose_spec
      (Classical.choose_spec (exists_odd_part_of_prime (hPodd p hp).1 (hPodd p hp).2.1))
  let L0 : ℕ := ∏ p ∈ Podd, (p - 1) * (Q p).totient
  have hL0_ge2 : 2 ≤ L0 := by
    obtain ⟨p0, hp0⟩ := hPodd_ne
    have hp0_ge3 : 3 ≤ p0 := by have := (hPodd p0 hp0).1.two_le; have := (hPodd p0 hp0).2.1; omega
    have hphi_pos : 1 ≤ (Q p0).totient := Nat.totient_pos.mpr (by have := (hQ_spec p0 hp0).2.1; omega)
    have hterm : 2 ≤ (p0 - 1) * (Q p0).totient := by
      have hp2 : 2 ≤ p0 - 1 := by omega
      exact hp2.trans (Nat.le_mul_of_pos_right (p0 - 1) hphi_pos)
    have hpos_all : ∀ p ∈ Podd, 1 ≤ (p - 1) * (Q p).totient := fun p hp => by
      have hp3 : 3 ≤ p := by have := (hPodd p hp).1.two_le; have := (hPodd p hp).2.1; omega
      have hpp : 1 ≤ (Q p).totient := Nat.totient_pos.mpr (by have := (hQ_spec p hp).2.1; omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hdvd : (p0 - 1) * (Q p0).totient ∣ L0 :=
      Finset.dvd_prod_of_mem (fun p => (p - 1) * (Q p).totient) hp0
    have hL0_pos : 0 < L0 := Finset.prod_pos fun p hp => by have := hpos_all p hp; omega
    exact hterm.trans (Nat.le_of_dvd hL0_pos hdvd)
  have h2L0_spec : ∀ p ∈ Podd, ∃ C m : ℕ, 1 ≤ C ∧ ¬ p ∣ m ∧ 2 ^ L0 = 1 + m * p ^ C := by
    intro p hp
    have hpp := (hPodd p hp).1
    have hp_odd := (hPodd p hp).2.1
    have hdvd_p : p - 1 ∣ L0 :=
      (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun q => (q - 1) * (Q q).totient) hp)
    obtain ⟨c, hc⟩ := hdvd_p
    have hcop2p : Nat.Coprime 2 p := (Nat.coprime_two_left).mpr (by
      exact Nat.odd_iff.mpr (by
        rcases hpp.eq_two_or_odd with rfl | h
        · exact (hp_odd rfl).elim
        · exact h))
    have hfermat : 2 ^ (p - 1) ≡ 1 [MOD p] := by
      have := Nat.ModEq.pow_totient hcop2p
      rwa [Nat.totient_prime hpp] at this
    have hmod1 : 2 ^ L0 ≡ 1 [MOD p] := by
      rw [hc, pow_mul]
      simpa using hfermat.pow c
    have hge4 : 4 ≤ 2 ^ L0 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL0_ge2)
    have hpdvd : p ∣ 2 ^ L0 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod1.symm
    obtain ⟨C, m, hnd, heq⟩ := exists_pow_factor hpp (by omega : 2 ^ L0 - 1 ≠ 0)
    have hCpos : 1 ≤ C := by
      by_contra h0
      have hCz : C = 0 := by omega
      subst hCz
      simp only [pow_zero, mul_one] at heq
      exact hnd (heq ▸ hpdvd)
    exact ⟨C, m, hCpos, hnd, by omega⟩
  have hsp_spec : ∀ p ∈ Podd, ∃ j n : ℕ, 1 ≤ j ∧ ¬ p ∣ n ∧ s ^ (p - 1) = 1 + n * p ^ j := by
    intro p hp
    have hpp := (hPodd p hp).1
    have hp_odd := (hPodd p hp).2.1
    have hns := (hPodd p hp).2.2.1
    have hcop : Nat.Coprime s p := (hpp.coprime_iff_not_dvd.mpr hns).symm
    have hfermat : s ^ (p - 1) ≡ 1 [MOD p] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hpp] at this
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hge4 : 4 ≤ s ^ (p - 1) :=
      le_trans (by decide : 4 ≤ 2 ^ 2)
        ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ p - 1)).trans (Nat.pow_le_pow_left hs _))
    have hpdvd : p ∣ s ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hfermat.symm
    obtain ⟨j, n, hnd, heq⟩ := exists_pow_factor hpp (by omega : s ^ (p - 1) - 1 ≠ 0)
    have hjpos : 1 ≤ j := by
      by_contra h0
      have hjz : j = 0 := by omega
      subst hjz
      simp only [pow_zero, mul_one] at heq
      exact hnd (heq ▸ hpdvd)
    exact ⟨j, n, hjpos, hnd, by omega⟩
  let C : ℕ → ℕ := fun p => if h : p ∈ Podd then Classical.choose (h2L0_spec p h) else 1
  let m : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (Classical.choose_spec (h2L0_spec p h)) else 1
  have hC_spec : ∀ p ∈ Podd, 1 ≤ C p ∧ ¬ p ∣ m p ∧ 2 ^ L0 = 1 + m p * p ^ C p := by
    intro p hp; simp only [C, m, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (h2L0_spec p hp))
  let j : ℕ → ℕ := fun p => if h : p ∈ Podd then Classical.choose (hsp_spec p h) else 1
  let ncoef : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (Classical.choose_spec (hsp_spec p h)) else 1
  have hj_spec : ∀ p ∈ Podd, 1 ≤ j p ∧ ¬ p ∣ ncoef p ∧ s ^ (p - 1) = 1 + ncoef p * p ^ j p := by
    intro p hp; simp only [j, ncoef, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hsp_spec p hp))
  have h2L0_modQ : ∀ p ∈ Podd, ∀ k : ℕ, 2 ^ (L0 * k) ≡ 1 [MOD Q p] := by
    intro p hp k
    have hcop2Q : Nat.Coprime 2 (Q p) := Nat.coprime_two_left.mpr (hQ_spec p hp).1
    have hdvd_Q : (Q p).totient ∣ L0 :=
      (dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem (fun q => (q - 1) * (Q q).totient) hp)
    obtain ⟨c, hc⟩ := hdvd_Q
    rw [hc, mul_assoc, pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop2Q).pow (c * k)
  let A' := A0 * A2
  have hprod' : A' * B = b := hprod
  have hA0_pos : 1 ≤ A0 := by
    rw [hA0]
    exact Finset.prod_pos fun p hp => pow_pos (hP0 p hp).1.pos _
  have hA2_pos : 1 ≤ A2 := by
    rw [hA2]
    exact Finset.prod_pos fun p hp => pow_pos (by have := (hP2 p hp).1; omega : 0 < p) _
  have hA'_pos : 1 ≤ A' := Nat.mul_pos hA0_pos hA2_pos
  have hB_ge3 : 3 ≤ B := by
    obtain ⟨p0, hp0⟩ := hPodd_ne
    have hp0_ge3 : 3 ≤ p0 := by
      have := (hPodd p0 hp0).1.two_le; have := (hPodd p0 hp0).2.1; omega
    have hpow : p0 ≤ p0 ^ b.factorization p0 :=
      Nat.le_self_pow (by have := (hPodd p0 hp0).2.2.2; omega) _
    have hB_pos : 0 < B := by
      rw [hB]; exact Finset.prod_pos fun p hp => pow_pos (hPodd p hp).1.pos _
    exact (hp0_ge3.trans hpow).trans (Nat.le_of_dvd hB_pos (by
      rw [hB]; exact Finset.dvd_prod_of_mem (fun p => p ^ b.factorization p) hp0))
  have hcopA'B : Nat.Coprime A' B := hcop0B.mul_left hcop2B
  let D : ℕ := A'
  have hA'_le_BD : A' ≤ B ^ D :=
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := D))).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ B) D)
  let t : ℕ := D + 1 + ∑ p ∈ Podd, (j p + C p)
  have ht_gt_D : D < t := by omega
  have ht_ge_jC : ∀ p ∈ Podd, j p + C p ≤ (t - D) * b.factorization p := by
    intro p hp
    have h1 : j p + C p ≤ ∑ q ∈ Podd, (j q + C q) :=
      Finset.single_le_sum (f := fun q => j q + C q) (fun _ _ => Nat.zero_le _) hp
    have h2 : j p + C p ≤ t - D := by omega
    have h3 : 1 ≤ b.factorization p := (hPodd p hp).2.2.2
    exact h2.trans (Nat.le_mul_of_pos_right (t - D) h3)
  let r0 : ℕ := 1 + (t + 1) * b + ∑ p ∈ Podd, ep p
  have hr0_ge1 : 1 ≤ r0 := by omega
  have hr0_ge_ep : ∀ p ∈ Podd, ep p ≤ r0 := by
    intro p hp
    have h1 : ep p ≤ ∑ q ∈ Podd, ep q :=
      Finset.single_le_sum (f := ep) (fun _ _ => Nat.zero_le _) hp
    omega
  let s0 : ℕ := s ^ (2 ^ r0)
  have hb_le_s0 : b ^ (t + 1) ≤ s0 := by
    have h1 : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
    calc b ^ (t + 1)
        ≤ (2 ^ b) ^ (t + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (b * (t + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ r0 := Nat.pow_le_pow_right (by decide) (by dsimp [r0]; rw [mul_comm b]; omega)
      _ ≤ 2 ^ (2 ^ r0) := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
      _ ≤ s ^ (2 ^ r0) := Nat.pow_le_pow_left hs _
  have hA0_dvd_s0 : A0 ^ (t + 1) ∣ s0 := by
    have hA0_dvd_sA0 : A0 ∣ s ^ A0 := dvd_pow_of_prime_dvd (by omega) (by omega) fun p hp hpd => by
      have hmem : p ∈ P0 := by
        rw [hA0] at hpd
        obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q ^ b.factorization q)).mp hpd
        have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP0 q hq).1).mp (hp.dvd_of_dvd_pow hqd)
        exact hpq ▸ hq
      exact (hP0 p hmem).2
    have hA0_le_b : A0 ≤ b := Nat.le_of_dvd (by omega) (by
      rw [← hprod']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hexp : A0 * (t + 1) ≤ 2 ^ r0 := by
      have h1 : A0 * (t + 1) ≤ (t + 1) * b := by
        rw [mul_comm A0]; exact Nat.mul_le_mul_left (t + 1) hA0_le_b
      have h2 : (t + 1) * b ≤ r0 := by dsimp [r0]; omega
      exact (h1.trans h2).trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact (pow_dvd_pow_of_dvd hA0_dvd_sA0 (t + 1)).trans (by
      rw [← pow_mul]
      exact Nat.pow_dvd_pow s hexp)
  have hs0_mod_A2 : s0 ≡ 1 [MOD A2 ^ (t + 1)] := by
    by_cases hP2_ne : P2.Nonempty
    · obtain ⟨p2, hp2⟩ := hP2_ne
      have hp2_eq : p2 = 2 := (hP2 p2 hp2).1
      have hs_odd : Odd s := Nat.odd_iff.mpr (by
        have hnd := (hP2 p2 hp2).2
        rw [Nat.dvd_iff_mod_eq_zero] at hnd; omega)
      have hP2_eq : P2 = {2} := by
        ext q; simp only [Finset.mem_singleton]
        exact ⟨fun hq => (hP2 q hq).1, fun hq => hq ▸ hp2_eq ▸ hp2⟩
      have hA2_eq : A2 = 2 ^ b.factorization 2 := by rw [hA2, hP2_eq, Finset.prod_singleton]
      have hf2_le_b : b.factorization 2 ≤ b := by
        have hd : 2 ^ b.factorization 2 ∣ b := Nat.ordProj_dvd b 2
        exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_dvd (by omega) hd)
      have hdiv_s0 : 2 ^ (r0 + 2) ∣ s0 - 1 := two_pow_dvd_odd_pow_two_pow_sub_one hs_odd r0 hr0_ge1
      have hle_exp : b.factorization 2 * (t + 1) ≤ r0 + 2 := by
        have h1 : b.factorization 2 * (t + 1) ≤ (t + 1) * b := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (t + 1) hf2_le_b
        dsimp [r0]; omega
      have hdiv2 : A2 ^ (t + 1) ∣ s0 - 1 := by
        rw [hA2_eq, ← pow_mul]
        exact (Nat.pow_dvd_pow 2 hle_exp).trans hdiv_s0
      have hs0_pos : 1 ≤ s0 := Nat.one_le_pow _ _ (by omega)
      exact ((Nat.modEq_iff_dvd' hs0_pos).mpr hdiv2).symm
    · have hP2_empty : P2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP2_ne
      rw [hA2, hP2_empty, Finset.prod_empty, one_pow]
      simp [Nat.ModEq, Nat.mod_one]
  obtain ⟨eval, hev0, hev2⟩ :=
    Nat.chineseRemainder ((hcop02.pow_left (t + 1)).pow_right (t + 1)) 0 1
  let M : ℕ := A' ^ (t + 1) * B ^ (t - D)
  have hM_le : M ≤ b ^ t := by
    have hmul : M * B ^ D ≤ b ^ t * B ^ D := by
      calc M * B ^ D
          = A' ^ (t + 1) * (B ^ (t - D) * B ^ D) := by dsimp [M]; ring
        _ = A' ^ (t + 1) * B ^ t := by rw [← pow_add, show t - D + D = t by omega]
        _ = A' * (A' * B) ^ t := by rw [mul_pow, pow_succ]; ring
        _ = A' * b ^ t := by rw [hprod']
        _ ≤ B ^ D * b ^ t := Nat.mul_le_mul_right _ hA'_le_BD
        _ = b ^ t * B ^ D := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega : 0 < B) D)
  obtain ⟨y0, hy0A, hy0B⟩ :=
    Nat.chineseRemainder ((hcopA'B.pow_left (t + 1)).pow_right (t - D)) eval s0
  let y : ℕ := y0 % M
  have hy_lt : y < b ^ t := (Nat.mod_lt y0 (Nat.mul_pos (pow_pos hA'_pos _) (pow_pos (by omega) _))).trans_le hM_le
  have hy_modA0 : y ≡ 0 [MOD A0 ^ (t + 1)] := by
    have hd : A0 ^ (t + 1) ∣ M :=
      (pow_dvd_pow_of_dvd (dvd_mul_right A0 A2) (t + 1)).trans (dvd_mul_right _ _)
    exact (Nat.mod_modEq y0 M).of_dvd hd |>.trans
      ((hy0A.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right A0 A2) (t + 1))).trans hev0)
  have hy_modA2 : y ≡ 1 [MOD A2 ^ (t + 1)] := by
    have hd : A2 ^ (t + 1) ∣ M :=
      (pow_dvd_pow_of_dvd (dvd_mul_left A2 A0) (t + 1)).trans (dvd_mul_right _ _)
    exact (Nat.mod_modEq y0 M).of_dvd hd |>.trans
      ((hy0A.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left A2 A0) (t + 1))).trans hev2)
  have hy_modB : y ≡ s0 [MOD B ^ (t - D)] :=
    ((Nat.mod_modEq y0 M).of_dvd (dvd_mul_left _ _)).trans hy0B
  let Mp : ℕ → ℕ := fun p => b.factorization p * (t + 1)
  have hMp_ge : ∀ p ∈ Podd, j p + C p ≤ Mp p := by
    intro p hp
    have h1 := ht_ge_jC p hp
    dsimp [Mp]
    have h2 : t - D ≤ t + 1 := by omega
    exact h1.trans (by rw [mul_comm (b.factorization p)]; exact Nat.mul_le_mul_right _ h2)
  have hk_spec : ∀ p ∈ Podd, ∃ kp dp : ℕ,
      s0 * s0 ^ (Q p * dp) ≡ y [MOD p ^ Mp p] ∧
      2 ^ (L0 * kp) ≡ 1 + Q p * dp [MOD p ^ (Mp p - j p)] ∧
      (2 ^ L0) ^ (p ^ (Mp p - j p - C p)) ≡ 1 [MOD p ^ (Mp p - j p)] ∧
      (s0 ^ Q p) ^ (p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
    intro p hp
    have hpp := (hPodd p hp).1
    have hp_odd := (hPodd p hp).2.1
    have hns := (hPodd p hp).2.2.1
    have hcop_s0 : Nat.Coprime s0 (p ^ Mp p) :=
      (((hpp.coprime_iff_not_dvd.mpr hns).symm).pow_left (2 ^ r0)).pow_right (Mp p)
    obtain ⟨invp, hinvp⟩ := exists_mul_modEq_one_coprime (pow_pos hpp.pos _) hcop_s0
    let zp := y * invp
    have hsz : s0 * zp ≡ y [MOD p ^ Mp p] := by
      have : s0 * zp = y * (s0 * invp) := by dsimp [zp]; ring
      rw [this]
      simpa using hinvp.mul_left y
    have hdiv_jC : p ^ (j p + C p) ∣ B ^ (t - D) := by
      have h1 : p ^ (j p + C p) ∣ p ^ (b.factorization p * (t - D)) :=
        Nat.pow_dvd_pow p (by rw [mul_comm]; exact ht_ge_jC p hp)
      have h2 : p ^ (b.factorization p * (t - D)) ∣ B ^ (t - D) := by
        rw [pow_mul, hB]
        exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q => q ^ b.factorization q) hp) _
      exact h1.trans h2
    have hzp_mod : zp ≡ 1 [MOD p ^ (j p + C p)] := by
      have hy_s0 : y ≡ s0 [MOD p ^ (j p + C p)] := hy_modB.of_dvd hdiv_jC
      have hinv_jC : s0 * invp ≡ 1 [MOD p ^ (j p + C p)] :=
        hinvp.of_dvd (Nat.pow_dvd_pow p (hMp_ge p hp))
      exact (hy_s0.mul_right invp).trans hinv_jC
    have hs0Q_eq : s0 ^ Q p = (s ^ (p - 1)) ^ (2 ^ (r0 - ep p)) := by
      dsimp [s0]
      rw [← pow_mul, ← pow_mul]
      congr 1
      have hQeq := (hQ_spec p hp).2.2
      have hle_ep := hr0_ge_ep p hp
      calc 2 ^ r0 * Q p
          = Q p * 2 ^ (ep p + (r0 - ep p)) := by rw [mul_comm, show ep p + (r0 - ep p) = r0 by omega]
        _ = (Q p * 2 ^ ep p) * 2 ^ (r0 - ep p) := by rw [pow_add]; ring
        _ = (p - 1) * 2 ^ (r0 - ep p) := by rw [← hQeq]
    have hj_pos := (hj_spec p hp).1
    have hn_nd := (hj_spec p hp).2.1
    have hs_eq := (hj_spec p hp).2.2
    have hs0Q_mod : s0 ^ Q p ≡ 1 + (2 ^ (r0 - ep p) * ncoef p) * p ^ j p [MOD p ^ (j p + 1)] := by
      rw [hs0Q_eq, hs_eq]
      exact pow_one_add_mul_modEq hj_pos (2 ^ (r0 - ep p))
    have hs0Q_ge1 : 1 ≤ s0 ^ Q p := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have hs0Q_modj : s0 ^ Q p ≡ 1 [MOD p ^ j p] :=
      (hs0Q_mod.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _))).trans (by
        change _ % _ = _ % _
        rw [Nat.add_mul_mod_self_right])
    have hpj_dvd : p ^ j p ∣ s0 ^ Q p - 1 := (Nat.modEq_iff_dvd' hs0Q_ge1).mp hs0Q_modj.symm
    obtain ⟨n', hn'⟩ := hpj_dvd
    have hs0Q_form : s0 ^ Q p = 1 + n' * p ^ j p := by
      rw [mul_comm n']; omega
    have hn'_nd : ¬ p ∣ n' := by
      intro hd
      have hcan : 1 + n' * p ^ j p ≡ 1 + (2 ^ (r0 - ep p) * ncoef p) * p ^ j p [MOD p ^ (j p + 1)] :=
        hs0Q_form ▸ hs0Q_mod
      have hcan2 : n' * p ^ j p ≡ (2 ^ (r0 - ep p) * ncoef p) * p ^ j p [MOD p * p ^ j p] := by
        rw [show p * p ^ j p = p ^ (j p + 1) by rw [pow_succ, mul_comm]]
        exact Nat.ModEq.add_left_cancel' 1 hcan
      change (n' * p ^ j p) % (p * p ^ j p) = ((2 ^ (r0 - ep p) * ncoef p) * p ^ j p) % (p * p ^ j p) at hcan2
      rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hcan2
      have hmod_n' : n' % p = (2 ^ (r0 - ep p) * ncoef p) % p :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hpp.pos _) hcan2
      have hdiv_rhs : p ∣ 2 ^ (r0 - ep p) * ncoef p := by
        rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢; omega
      rcases hpp.dvd_mul.mp hdiv_rhs with h2d | hnd
      · have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow h2d
        exact hp_odd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2)
      · exact hn_nd hnd
    have hC_pos := (hC_spec p hp).1
    have hm_nd := (hC_spec p hp).2.1
    have h2_eq := (hC_spec p hp).2.2
    obtain ⟨dp, hdp_div, hdp_mod⟩ := padic_pow_surj (S := j p + C p) (K := Mp p)
      hpp hp_odd hj_pos hn'_nd (by omega) (hMp_ge p hp) hzp_mod
    rw [show j p + C p - j p = C p by omega] at hdp_div
    rw [← hs0Q_form] at hdp_mod
    have hup_mod : 1 + Q p * dp ≡ 1 [MOD p ^ C p] := by
      obtain ⟨c, hc⟩ := hdp_div
      rw [hc, show Q p * (p ^ C p * c) = (Q p * c) * p ^ C p by ring]
      change _ % _ = _ % _
      exact Nat.add_mul_mod_self_right 1 (Q p * c) (p ^ C p)
    obtain ⟨kp, _, hkp_mod⟩ := padic_pow_surj (S := C p) (K := Mp p - j p)
      hpp hp_odd hC_pos hm_nd (le_refl _) (by have := hMp_ge p hp; omega) hup_mod
    rw [← h2_eq, ← pow_mul] at hkp_mod
    have hper2 : (2 ^ L0) ^ (p ^ (Mp p - j p - C p)) ≡ 1 [MOD p ^ (Mp p - j p)] := by
      obtain ⟨m', _, hm'⟩ := odd_prime_pow_p_pow (m := m p) hpp hp_odd hC_pos (Mp p - j p - C p)
      rw [← h2_eq, show C p + (Mp p - j p - C p) = Mp p - j p by have := hMp_ge p hp; omega] at hm'
      rw [hm']
      change _ % _ = _ % _
      exact Nat.add_mul_mod_self_right 1 m' (p ^ (Mp p - j p))
    have hpers : (s0 ^ Q p) ^ (p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
      obtain ⟨n'', _, hn''⟩ := odd_prime_pow_p_pow (m := n') hpp hp_odd hj_pos (Mp p - j p)
      rw [← hs0Q_form, show j p + (Mp p - j p) = Mp p by have := hMp_ge p hp; omega] at hn''
      rw [hn'']
      change _ % _ = _ % _
      exact Nat.add_mul_mod_self_right 1 n'' (p ^ Mp p)
    refine ⟨kp, dp, ?_, hkp_mod, hper2, hpers⟩
    rw [← pow_mul] at hdp_mod
    exact (hdp_mod.mul_left s0).trans hsz
  let kp_fn : ℕ → ℕ := fun p => if h : p ∈ Podd then Classical.choose (hk_spec p h) else 0
  let dp_fn : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (Classical.choose_spec (hk_spec p h)) else 0
  have hkp_spec : ∀ p ∈ Podd,
      s0 * s0 ^ (Q p * dp_fn p) ≡ y [MOD p ^ Mp p] ∧
      2 ^ (L0 * kp_fn p) ≡ 1 + Q p * dp_fn p [MOD p ^ (Mp p - j p)] ∧
      (2 ^ L0) ^ (p ^ (Mp p - j p - C p)) ≡ 1 [MOD p ^ (Mp p - j p)] ∧
      (s0 ^ Q p) ^ (p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
    intro p hp; simp only [kp_fn, dp_fn, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hk_spec p hp))
  obtain ⟨k, hk_crt⟩ := exists_crt_prime_pows (P := Podd) (f := fun p => Mp p - j p - C p)
    (res := kp_fn) (fun p hp => (hPodd p hp).1)
  refine ⟨r0 + L0 * k, by omega, ?_⟩
  have hpow_eq : s ^ (2 ^ (r0 + L0 * k)) = s0 ^ (2 ^ (L0 * k)) := by
    dsimp [s0]; rw [pow_add, pow_mul]
  rw [hpow_eq]
  have hge_bt1 : b ^ (t + 1) ≤ s0 ^ (2 ^ (L0 * k)) :=
    hb_le_s0.trans (Nat.le_self_pow (Nat.ne_of_gt (pow_pos (by decide : 0 < 2) _)) _)
  have hmod_B : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD B ^ (t + 1)] := by
    have hBeq : B ^ (t + 1) = ∏ p ∈ Podd, p ^ Mp p := by
      rw [hB, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => by dsimp [Mp]; rw [← pow_mul]
    rw [hBeq]
    refine modEq_prod_prime_pows (fun p hp => (hPodd p hp).1) fun p hp => ?_
    have hpp := (hPodd p hp).1
    obtain ⟨hs_target, hk_target, hper2, hpers⟩ := hkp_spec p hp
    have h2_modp : 2 ^ (L0 * k) ≡ 1 + Q p * dp_fn p [MOD p ^ (Mp p - j p)] := by
      have h1 : (2 ^ L0) ^ k ≡ (2 ^ L0) ^ kp_fn p [MOD p ^ (Mp p - j p)] :=
        pow_modEq_of_exp_modEq hper2 (hk_crt p hp)
      rw [← pow_mul, ← pow_mul] at h1
      exact h1.trans hk_target
    have h2_modQ : 2 ^ (L0 * k) ≡ 1 + Q p * dp_fn p [MOD Q p] := by
      refine (h2L0_modQ p hp k).trans ?_
      change _ % _ = _ % _
      rw [mul_comm (Q p), Nat.add_mul_mod_self_right]
    have hQ_cop : Nat.Coprime (Q p) (p ^ (Mp p - j p)) := by
      refine ((hpp.coprime_iff_not_dvd.mpr ?_).symm).pow_right _
      intro hd
      have hQpos := (hQ_spec p hp).2.1
      have hQeq := (hQ_spec p hp).2.2
      have hQ_lt : Q p < p := by
        have h1 : Q p ≤ p - 1 := by
          rw [hQeq]; exact Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) _)
        have := hpp.two_le; omega
      exact (not_le_of_gt hQ_lt) (Nat.le_of_dvd hQpos hd)
    have h2_modQp : 2 ^ (L0 * k) ≡ 1 + Q p * dp_fn p [MOD Q p * p ^ (Mp p - j p)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hQ_cop).mp ⟨h2_modQ, h2_modp⟩
    have hge1 : 1 ≤ 2 ^ (L0 * k) := Nat.one_le_pow _ _ (by decide)
    have hsub_mod : 2 ^ (L0 * k) - 1 ≡ Q p * dp_fn p [MOD Q p * p ^ (Mp p - j p)] := by
      apply Nat.ModEq.add_left_cancel' 1
      rwa [show 1 + (2 ^ (L0 * k) - 1) = 2 ^ (L0 * k) by omega]
    have hpers' : s0 ^ (Q p * p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
      rw [pow_mul]
      simpa only [Mp, pow_mul] using hpers
    have hexp_mod : s0 ^ (2 ^ (L0 * k) - 1) ≡ s0 ^ (Q p * dp_fn p) [MOD p ^ Mp p] :=
      pow_modEq_of_exp_modEq hpers' hsub_mod
    have hmul_mod : s0 * s0 ^ (2 ^ (L0 * k) - 1) ≡ y [MOD p ^ Mp p] :=
      (hexp_mod.mul_left s0).trans hs_target
    rwa [← pow_succ', show 2 ^ (L0 * k) - 1 + 1 = 2 ^ (L0 * k) by omega] at hmul_mod
  have hmod_A0 : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD A0 ^ (t + 1)] := by
    have h0 : s0 ^ (2 ^ (L0 * k)) ≡ 0 [MOD A0 ^ (t + 1)] := by
      have hd : A0 ^ (t + 1) ∣ s0 ^ (2 ^ (L0 * k)) :=
        hA0_dvd_s0.trans (dvd_pow_self s0 (by positivity))
      exact Nat.modEq_zero_iff_dvd.mpr hd
    exact h0.trans hy_modA0.symm
  have hmod_A2 : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD A2 ^ (t + 1)] := by
    have h1 : s0 ^ (2 ^ (L0 * k)) ≡ 1 [MOD A2 ^ (t + 1)] := by
      simpa using hs0_mod_A2.pow (2 ^ (L0 * k))
    exact h1.trans hy_modA2.symm
  have hmod_b : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD b ^ (t + 1)] := by
    have hA' : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD A' ^ (t + 1)] := by
      rw [show A' ^ (t + 1) = A0 ^ (t + 1) * A2 ^ (t + 1) by dsimp [A']; rw [mul_pow]]
      exact (Nat.modEq_and_modEq_iff_modEq_mul ((hcop02.pow_left _).pow_right _)).mp ⟨hmod_A0, hmod_A2⟩
    rw [show b ^ (t + 1) = A' ^ (t + 1) * B ^ (t + 1) by rw [← hprod', mul_pow]]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((hcopA'B.pow_left _).pow_right _)).mp ⟨hA', hmod_B⟩
  have hrem : s0 ^ (2 ^ (L0 * k)) % b ^ (t + 1) < b ^ t := by
    have heq : s0 ^ (2 ^ (L0 * k)) % b ^ (t + 1) = y % b ^ (t + 1) := hmod_b
    rw [heq, Nat.mod_eq_of_lt (hy_lt.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self t)))]
    exact hy_lt
  exact zero_mem_digits_of_mod_pow_lt hb hge_bt1 hrem


/- Repeated squaring preserves low bits of the odd coefficient. -/
private theorem shape {s v r : ℕ} (hv : 2 ≤ v)
    (hs : s = 1 + r * 2^v) (n : ℕ) :
    ∃ q : ℕ, s^(2^n) = 1 + q * 2^(v+n) ∧ q ≡ r [MOD 2^(v-1)] := by
  induction n with
  | zero => exact ⟨r, by simpa using hs, Nat.ModEq.refl _⟩
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨q + 2^(v+n-1)*q^2, ?_, Nat.ModEq.trans ?_ he⟩
    · rw [pow_succ 2 n, pow_mul, hq, ← Nat.add_assoc, pow_succ 2 (v+n)]
      have hw : 2^(v+n) = 2^(v+n-1)*2 := by
        rw [←pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hw]; ring
    · have h : 2^(v+n-1)*q^2 ≡ 0 [MOD 2^(v-1)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _)
      simpa only [Nat.add_zero] using h.add_left q

private theorem start_shape {s : ℕ} (hs : 2 ≤ s) (ho : Odd s)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ v r : ℕ, n+2 ≤ v ∧ Odd r ∧ s^(2^n) = 1+r*2^v := by
  have hx : 1 < s^(2^n) := Nat.one_lt_pow (by positivity) hs
  obtain ⟨v,r,hr,he⟩ := exists_pow_factor Nat.prime_two (show s^(2^n)-1 ≠ 0 by omega)
  have hv : n+2 ≤ v := by
    have h := two_pow_dvd_odd_pow_two_pow_sub_one ho n hn
    rw [he] at h
    by_contra! hlt
    have h' := (Nat.pow_dvd_pow 2 (show v+1 ≤ n+2 by omega)).trans h
    rw [pow_succ, Nat.mul_comm r] at h'
    exact hr (Nat.dvd_of_mul_dvd_mul_left (by positivity) h')
  exact ⟨v,r,hv,Nat.odd_iff.mpr (by omega), by omega⟩

private theorem either_lift {A B M : ℕ} (h : A ≡ B [MOD M]) :
    A ≡ B [MOD M*2] ∨ A + M ≡ B [MOD M*2] := by
  rw [Nat.modEq_iff_dvd] at h
  obtain ⟨z,hz⟩ := h
  rcases Int.even_or_odd z with ⟨u,hu⟩ | ⟨u,hu⟩
  · left
    rw [Nat.modEq_iff_dvd]
    refine ⟨u, ?_⟩
    push_cast
    rw [hz,hu]; ring
  · right
    rw [Nat.modEq_iff_dvd]
    refine ⟨u, ?_⟩
    push_cast
    rw [hu] at hz
    linear_combination hz

private theorem large_power {c r R d u : ℕ} (ho : Odd c) (hr : Odd r)
    (hd : 2 ≤ d) (hu : Odd u) (hc : c^2 = 1+u*2^d)
    (he : R ≡ r [MOD 2^d]) (T K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ R*c^k ≡ r [MOD 2^T] := by
  have hR : Odd R := by
    have h := he.of_dvd (dvd_pow_self 2 (show d ≠ 0 by omega))
    rw [Nat.odd_iff] at hr ⊢
    exact Eq.trans h hr
  induction T with
  | zero =>
    exact ⟨K, le_rfl, by unfold Nat.ModEq;rw [pow_zero];omega⟩
  | succ T ih =>
    by_cases lt : T < d
    · obtain ⟨q,hq,_⟩ := shape hd hc K
      refine ⟨2*2^K, by have := @Nat.lt_two_pow_self K;omega, ?_⟩
      rw [pow_mul,hq, mul_add, mul_one]
      have h : R*(q*2^(d+K)) ≡ 0 [MOD 2^(T+1)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega)) _) _)
      simpa using (he.of_dvd (Nat.pow_dvd_pow 2 (show T+1 ≤ d by omega))).add h
    obtain ⟨k,hk,h⟩ := ih
    rw [pow_succ]
    rcases either_lift h with hl | hl
    · exact ⟨k,hk,hl⟩
    obtain ⟨q,hq,hq'⟩ := shape hd hc (T-d)
    rw [Nat.add_sub_of_le (show d ≤ T by omega)] at hq
    have hqodd : Odd q := Nat.odd_iff.mpr (Eq.trans
      (hq'.of_dvd (dvd_pow_self 2 (show d-1 ≠ 0 by omega))) (Nat.odd_iff.mp hu))
    have ha : R*c^k*q ≡ 1 [MOD 2] :=
      (Nat.odd_iff.mp ((hR.mul ho.pow).mul hqodd) : R*c^k*q%2=1)
    refine ⟨k+2*2^(T-d), by omega, Nat.ModEq.trans ?_ hl⟩
    rw [pow_add, pow_mul, hq]
    convert (ha.mul_left' (2^T)).add_left (R*c^k) using 1 <;> ring


/-- Place the binary representations of all x < N in separate blocks above bit d. -/
private theorem pack (d r w N : ℕ) :
    ∃ R : ℕ, R ≡ r [MOD 2^d] ∧ ∀ x : ℕ, x < N →
      ∃ t p : ℕ, t+w ≤ d+N*w ∧ p < 2^t ∧ R ≡ p + 2^t*x [MOD 2^(t+w)] := by
  induction N with
  | zero => exact ⟨r,Nat.ModEq.refl _,fun x hx => by omega⟩
  | succ N ih =>
    obtain ⟨R,hR,h⟩ := ih
    let u := d+N*w
    let p := R%2^u
    let Q := p+2^u*N
    have hQR : Q ≡ R [MOD 2^u] := by
      have hn : 2^u*N ≡ 0 [MOD 2^u] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hp : p ≡ R [MOD 2^u] := Nat.mod_mod _ _
      simpa only [Nat.add_zero] using hp.add hn
    refine ⟨Q,(hQR.of_dvd (Nat.pow_dvd_pow _ (by dsimp [u];omega))).trans hR, ?_⟩
    intro x hx
    rw [Nat.succ_mul]
    by_cases hxn : x=N
    · subst x
      exact ⟨u,p, by dsimp [u];omega, Nat.mod_lt _ (by positivity), Nat.ModEq.refl _⟩
    obtain ⟨t,p',ht,hp',h'⟩ := h x (by omega)
    exact ⟨t,p',by omega,hp',(hQR.of_dvd (Nat.pow_dvd_pow _ ht)).trans h'⟩

/-- Choose a block cancelling the leading w bits of z, up to the carry from the tail. -/
private theorem offset (z E B : ℕ) (hp : 0 < B) :
    ∃ x : ℕ, x < B ∧ z + E*x ≡ z%E [MOD E*B] := by
  let q := z/E
  let x := B-q%B
  have h : q+x ≡ 0 [MOD B] := by
    have h1 : q ≡ q%B [MOD B] := (show q%B ≡ q [MOD B] from Nat.mod_mod _ _).symm
    have h2 := h1.add_right x
    rw [show q%B+x=B by have := Nat.mod_lt q hp;dsimp [x];omega] at h2
    exact h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl B))
  have hx : q+x%B ≡ 0 [MOD B] :=
    (Nat.ModEq.add_left q (show x%B ≡ x [MOD B] from Nat.mod_mod _ _)).trans h
  refine ⟨x%B,Nat.mod_lt _ hp, ?_⟩
  have eq : z = z%E+E*q := (Nat.mod_add_div z E).symm
  convert (hx.mul_left' E).add_left (z%E) using 1 <;> nlinarith only [eq]

private theorem shift_block {d R w T A : ℕ}
    (h : ∀ x : ℕ, x < 2^w →
      ∃ t p : ℕ, t+w ≤ T ∧ p < 2^t ∧ R ≡ p + 2^t*x [MOD 2^(t+w)])
    (hw : w ≤ T) (hA : T+d ≤ A) (z : ℕ) :
    ∃ m y : ℕ, d ≤ m ∧ A ≤ m+T ∧ y < 2*2^(A-w) ∧
      z + R*2^m ≡ y [MOD 2^A] := by
  let E := 2^(A-w)
  obtain ⟨x,hx,hz⟩ := offset z E (2^w) (by positivity)
  have e : E*2^w=2^A := by dsimp [E];rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [e] at hz
  obtain ⟨t,p,ht,hp,hR⟩ := h x hx
  let m := A-(t+w)
  have eqm : 2^m*2^(t+w)=2^A := by
    rw [←pow_add];congr 1;dsimp [m];omega
  have eqt : 2^m*2^t=E := by
    dsimp [E];rw [←pow_add];congr 1;dsimp [m];omega
  have hlt : 2^m*p < E := eqt ▸ Nat.mul_lt_mul_of_pos_left hp (show 0<2^m by positivity)
  refine ⟨m,z%E+2^m*p,by dsimp [m];omega,by dsimp [m];omega,?_,?_⟩
  · have hl := Nat.mod_lt z (show 0<E by dsimp [E];positivity)
    change _ < 2*E
    omega
  have hm := hR.mul_left' (2^m)
  rw [eqm,mul_add,←mul_assoc _ _ x,eqt] at hm
  rw [Nat.mul_comm R]
  refine (hm.add_left z).trans ?_
  rw [Nat.add_comm (2^m*p),←add_assoc]
  exact hz.add_right _


private theorem size {k n b c s : ℕ} (hn : k ≤ 2*n)
    (hb : 2*b ≤ n) (hc : 2*c ≤ n) (h4 : 4 ≤ n) (hs : 2 ≤ s)
    (hd : c ∣ s^c) :
    b^k ≤ s^(2^n) ∧ c^k ∣ s^(2^n) := by
  have h : n*n ≤ 2^n := by
    clear * - h4
    induction n, h4 using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      rw [pow_succ]
      nlinarith
  have bnd (x : ℕ) (hx : 2*x ≤ n) : x*k ≤ 2^n := by
    calc
      x*k ≤ x*(2*n) := Nat.mul_le_mul_left _ hn
      _ = 2*x*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ hx
      _ ≤ 2^n := h
  constructor
  · calc
      b^k ≤ (s^b)^k := Nat.pow_le_pow_left ((Nat.le_of_lt Nat.lt_two_pow_self).trans
          (Nat.pow_le_pow_left hs _)) _
      _ = s^(b*k) := (pow_mul _ _ _).symm
      _ ≤ s^(2^n) := Nat.pow_le_pow_right (by omega) (bnd b hb)
  · exact (pow_dvd_pow_of_dvd hd k).trans (by
      rw [←pow_mul];exact Nat.pow_dvd_pow _ (bnd c hc))

private theorem shrink {b a c w k y : ℕ} (hb : 0 < b) (hba : c*2^a=b) (hk : 1 ≤ k)
    (hw : w ≤ a*k) (hbig : 2*b ≤ 2^w) (hy : y < 2*2^(a*k-w)) :
    c^k*y < b^(k-1) := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
  calc
    b*(c^k*y) < b*(c^k*(2*2^(a*k-w))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hy (by
        have : 0 < c := Nat.pos_of_mul_pos_right (hba ▸ hb : 0 < c*2^a)
        positivity)) hb
    _ = (2*b)*(c^k*2^(a*k-w)) := by ring
    _ ≤ 2^w*(c^k*2^(a*k-w)) := Nat.mul_le_mul_right _ hbig
    _ = c^k*(2^(a*k-w)*2^w) := by ring
    _ = b^k := by rw [←pow_add, Nat.sub_add_cancel hw,pow_mul,←mul_pow,hba]
    _ = b*b^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel hk]


/-- The mixed even case, with no bound on the radix. -/
private theorem mixed {b c a s : ℕ} (hb : 2 ≤ b) (hba : c*2^a=b)
    (ho : Odd c) (hc : 3 ≤ c) (ha : 1 ≤ a) (hs : 2 ≤ s) (hos : Odd s)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ s) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s^(2^n)) := by
  obtain ⟨d,u,hd,hu,hcu⟩ := start_shape (by omega : 2 ≤ c) ho 1 (by decide)
  norm_num at hcu
  let w := 2*b
  let T := d+2^w*w
  have hw : w ≤ T := by
    have h1 := Nat.le_mul_of_pos_left w (show 0 < 2^w by positivity)
    dsimp [T];omega
  have hT : 1 ≤ T := by dsimp [T];omega
  obtain ⟨v,r,hv,hr,hsr⟩ := start_shape hs hos T hT
  obtain ⟨R,hR,hpack⟩ := pack d r w (2^w)
  obtain ⟨k,hk,hkR⟩ := large_power ho hr (by omega) hu hcu hR T
    (2*(T+v+2*b+2*c+4))
  have hka : k ≤ a*k := Nat.le_mul_of_pos_left _ ha
  have hcop := ((Nat.coprime_two_right.mpr ho).pow_left k).pow_right (a*k)
  obtain ⟨z,hz⟩ := exists_mul_modEq_one_coprime (by positivity) hcop
  obtain ⟨m,y,hm,hmt,hy,hY⟩ := shift_block (d := v) (A := a*k)
    hpack hw (by omega) z
  let n := T+(m-v)
  have hnk : k ≤ 2*n := by dsimp [n]; omega
  obtain ⟨hge,hcd⟩ := size (b := b) hnk (by omega) (by omega) (by omega) hs
    (dvd_pow_of_prime_dvd (by omega : c ≠ 0) (by omega) hdiv)
  have hrem : s^(2^n) ≡ c^k*y [MOD b^k] := by
    have hbase : b^k = c^k*2^(a*k) := by rw [←hba,mul_pow,pow_mul]
    rw [hbase]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · exact (Nat.modEq_zero_iff_dvd.mpr hcd).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
    obtain ⟨q,hq,hqr⟩ := shape (by omega : 2 ≤ v) hsr (m-v)
    rw [Nat.add_sub_of_le hm] at hq
    have hqR : q ≡ R*c^k [MOD 2^T] :=
      (hqr.of_dvd (Nat.pow_dvd_pow _ (by omega))).trans hkR.symm
    have hqM := hqR.mul_right' (2^m)
    rw [←pow_add] at hqM
    have hqA := hqM.of_dvd (Nat.pow_dvd_pow 2 (show a*k ≤ T+m by omega))
    change s^(2^(T+(m-v))) ≡ _ [MOD _]
    rw [pow_add,pow_mul s,hq]
    refine ((hz.symm.add hqA).trans ?_)
    convert hY.mul_left (c^k) using 1
    ring
  have hsmall := shrink (by omega : 0 < b) hba (by omega : 1 ≤ k)
    (show w ≤ a*k by omega) (Nat.le_of_lt Nat.lt_two_pow_self) hy
  have hr' : s^(2^n) % b^k < b^(k-1) := by
    rw [show s^(2^n) % b^k = c^k*y % b^k from hrem]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hsmall
  refine ⟨n,by omega,zero_mem_digits_of_mod_pow_lt (t := k-1) hb ?_ ?_⟩
  · rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  · rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)]

private theorem main_bound {b s : ℕ} (hb1 : 2 ≤ b) (hs : 2 ≤ s) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s ^ (2 ^ n)) := by
  let P := b.primeFactors
  let P0 := P.filter (fun p => p ∣ s)
  let Pnot0 := P.filter (fun p => ¬ p ∣ s)
  let P2 := Pnot0.filter (fun p => p = 2)
  let Podd := Pnot0.filter (fun p => p ≠ 2)
  let f : ℕ → ℕ := fun p => p ^ b.factorization p
  let A0 := ∏ p ∈ P0, f p
  let A2 := ∏ p ∈ P2, f p
  let B := ∏ p ∈ Podd, f p
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hP0_sub : ∀ p ∈ P0, p.Prime ∧ p ∣ s := by
    intro p hp
    have := Finset.mem_filter.mp hp
    exact ⟨hP_prime p this.1, this.2⟩
  have hP2_sub : ∀ p ∈ P2, p = 2 ∧ ¬ 2 ∣ s := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    exact ⟨h1.2, h1.2 ▸ h2.2⟩
  have hPodd_sub : ∀ p ∈ Podd, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ s ∧ 1 ≤ b.factorization p := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    have hnz : b.factorization p ≠ 0 := by
      have hm : p ∈ b.factorization.support := by
        rw [Nat.support_factorization]; exact h2.1
      exact Finsupp.mem_support_iff.mp hm
    exact ⟨hP_prime p h2.1, h1.2, h2.2, by omega⟩
  have hprod : A0 * A2 * B = b := by
    calc A0 * A2 * B
        = A0 * (A2 * B) := mul_assoc _ _ _
      _ = A0 * (∏ p ∈ Pnot0, f p) := by
          congr 1; exact Finset.prod_filter_mul_prod_filter_not Pnot0 (fun p => p = 2) f
      _ = ∏ p ∈ P, f p := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ s) f
      _ = b := by
          rw [show P = b.factorization.support from (Nat.support_factorization b).symm]
          exact Nat.prod_factorization_pow_eq_self (by omega)
  have hP2_prime : ∀ p ∈ P2, p.Prime := fun p hp => (hP2_sub p hp).1 ▸ Nat.prime_two
  have hcop02 : Nat.Coprime A0 A2 :=
    coprime_prod_of_disjoint (fun p hp => (hP0_sub p hp).1) hP2_prime (by
      rw [Finset.disjoint_left]
      intro p hp0 hp2
      exact (hP2_sub p hp2).2 ((hP2_sub p hp2).1 ▸ (hP0_sub p hp0).2))
  have hcop0B : Nat.Coprime A0 B :=
    coprime_prod_of_disjoint (fun p hp => (hP0_sub p hp).1) (fun p hp => (hPodd_sub p hp).1) (by
      rw [Finset.disjoint_left]
      intro p hp0 hpo
      exact (hPodd_sub p hpo).2.2.1 (hP0_sub p hp0).2)
  have hcop2B : Nat.Coprime A2 B :=
    coprime_prod_of_disjoint hP2_prime (fun p hp => (hPodd_sub p hp).1) (by
      rw [Finset.disjoint_left]
      intro p hp2 hpo
      exact (hPodd_sub p hpo).2.1 (hP2_sub p hp2).1)
  by_cases hPodd_ne : Podd.Nonempty
  · exact case_odd_prime_exists hb1 hs rfl rfl rfl hprod hP0_sub hP2_sub hPodd_sub hPodd_ne
      hcop02 hcop0B hcop2B
  · have hPodd_empty : Podd = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPodd_ne
    have hB_one : B = 1 := by simp [B, hPodd_empty]
    have hA02 : A0 * A2 = b := by simpa [hB_one] using hprod
    have hA0_div : ∀ p : ℕ, p.Prime → p ∣ A0 → p ∣ s := by
      intro p hp hpd
      obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff hp.prime f).mp hpd
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP0_sub q hq).1).mp (hp.dvd_of_dvd_pow hqd)
      exact hpq ▸ (hP0_sub q hq).2
    by_cases hP2_ne : P2.Nonempty
    · obtain ⟨p2, hp2⟩ := hP2_ne
      have hs_odd : Odd s := Nat.odd_iff.mpr (by
        have hnd := (hP2_sub p2 hp2).2
        rw [Nat.dvd_iff_mod_eq_zero] at hnd; omega)
      have hP2_eq : P2 = {2} := by
        ext q; simp only [Finset.mem_singleton]
        exact ⟨fun hq => (hP2_sub q hq).1, fun hq => hq ▸ (hP2_sub p2 hp2).1 ▸ hp2⟩
      set a := b.factorization 2
      have ha_pos : 1 ≤ a := by
        have hm : 2 ∈ b.factorization.support := by
          rw [Nat.support_factorization]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp ((hP2_sub p2 hp2).1 ▸ hp2)).1).1
        have := Finsupp.mem_support_iff.mp hm
        omega
      have hA2_eq : A2 = 2 ^ a := by simp [A2, hP2_eq, f, a]
      have hA0a : A0 * 2 ^ a = b := hA2_eq ▸ hA02
      by_cases hP0_ne : P0.Nonempty
      · have hA0_odd : Odd A0 := Nat.odd_iff.mpr (by
          by_contra heven
          have h2dvd : 2 ∣ A0 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          exact (hP2_sub p2 hp2).2 (hA0_div 2 Nat.prime_two h2dvd))
        have hA0_ge3 : 3 ≤ A0 := by
          obtain ⟨q, hq⟩ := hP0_ne
          have hqp := (hP0_sub q hq).1
          have hq_ne2 : q ≠ 2 := fun heq => (hP2_sub p2 hp2).2 (heq ▸ (hP0_sub q hq).2)
          have hq3 : 3 ≤ q := by have := hqp.two_le; omega
          have hq_pos : 1 ≤ b.factorization q := by
            have hm : q ∈ b.factorization.support := by
              rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hq).1
            have := Finsupp.mem_support_iff.mp hm; omega
          have hA0_pos : 0 < A0 := Finset.prod_pos fun r hr => pow_pos (hP0_sub r hr).1.pos _
          have hqd : q ∣ A0 :=
            (dvd_pow_self q (by omega)).trans (Finset.dvd_prod_of_mem f hq)
          exact hq3.trans (Nat.le_of_dvd hA0_pos hqd)
        exact mixed hb1 hA0a hA0_odd hA0_ge3 ha_pos hs hs_odd hA0_div
      · have hP0_empty : P0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP0_ne
        have hA0_one : A0 = 1 := by simp [A0, hP0_empty]
        have hb_pow2 : b = 2 ^ a := by simpa [hA0_one] using hA0a.symm
        let r : ℕ := 2 * a
        have hge : b ^ 2 ≤ s ^ (2 ^ r) := by
          calc b ^ 2 = 2 ^ r := by rw [hb_pow2, ← pow_mul, mul_comm a]
            _ ≤ 2 ^ (2 ^ r) := Nat.le_of_lt Nat.lt_two_pow_self
            _ ≤ s ^ (2 ^ r) := Nat.pow_le_pow_left hs _
        have hdv : b ^ 2 ∣ s ^ (2 ^ r) - 1 := by
          rw [hb_pow2, ← pow_mul, mul_comm a]
          exact (Nat.pow_dvd_pow 2 (by omega : r ≤ r + 2)).trans
            (two_pow_dvd_odd_pow_two_pow_sub_one hs_odd r (by dsimp [r]; omega))
        have hs_pos : 1 ≤ s ^ (2 ^ r) := Nat.one_le_pow _ _ (by omega)
        have hmod1 : s ^ (2 ^ r) ≡ 1 [MOD b ^ 2] := ((Nat.modEq_iff_dvd' hs_pos).mpr hdv).symm
        have hrem : s ^ (2 ^ r) % b ^ 2 < b := by
          have h1 : s ^ (2 ^ r) % b ^ 2 = 1 % b ^ 2 := hmod1
          rw [h1, Nat.mod_eq_of_lt (by nlinarith : 1 < b ^ 2)]
          omega
        exact ⟨r, by dsimp [r]; omega, zero_mem_digits_of_mod_pow_lt hb1 (t := 1) hge (by simpa using hrem)⟩
    · have hP2_empty : P2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP2_ne
      have hA2_one : A2 = 1 := by simp [A2, hP2_empty]
      have hA0_eq : A0 = b := by simpa [hA2_one] using hA02
      have hbdvd : b ∣ s ^ b := dvd_pow_of_prime_dvd (by omega) (by omega) (hA0_eq ▸ hA0_div)
      have hdiv_pow : b ∣ s ^ (2 ^ b) := hbdvd.trans (Nat.pow_dvd_pow s (Nat.le_of_lt Nat.lt_two_pow_self))
      refine ⟨b, by omega, ?_⟩
      have h0 : (s ^ (2 ^ b) / b ^ 0) % b = 0 := by
        simp [Nat.dvd_iff_mod_eq_zero.mp hdiv_pow]
      rw [← h0]
      exact digit_mem_digits (by omega) (by simp [Nat.one_le_pow _ _ (by omega : 0 < s)])

end OMA.A113918H1

theorem OMA.solution : OMA.R_oeis_a113918_R1_H1_R1.H2 := by
  intro b hb s _ hs _
  exact OMA.A113918H1.main_bound (by omega) hs
