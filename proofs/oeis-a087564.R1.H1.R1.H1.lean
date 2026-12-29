import OMAReductions.R_oeis_a087564_R1_H1_R1

/-!
# Proof of oeis-a087564.R1.H1.R1.H1

For a in [2, 302]:
- For all a not in {2, 10, 36, 62}, there exists j in (a, 2 * a) with j! / a! + 1 prime,
  making the hypothesis vacuous.
- For a in {2, 10, 36, 62}, there exists m >= 2 * a (m = 4, 20, 110, 177 respectively)
  with m! / a! + 1 prime; by Wilson's theorem, no prime q = m + r + 1 with
  q^2 <= m! / a! + 1 can satisfy a! * r! = (-1)^r in ZMod q.

All 301 primality assertions are verified by Pocklington's criterion using the known smooth
factorization of p - 1 = (a + 1) * ... * (a + k).
-/

namespace OMA.P_oeis_a087564_R1_H1_R1_H1

private def risingProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => risingProd a k * (a + k + 1)

private lemma factorial_div_eq_risingProd (a : ℕ) :
    ∀ k : ℕ, (a + k).factorial / a.factorial = risingProd a k
  | 0 => by simp [risingProd, Nat.div_self (Nat.factorial_pos a)]
  | k + 1 => by
    have hdvd : a.factorial ∣ (a + k).factorial :=
      Nat.factorial_dvd_factorial (Nat.le_add_right a k)
    rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ,
        Nat.mul_div_assoc _ hdvd, factorial_div_eq_risingProd a k, risingProd, mul_comm]

private def modPowOpt : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc => if e = 0 then some acc else none
  | fuel + 1, b, e, m, acc =>
    if e = 0 then some acc
    else modPowOpt fuel ((b * b) % m) (e / 2) m (if e % 2 = 1 then (acc * b) % m else acc)

private lemma modPowOpt_eq :
    ∀ fuel b e m acc r, acc % m = acc → modPowOpt fuel b e m acc = some r →
      r = (acc * b ^ e) % m
  | 0, b, e, m, acc, r, hacc, h => by
    simp only [modPowOpt] at h
    split_ifs at h with he
    · subst he; cases h; simp [hacc]
  | fuel + 1, b, e, m, acc, r, hacc, h => by
    simp only [modPowOpt] at h
    split_ifs at h with he hodd
    · subst he; cases h; simp [hacc]
    · have ih := modPowOpt_eq fuel ((b * b) % m) (e / 2) m ((acc * b) % m) r (Nat.mod_mod _ _) h
      rw [ih]
      have hme : ((acc * b) % m) * ((b * b) % m) ^ (e / 2) ≡ (acc * b) * (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      rw [hme]
      congr 1
      have he2 : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he2, pow_add, pow_one, pow_mul]
      ring
    · have ih := modPowOpt_eq fuel ((b * b) % m) (e / 2) m acc r hacc h
      rw [ih]
      have hme : acc * ((b * b) % m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      rw [hme]
      congr 1
      have he2 : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he2, pow_mul]
      ring

private def stripOne : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, r, f, rem =>
    if rem % r = 0 then stripOne fuel r (f * r) (rem / r)
    else some (f, rem)

private lemma stripOne_spec (r : ℕ) :
    ∀ fuel f rem f' rem',
      stripOne fuel r f rem = some (f', rem') →
      f' * rem' = f * rem ∧ ¬ (r ∣ rem') ∧ (∃ e, f' = f * r ^ e)
  | 0, _, _, _, _, h => by simp [stripOne] at h
  | fuel + 1, f, rem, f', rem', h => by
    simp only [stripOne] at h
    split_ifs at h with hd
    · have hrdvd : r ∣ rem := Nat.dvd_of_mod_eq_zero hd
      obtain ⟨h1, h2, e, he⟩ := stripOne_spec r fuel (f * r) (rem / r) f' rem' h
      refine ⟨?_, h2, e + 1, ?_⟩
      · rw [h1, mul_assoc, Nat.mul_div_cancel' hrdvd]
      · rw [he, pow_succ]; ring
    · cases h
      exact ⟨rfl, fun hdvd => hd (Nat.mod_eq_zero_of_dvd hdvd), 0, by simp⟩

private def extractList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], f, rem => some (f, rem)
  | r :: rs, f, rem =>
    match stripOne 1000 r 1 rem with
    | none => none
    | some (fr, rem') => extractList rs (f * fr) rem'

private lemma extractList_spec :
    ∀ ps f rem F R,
      (∀ r ∈ ps, r.Prime) →
      extractList ps f rem = some (F, R) →
      F * R = f * rem ∧
      (∀ q, q.Prime → q ∣ F → q ∣ f ∨ q ∈ ps) ∧
      (∀ r ∈ ps, ¬ (r ∣ R)) ∧
      R ∣ rem
  | [], f, rem, F, R, _, h => by
    simp only [extractList] at h
    cases h
    exact ⟨rfl, fun _ _ hq => Or.inl hq, fun _ hr => by simp at hr, dvd_refl _⟩
  | r :: rs, f, rem, F, R, hps, h => by
    simp only [extractList] at h
    cases hs : stripOne 1000 r 1 rem with
    | none => simp [hs] at h
    | some pair =>
      rcases pair with ⟨fr, rem'⟩
      simp only [hs] at h
      have hr : r.Prime := hps r (by simp)
      have hrs : ∀ s ∈ rs, s.Prime := fun s hs' => hps s (by simp [hs'])
      obtain ⟨hfr_mul, hnr, e, he⟩ := stripOne_spec r 1000 1 rem fr rem' hs
      simp only [one_mul] at hfr_mul he
      obtain ⟨hFR, hqF, hns, hR_dvd⟩ := extractList_spec rs (f * fr) rem' F R hrs h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hFR, mul_assoc, hfr_mul]
      · intro q hq hqdvd
        rcases hqF q hq hqdvd with hqffr | hqrs
        · rcases hq.dvd_mul.mp hqffr with hqf | hqfr
          · exact Or.inl hqf
          · rw [he] at hqfr
            have hqr : q ∣ r := hq.dvd_of_dvd_pow hqfr
            have hqeq : q = r := (hr.eq_one_or_self_of_dvd q hqr).resolve_left hq.ne_one
            exact Or.inr (by simp [hqeq])
        · exact Or.inr (by simp [hqrs])
      · intro s hs'
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hsrs
        · exact fun hdvd => hnr (dvd_trans hdvd hR_dvd)
        · exact hns s hsrs
      · exact dvd_trans hR_dvd ⟨fr, by rw [mul_comm, hfr_mul]⟩

private def noDivisors (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (n % (d + 2) != 0) && noDivisors n (d + 1)

private lemma noDivisors_sound (n : ℕ) :
    ∀ k, noDivisors n k = true → ∀ d, 2 ≤ d → d ≤ k → ¬ (d ∣ n)
  | 0, _, d, h2, hk => by omega
  | 1, _, d, h2, hk => by omega
  | k + 2, h, d, h2, hk => by
    simp only [noDivisors, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact fun hdvd => h.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact noDivisors_sound n (k + 1) h.2 d h2 (by omega)

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisors n (n - 1)

private lemma isPrimeSmall_sound (n : ℕ) (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  exact ⟨h.1, fun m hm2 hmlt => noDivisors_sound n (n - 1) h.2 m hm2 (by omega)⟩

private theorem pocklington_prime (n F R b : ℕ) (ps : List ℕ)
    (hn : 1 ≤ n)
    (hps : ∀ r ∈ ps, r.Prime)
    (hext : extractList ps 1 n = some (F, R))
    (hsq : n + 1 ≤ F * F)
    (hb1 : modPowOpt 1000 b n (n + 1) (1 % (n + 1)) = some 1)
    (hbg : ∀ r ∈ ps, ∃ v, modPowOpt 1000 b (n / r) (n + 1) (1 % (n + 1)) = some v ∧
      1 ≤ v ∧ Nat.gcd (v - 1) (n + 1) = 1) :
    (n + 1).Prime := by
  set p := n + 1 with hp_def
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hFR, hqF, hns, _⟩ := extractList_spec ps 1 n F R hps hext
  simp only [one_mul] at hFR
  have hb1_eq : 1 = (1 % p * b ^ n) % p := modPowOpt_eq 1000 b n p (1 % p) 1 (Nat.mod_mod _ _) hb1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod, one_mul] at hb1_eq
  have hbn_zmod : (b : ZMod q) ^ n = 1 := by
    have h1 : ((b ^ n % p : ℕ) : ZMod q) = (1 : ZMod q) := by
      rw [← hb1_eq]; simp
    have h2 : ((b ^ n % p : ℕ) : ZMod q) = ((b ^ n : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).of_dvd hq_dvd)
    rw [h2] at h1
    simpa using h1
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by omega)] at hbn_zmod
    exact zero_ne_one hbn_zmod
  set d := orderOf (b : ZMod q)
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hbn_zmod
  have hd_dvd_q1 : d ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne)
  have hF_pos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with rfl | hpos
    · simp at hsq
    · exact hpos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n (by omega)
  have hF_dvd_d : F ∣ d := by
    rw [← Nat.factorization_le_iff_dvd hF_pos.ne' hd_pos.ne']
    intro r
    by_cases hrF : r ∣ F
    · by_cases hrp : r.Prime
      · have hr_mem : r ∈ ps := by
          rcases hqF r hrp hrF with h1 | hmem
          · exact absurd (Nat.dvd_one.mp h1) hrp.ne_one
          · exact hmem
        have hr_ndvd_R : ¬ (r ∣ R) := hns r hr_mem
        have hR_pos : 0 < R := by
          rcases Nat.eq_zero_or_pos R with rfl | hpos
          · simp at hFR; omega
          · exact hpos
        have hFR_fac : n.factorization r = F.factorization r := by
          rw [← hFR, Nat.factorization_mul hF_pos.ne' hR_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hr_ndvd_R, add_zero]
        rw [← hFR_fac]
        by_contra hlt
        push Not at hlt
        have hr_dvd_n : r ∣ n := dvd_trans hrF ⟨R, hFR.symm⟩
        have hnr_pos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd_n) hrp.pos
        have hd_dvd_nr : d ∣ n / r := by
          rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hnr_pos.ne']
          intro s
          have hns_fac : (n / r).factorization s = n.factorization s - r.factorization s := by
            rw [Nat.factorization_div hr_dvd_n, Finsupp.tsub_apply]
          rw [hns_fac]
          by_cases hsr : s = r
          · subst hsr
            rw [hrp.factorization_self]
            omega
          · have : r.factorization s = 0 := by
              simp [Nat.Prime.factorization hrp, Ne.symm hsr]
            rw [this, Nat.sub_zero]
            exact (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_n s
        have hbnr_zmod : (b : ZMod q) ^ (n / r) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp hd_dvd_nr
        obtain ⟨v, hv_opt, hv1, hgcd⟩ := hbg r hr_mem
        have hv_eq : v = (1 % p * b ^ (n / r)) % p :=
          modPowOpt_eq 1000 b (n / r) p (1 % p) v (Nat.mod_mod _ _) hv_opt
        rw [h1mod, one_mul] at hv_eq
        have hv_zmod : (v : ZMod q) = 1 := by
          rw [hv_eq]
          have hmod_eq : ((b ^ (n / r) % p : ℕ) : ZMod q) = ((b ^ (n / r) : ℕ) : ZMod q) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).of_dvd hq_dvd)
          rw [hmod_eq]
          simpa using hbnr_zmod
        have hq_dvd_v1 : q ∣ v - 1 := by
          rw [← ZMod.natCast_eq_zero_iff]
          rw [Nat.cast_sub hv1, hv_zmod, Nat.cast_one, sub_self]
        have hq_dvd_1 : q ∣ 1 := hgcd ▸ Nat.dvd_gcd hq_dvd_v1 hq_dvd
        exact hq.not_dvd_one hq_dvd_1
      · rw [Nat.factorization_eq_zero_of_not_prime F hrp]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hrF]; exact Nat.zero_le _
  have hF_dvd_q1 : F ∣ q - 1 := dvd_trans hF_dvd_d hd_dvd_q1
  have hF_le : F ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hF_dvd_q1
  have hF_lt_q : F < q := by omega
  have : F * F < q * q := Nat.mul_lt_mul'' hF_lt_q hF_lt_q
  omega

private def checkCert (a k b : ℕ) (ps : List ℕ) : Bool :=
  let n := risingProd a k
  let p := n + 1
  decide (1 ≤ n) &&
  ps.all isPrimeSmall &&
  match extractList ps 1 n with
  | none => false
  | some (F, _R) =>
    decide (p ≤ F * F) &&
    (modPowOpt 1000 b n p (1 % p) == some 1) &&
    ps.all (fun r =>
      match modPowOpt 1000 b (n / r) p (1 % p) with
      | none => false
      | some v => decide (1 ≤ v) && (Nat.gcd (v - 1) p == 1))

private lemma checkCert_sound (a k b : ℕ) (ps : List ℕ)
    (h : checkCert a k b ps = true) :
    ((a + k).factorial / a.factorial + 1).Prime := by
  rw [factorial_div_eq_risingProd]
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hn, hps⟩, hmatch⟩
  cases hext : extractList ps 1 (risingProd a k) with
  | none => simp [hext] at hmatch
  | some pair =>
    rcases pair with ⟨F, R⟩
    simp only [hext, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hmatch
    rcases hmatch with ⟨⟨hsq, hb1⟩, hbg⟩
    refine pocklington_prime (risingProd a k) F R b ps hn
      (fun r hr => isPrimeSmall_sound r (hps r hr)) hext hsq hb1 ?_
    intro r hr
    have hgr := hbg r hr
    cases hv : modPowOpt 1000 b (risingProd a k / r) (risingProd a k + 1) (1 % (risingProd a k + 1)) with
    | none => simp [hv] at hgr
    | some v =>
      simp only [hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgr
      exact ⟨v, rfl, hgr.1, hgr.2⟩

private lemma factorial_add_zmod (m : ℕ) :
    ∀ r : ℕ, ((m + r).factorial : ZMod (m + r + 1)) =
      (m.factorial : ZMod (m + r + 1)) * (-1) ^ r * (r.factorial : ZMod (m + r + 1)) := by
  have aux : ∀ q k : ℕ, k ≤ q →
      ((q - k).factorial : ZMod (q + 1)) * (-1) ^ k * (k.factorial : ZMod (q + 1)) =
        (q.factorial : ZMod (q + 1)) := by
    intro q k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : q - k = (q - (k + 1)) + 1 := by omega
      have hfac : ((q - k).factorial : ZMod (q + 1)) =
          ((q - k : ℕ) : ZMod (q + 1)) * ((q - (k + 1)).factorial : ZMod (q + 1)) := by
        conv_lhs => rw [h1, Nat.factorial_succ]
        rw [← h1]
        push_cast
        ring
      have hsub : ((q - k : ℕ) : ZMod (q + 1)) = -((k + 1 : ℕ) : ZMod (q + 1)) := by
        have hsum : (q - k) + (k + 1) = q + 1 := by omega
        have := congr_arg (Nat.cast (R := ZMod (q + 1))) hsum
        rw [ZMod.natCast_self] at this
        push_cast at this ⊢
        linear_combination this
      have ih' := ih (by omega)
      rw [hfac, hsub] at ih'
      rw [Nat.factorial_succ, pow_succ]
      push_cast at ih' ⊢
      linear_combination ih'
  intro r
  have h := aux (m + r) r (Nat.le_add_left r m)
  simpa [Nat.add_sub_cancel] using h.symm

private lemma prime_implies_goal (a m : ℕ) (h2a : 2 * a ≤ m)
    (hp : (m.factorial / a.factorial + 1).Prime) :
    ∃ m' : ℕ, 2 * a ≤ m' ∧
      ∀ r : ℕ, (m' + r + 1).Prime →
        (m' + r + 1) ^ 2 * a.factorial ≤ m'.factorial + a.factorial →
        (a.factorial : ZMod (m' + r + 1)) * (r.factorial : ZMod (m' + r + 1)) ≠ (-1) ^ r := by
  refine ⟨m, h2a, ?_⟩
  intro r hq hsq heq
  set q := m + r + 1 with hq_def
  have : Fact q.Prime := ⟨hq⟩
  have ha_le_m : a ≤ m := by omega
  have hdvd_fac : a.factorial ∣ m.factorial := Nat.factorial_dvd_factorial ha_le_m
  have hmf : m.factorial = (m.factorial / a.factorial) * a.factorial :=
    (Nat.div_mul_cancel hdvd_fac).symm
  have hsq' : q ^ 2 ≤ m.factorial / a.factorial + 1 := by
    have h1 : m.factorial + a.factorial = (m.factorial / a.factorial + 1) * a.factorial := by
      linarith
    rw [h1] at hsq
    exact Nat.le_of_mul_le_mul_right hsq (Nat.factorial_pos a)
  have hwilson : ((m + r).factorial : ZMod q) = -1 := by
    have := ZMod.wilsons_lemma q
    simpa [hq_def] using this
  have hfac_mod := factorial_add_zmod m r
  rw [hwilson, hmf] at hfac_mod
  push_cast at hfac_mod
  have hmul : ((m.factorial / a.factorial : ℕ) : ZMod q) *
      ((a.factorial : ZMod q) * (r.factorial : ZMod q)) * (-1) ^ r = -1 := by
    linear_combination -hfac_mod
  rw [heq] at hmul
  have hneg1 : ((-1 : ZMod q) ^ r) * ((-1 : ZMod q) ^ r) = 1 := by
    rw [← mul_pow]; norm_num
  have hdiv_eq : ((m.factorial / a.factorial : ℕ) : ZMod q) = -1 := by
    calc ((m.factorial / a.factorial : ℕ) : ZMod q)
        = ((m.factorial / a.factorial : ℕ) : ZMod q) * (((-1 : ZMod q) ^ r) * ((-1 : ZMod q) ^ r)) := by
          rw [hneg1, mul_one]
      _ = ((m.factorial / a.factorial : ℕ) : ZMod q) * (-1) ^ r * (-1) ^ r := by ring
      _ = -1 := hmul
  have hq_dvd_P : q ∣ m.factorial / a.factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hdiv_eq]
    ring
  rcases hp.eq_one_or_self_of_dvd q hq_dvd_P with hq1 | hqP
  · exact hq.ne_one hq1
  · rw [← hqP] at hsq'
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith

private def checkEntry (e : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (a, k, b, ps) := e
  checkCert a k b ps &&
  (if a == 2 || a == 10 || a == 36 || a == 62 then decide (a ≤ k) else decide (1 ≤ k && k < a))

private def certs0 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (2, 2, 2, [2]),
  (3, 1, 2, [2]),
  (4, 2, 3, [5, 3]),
  (5, 1, 2, [3]),
  (6, 5, 19, [2, 11, 3]),
  (7, 2, 2, [3]),
  (8, 3, 2, [11, 3]),
  (9, 1, 2, [5]),
  (10, 10, 23, [2, 3, 5]),
  (11, 1, 2, [2]),
  (12, 3, 3, [13, 7]),
  (13, 2, 2, [7, 5]),
  (14, 2, 7, [2]),
  (15, 1, 3, [2]),
  (16, 2, 5, [17, 3]),
  (17, 1, 2, [3]),
  (18, 5, 2, [23, 19, 11]),
  (19, 2, 2, [7, 5]),
  (20, 2, 2, [11, 7]),
  (21, 1, 2, [11]),
  (22, 18, 41, [2, 3, 5]),
  (23, 2, 2, [5]),
  (24, 3, 3, [3, 5]),
  (25, 6, 2, [3, 31, 29]),
  (26, 2, 2, [3, 7]),
  (27, 1, 2, [7]),
  (28, 9, 13, [2, 3, 37, 31]),
  (29, 1, 3, [5, 3]),
  (30, 12, 23, [2, 3, 7, 41]),
  (31, 7, 13, [2, 37, 3]),
  (32, 2, 2, [17, 11])
]
set_option maxRecDepth 4000 in
private lemma certs0_ok : certs0.all checkEntry = true := by decide
private def certs1 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (33, 3, 13, [17, 3, 2]),
  (34, 8, 11, [2, 3, 7, 41]),
  (35, 1, 2, [3]),
  (36, 74, 151, [2, 3, 5, 7, 11]),
  (37, 2, 2, [19, 13]),
  (38, 5, 11, [43, 41, 2]),
  (39, 1, 3, [2]),
  (40, 2, 2, [41, 7]),
  (41, 1, 2, [7]),
  (42, 14, 31, [2, 3, 5, 7]),
  (43, 3, 5, [23, 11, 3]),
  (44, 6, 11, [5, 2, 7]),
  (45, 1, 2, [23]),
  (46, 9, 23, [2, 3, 5, 53]),
  (47, 18, 23, [2, 3, 5, 7]),
  (48, 3, 2, [7, 5]),
  (49, 2, 2, [5, 17]),
  (50, 3, 2, [53, 17]),
  (51, 1, 2, [13]),
  (52, 3, 2, [53, 3]),
  (53, 2, 5, [3, 11]),
  (54, 19, 53, [2, 3, 5, 7, 11]),
  (55, 3, 3, [29, 19]),
  (56, 2, 2, [29, 19]),
  (57, 1, 2, [29]),
  (58, 2, 3, [59, 5]),
  (59, 1, 2, [5, 2]),
  (60, 3, 2, [61, 31]),
  (61, 2, 2, [31, 3]),
  (62, 115, 181, [2, 3, 5, 7, 11, 13]),
  (63, 5, 19, [2, 67, 17])
]
set_option maxRecDepth 4000 in
private lemma certs1_ok : certs1.all checkEntry = true := by decide
private def certs2 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (64, 6, 3, [67, 5, 23, 17]),
  (65, 1, 2, [11]),
  (66, 16, 53, [2, 3, 5, 79, 73]),
  (67, 5, 11, [71, 2, 3]),
  (68, 2, 2, [23, 7]),
  (69, 1, 2, [7, 5]),
  (70, 2, 11, [71, 3]),
  (71, 1, 2, [3]),
  (72, 5, 2, [73, 37, 5]),
  (73, 3, 2, [37, 5]),
  (74, 2, 2, [5, 19]),
  (75, 3, 3, [19, 13, 11]),
  (76, 2, 2, [13, 11]),
  (77, 1, 2, [13]),
  (78, 6, 17, [3, 2, 83]),
  (79, 2, 2, [3]),
  (80, 6, 2, [3, 83, 43]),
  (81, 1, 2, [41]),
  (82, 3, 2, [83, 17]),
  (83, 3, 11, [43, 17, 2]),
  (84, 10, 19, [2, 89, 3, 47, 43, 31]),
  (85, 3, 2, [43, 29]),
  (86, 5, 17, [89, 29, 3, 2]),
  (87, 1, 2, [11]),
  (88, 2, 7, [89, 3]),
  (89, 2, 7, [13, 3]),
  (90, 3, 2, [31, 23, 13]),
  (91, 24, 43, [2, 3, 5, 7, 23, 19]),
  (92, 8, 37, [2, 5, 97, 3]),
  (93, 3, 7, [2, 47]),
  (94, 13, 47, [2, 5, 7, 3, 107])
]
set_option maxRecDepth 4000 in
private lemma certs2_ok : certs2.all checkEntry = true := by decide
private def certs3 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (95, 1, 5, [2]),
  (96, 13, 29, [3, 2, 7, 5, 109, 107]),
  (97, 3, 2, [7, 5]),
  (98, 2, 2, [5, 11]),
  (99, 1, 2, [5]),
  (100, 2, 2, [101, 17]),
  (101, 1, 2, [17]),
  (102, 6, 17, [107, 103, 3, 2]),
  (103, 70, 191, [2, 3, 5, 7, 13, 11, 19]),
  (104, 2, 2, [53, 7]),
  (105, 1, 2, [53]),
  (106, 21, 53, [2, 3, 5, 11, 7, 127]),
  (107, 1, 3, [3]),
  (108, 11, 41, [2, 113, 109, 3, 59, 7]),
  (109, 2, 2, [37, 11]),
  (110, 2, 10, [37, 2]),
  (111, 1, 3, [2]),
  (112, 14, 37, [5, 3, 2, 11, 113, 61]),
  (113, 24, 71, [2, 3, 5, 11, 19, 7]),
  (114, 3, 2, [29, 23, 13]),
  (115, 5, 11, [2, 59, 29, 3]),
  (116, 2, 2, [59, 13]),
  (117, 11, 13, [2, 5, 127, 11]),
  (118, 2, 19, [17, 2]),
  (119, 8, 17, [5, 2, 127, 11]),
  (120, 6, 3, [5, 11, 61, 41]),
  (121, 6, 2, [127, 5, 61, 41]),
  (122, 10, 17, [2, 5, 3, 131]),
  (123, 3, 2, [5, 31]),
  (124, 69, 283, [2, 3, 5, 7, 13, 11, 19]),
  (125, 1, 3, [3, 7])
]
set_option maxRecDepth 4000 in
private lemma certs3_ok : certs3.all checkEntry = true := by decide
private def certs4 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (126, 17, 37, [2, 3, 13, 139, 137, 131, 127]),
  (127, 3, 11, [2, 43]),
  (128, 3, 2, [131, 43]),
  (129, 1, 2, [13]),
  (130, 2, 2, [131, 11]),
  (131, 14, 31, [2, 3, 139, 137, 5, 11]),
  (132, 3, 2, [67, 3]),
  (133, 13, 79, [2, 3, 139, 137, 5, 73]),
  (134, 3, 2, [137, 3]),
  (135, 1, 2, [17]),
  (136, 7, 2, [139, 137, 71, 47]),
  (137, 1, 2, [23]),
  (138, 3, 2, [139, 47]),
  (139, 3, 2, [71, 47]),
  (140, 2, 2, [71, 47]),
  (141, 36, 67, [2, 3, 5, 7, 13, 11, 29]),
  (142, 2, 5, [2, 13]),
  (143, 7, 38, [2, 149, 5, 3]),
  (144, 8, 11, [151, 149, 2, 5, 73]),
  (145, 3, 2, [73, 7]),
  (146, 2, 3, [7, 37]),
  (147, 1, 2, [37]),
  (148, 40, 67, [2, 3, 5, 13, 7, 11, 17, 31]),
  (149, 1, 3, [5]),
  (150, 18, 29, [2, 3, 7, 167, 163, 157, 151]),
  (151, 17, 29, [2, 3, 7, 167, 163, 157]),
  (152, 2, 2, [17, 11]),
  (153, 3, 2, [31, 13, 11]),
  (154, 2, 2, [31, 13]),
  (155, 1, 2, [13]),
  (156, 5, 11, [157, 79, 2])
]
set_option maxRecDepth 4000 in
private lemma certs4_ok : certs4.all checkEntry = true := by decide
private def certs5 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (157, 25, 61, [2, 3, 5, 7, 13, 181, 179]),
  (158, 12, 29, [2, 3, 13, 167, 163]),
  (159, 14, 59, [2, 3, 173, 13, 167, 163]),
  (160, 2, 7, [3, 23]),
  (161, 1, 2, [3]),
  (162, 11, 29, [2, 173, 13, 167, 163, 83]),
  (163, 2, 2, [41, 11]),
  (164, 13, 23, [2, 3, 5, 173, 13, 167]),
  (165, 1, 2, [83]),
  (166, 2, 5, [167, 2]),
  (167, 2, 2, [13]),
  (168, 43, 53, [2, 3, 5, 7, 13, 11, 19]),
  (169, 7, 41, [2, 173, 5, 43]),
  (170, 5, 3, [173, 43, 29, 3]),
  (171, 1, 2, [43]),
  (172, 2, 2, [173, 29]),
  (173, 13, 71, [2, 3, 5, 181, 179, 89]),
  (174, 3, 31, [59, 5, 2]),
  (175, 2, 5, [59, 2]),
  (176, 18, 29, [2, 3, 193, 191, 181, 179, 5]),
  (177, 1, 2, [89]),
  (178, 37, 89, [2, 3, 5, 7, 13, 11, 23, 19, 17]),
  (179, 1, 2, [3, 5]),
  (180, 12, 53, [2, 3, 191, 181, 61, 7]),
  (181, 11, 53, [2, 3, 191, 61, 7]),
  (182, 8, 13, [3, 2, 61, 47, 37]),
  (183, 6, 29, [3, 2, 47, 37]),
  (184, 13, 23, [2, 3, 7, 197, 193, 191]),
  (185, 8, 23, [2, 3, 193, 191]),
  (186, 9, 29, [2, 3, 193, 191, 97]),
  (187, 2, 2, [47, 3])
]
set_option maxRecDepth 4000 in
private lemma certs5_ok : certs5.all checkEntry = true := by decide
private def certs6 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (188, 2, 2, [3, 19]),
  (189, 1, 2, [19]),
  (190, 6, 17, [2, 193, 191]),
  (191, 1, 5, [2]),
  (192, 12, 61, [2, 7, 3, 199, 197, 193]),
  (193, 2, 2, [97, 13]),
  (194, 6, 17, [199, 197, 5, 2]),
  (195, 1, 2, [7]),
  (196, 32, 151, [2, 3, 5, 7, 11, 19, 17, 227, 223]),
  (197, 1, 2, [11, 3]),
  (198, 17, 31, [2, 5, 3, 211, 199, 107, 103, 101]),
  (199, 5, 11, [101, 67, 2, 29]),
  (200, 3, 2, [101, 67]),
  (201, 10, 37, [2, 211, 103, 101, 3, 7]),
  (202, 2, 2, [29, 17]),
  (203, 5, 19, [2, 103, 41, 3]),
  (204, 24, 89, [2, 3, 5, 19, 7, 227, 223, 211]),
  (205, 2, 2, [103, 23]),
  (206, 5, 31, [211, 2, 3, 23]),
  (207, 11, 37, [2, 3, 211, 109, 107, 71]),
  (208, 2, 2, [19, 11, 7]),
  (209, 1, 2, [7, 5]),
  (210, 13, 46, [2, 3, 223, 211, 109, 107, 73]),
  (211, 7, 29, [2, 109, 107, 3, 71]),
  (212, 6, 3, [109, 107, 3, 71]),
  (213, 6, 2, [109, 107, 3, 73]),
  (214, 2, 5, [43, 3]),
  (215, 19, 59, [2, 3, 5, 7, 233, 229, 227]),
  (216, 10, 29, [2, 223, 5, 113, 109, 3]),
  (217, 2, 2, [109, 73]),
  (218, 6, 23, [2, 223, 73, 37])
]
set_option maxRecDepth 4000 in
private lemma certs6_ok : certs6.all checkEntry = true := by decide
private def certs7 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (219, 3, 2, [37, 17, 13]),
  (220, 21, 62, [2, 3, 5, 7, 17, 241, 239, 233]),
  (221, 1, 2, [37]),
  (222, 8, 11, [2, 229, 227, 223]),
  (223, 20, 41, [2, 3, 5, 11, 7, 241]),
  (224, 7, 3, [229, 227, 5, 113]),
  (225, 1, 2, [113]),
  (226, 17, 43, [3, 2, 11, 241, 239, 233, 229]),
  (227, 1, 2, [19]),
  (228, 3, 2, [229, 23]),
  (229, 5, 41, [233, 2, 29, 3]),
  (230, 2, 2, [29, 11]),
  (231, 1, 2, [29]),
  (232, 27, 67, [2, 3, 5, 7, 11, 17, 257]),
  (233, 5, 3, [79, 59, 47, 3]),
  (234, 8, 13, [2, 241, 239, 11, 79]),
  (235, 2, 2, [79, 59]),
  (236, 23, 89, [2, 3, 7, 5, 11, 17]),
  (237, 1, 2, [17]),
  (238, 8, 13, [3, 2, 241, 239]),
  (239, 1, 7, [2]),
  (240, 3, 5, [3, 241]),
  (241, 17, 73, [2, 3, 5, 11, 7]),
  (242, 3, 2, [3, 61]),
  (243, 3, 3, [61, 7, 41]),
  (244, 2, 2, [7, 41]),
  (245, 2, 2, [41, 19]),
  (246, 10, 41, [2, 5, 251, 127, 83]),
  (247, 5, 2, [251, 5, 83]),
  (248, 21, 59, [2, 3, 5, 7, 269, 263, 257, 251]),
  (249, 1, 3, [5])
]
set_option maxRecDepth 4000 in
private lemma certs7_ok : certs7.all checkEntry = true := by decide
private def certs8 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (250, 3, 2, [251, 23]),
  (251, 7, 31, [2, 257, 127, 3]),
  (252, 5, 19, [2, 257, 127]),
  (253, 8, 11, [2, 257, 127, 3]),
  (254, 3, 7, [257, 2]),
  (255, 1, 3, [2]),
  (256, 113, 373, [2, 3, 5, 7, 11, 13, 19, 17, 23, 29]),
  (257, 3, 2, [43, 37, 13]),
  (258, 14, 23, [2, 3, 271, 269, 263, 131, 5]),
  (259, 16, 46, [2, 3, 5, 271, 269, 263, 13]),
  (260, 3, 2, [263, 131]),
  (261, 1, 2, [131]),
  (262, 3, 2, [263, 53]),
  (263, 3, 17, [53, 19, 2]),
  (264, 22, 29, [2, 3, 5, 19, 7, 283, 281, 277]),
  (265, 2, 2, [89, 19]),
  (266, 11, 53, [2, 3, 277, 271, 269, 137]),
  (267, 1, 2, [67]),
  (268, 13, 37, [2, 3, 5, 281, 277, 271]),
  (269, 1, 2, [3]),
  (270, 3, 2, [271, 17]),
  (271, 2, 5, [17, 2, 13]),
  (272, 3, 2, [137, 5, 13]),
  (273, 7, 17, [277, 139, 137, 2]),
  (274, 24, 43, [2, 3, 5, 7, 11, 293, 17, 283]),
  (275, 1, 2, [23]),
  (276, 7, 2, [283, 281, 277, 139]),
  (277, 2, 2, [139, 31]),
  (278, 2, 11, [31, 3, 2]),
  (279, 1, 3, [2, 7]),
  (280, 13, 31, [2, 293, 17, 283, 281, 3, 97])
]
set_option maxRecDepth 4000 in
private lemma certs8_ok : certs8.all checkEntry = true := by decide
private def certs9 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (281, 1, 2, [47]),
  (282, 5, 2, [283, 71, 41, 19]),
  (283, 6, 23, [17, 2, 71, 41]),
  (284, 3, 2, [41, 19, 13]),
  (285, 16, 19, [2, 3, 7, 5, 293, 17, 13]),
  (286, 2, 5, [41, 2]),
  (287, 2, 2, [17]),
  (288, 3, 2, [17, 97]),
  (289, 2, 2, [97, 29]),
  (290, 3, 2, [293, 97]),
  (291, 1, 2, [73]),
  (292, 2, 2, [293, 7]),
  (293, 3, 2, [59, 7, 37]),
  (294, 16, 29, [2, 3, 5, 307, 151, 149, 11]),
  (295, 3, 2, [149, 37]),
  (296, 90, 194, [2, 3, 5, 7, 11, 13, 19, 17, 23]),
  (297, 3, 2, [149, 5, 23]),
  (298, 17, 37, [2, 3, 5, 7, 313, 311, 307]),
  (299, 5, 11, [151, 2, 101]),
  (300, 7, 11, [307, 151, 101, 2, 61]),
  (301, 9, 13, [2, 307, 151, 103, 101]),
  (302, 11, 23, [2, 313, 311, 307, 3, 103])
]
set_option maxRecDepth 4000 in
private lemma certs9_ok : certs9.all checkEntry = true := by decide
private def allCerts : List (ℕ × ℕ × ℕ × List ℕ) := certs0 ++ certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6 ++ certs7 ++ certs8 ++ certs9
private lemma allCerts_ok : allCerts.all checkEntry = true := by
  simp only [allCerts, List.all_append, Bool.and_eq_true, certs0_ok, certs1_ok, certs2_ok, certs3_ok, certs4_ok, certs5_ok, certs6_ok, certs7_ok, certs8_ok, certs9_ok]
  trivial

set_option maxRecDepth 4000 in
private lemma allCerts_keys : allCerts.map Prod.fst = List.range' 2 301 := by
  decide

end OMA.P_oeis_a087564_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a087564_R1_H1_R1.H1 := by
  open OMA.P_oeis_a087564_R1_H1_R1_H1 in
  intro a ha2 ha302 hvac
  have hmem_range : a ∈ List.range' 2 301 := by
    rw [List.mem_range']
    exact ⟨a - 2, by omega, by omega⟩
  rw [← allCerts_keys, List.mem_map] at hmem_range
  obtain ⟨⟨a', k, b, ps⟩, hmem, ha_eq⟩ := hmem_range
  simp only at ha_eq
  subst ha_eq
  have hok : checkEntry (a', k, b, ps) = true :=
    List.all_eq_true.mp allCerts_ok _ hmem
  simp only [checkEntry, Bool.and_eq_true] at hok
  have hp : ((a' + k).factorial / a'.factorial + 1).Prime :=
    checkCert_sound a' k b ps hok.1
  by_cases hspec : a' = 2 ∨ a' = 10 ∨ a' = 36 ∨ a' = 62
  · have hcond : (a' == 2 || a' == 10 || a' == 36 || a' == 62) = true := by
      rcases hspec with rfl | rfl | rfl | rfl <;> rfl
    have h2 : a' ≤ k := by
      simpa [hcond] using hok.2
    exact prime_implies_goal a' (a' + k) (by omega) hp
  · have hcond : (a' == 2 || a' == 10 || a' == 36 || a' == 62) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      push Not at hspec
      tauto
    have h2 : 1 ≤ k ∧ k < a' := by
      simpa [hcond] using hok.2
    exact absurd hp (hvac (a' + k) (by omega) (by omega))
