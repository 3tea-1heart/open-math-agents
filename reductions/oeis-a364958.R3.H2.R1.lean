import OMAReductions.R_oeis_a364958_R3

-- Reduction oeis-a364958.R3.H2.R1 of step oeis-a364958.R3.H2
-- Credit: @JJYYY-JJY

namespace OMA.R_oeis_a364958_R3_H2_R1

open OMA.S_oeis_a364958 Semiprime

/- The definitions and the greedy recurrence used here are those of @max-otc
   and the merged reduction of @vavo, with recurrence facts there credited
   to @jh005479-sudo. No change to the sequence is made. -/

private theorem output_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let e := Nat.log 3 n
    let m := 3^e
    have hm : 0 < m := by dsimp [m]; positivity
    have hle : m ≤ n := Nat.pow_log_le_self _ hn.ne'
    by_cases heq : n = m
    · rw [heq, recurrenceFacts.2.2.1]
      exact hm
    obtain ⟨p, hp, ha, _⟩ := recurrenceFacts.2.2.2 n (n-m) hn rfl (by omega)
    rw [ha]
    exact Nat.mul_pos hp.1.pos (ih _ (by omega) (by omega))

private theorem no_index_repeat {i j : ℕ} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  have hj : 0 < j := by omega
  let e := Nat.log 3 j
  let m := 3^e
  have hle : m ≤ j := Nat.pow_log_le_self _ hj.ne'
  by_cases heq : j = m
  · have ha : a j = 3^e := by rw [heq,recurrenceFacts.2.2.1]
    have hi' := Nat.pow_log_le_self 3 hi.ne'
    by_cases hiz : i = 3 ^ Nat.log 3 i
    · have hia := recurrenceFacts.2.2.1 (Nat.log 3 i)
      rw [← hiz] at hia
      rw [hia, ha]
      exact (by change i ≠ m; omega)
    obtain ⟨p, hp, hv, _⟩ := recurrenceFacts.2.2.2 i _ hi rfl (by omega)
    intro h
    have pd : p ∣ 3^e := by rw [← ha, ← h, hv]; exact dvd_mul_right _ _
    exact hp.2.1 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp
      (hp.1.dvd_of_dvd_pow pd))
  obtain ⟨p, hp, hv, _⟩ := recurrenceFacts.2.2.2 j (j-m) hj rfl (by omega)
  rw [hv]
  exact hp.2.2 i hi hij

private theorem index_unique {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact (no_index_repeat hi hlt h).elim
  · exact heq
  · exact (no_index_repeat hj hgt h.symm).elim

private theorem visit (e r : ℕ) (hr : 0 < r) (ht : r < 2*3^e) :
    ∃ b : ℕ, b.Prime ∧ b ≠ 3 ∧ a (3^e+r) = b * a r ∧
      ∀ q : ℕ, q.Prime → q ≠ 3 → q < b → ∃ i, 0 < i ∧ i < 3^e+r ∧ a i = q * a r := by
  have he : Nat.log 3 (3^e+r) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    rw [pow_succ]
    omega
  obtain ⟨b, hb, hv, hmin⟩ := recurrenceFacts.2.2.2 (3^e+r) r (by omega)
    (by rw [he]; omega) hr
  refine ⟨b, hb.1, hb.2.1, hv, ?_⟩
  intro q hq hq3 hqb
  by_contra! hno
  exact (not_le_of_gt hqb) (hmin q ⟨hq, hq3, hno⟩)

private theorem used_at_visit {e r b p : ℕ} (hr : 0 < r) (ht : r < 2*3^e)
    (hval : a (3^e+r) = b * a r) (hp : p.Prime) (hp3 : p ≠ 3) (hpb : p ≤ b) :
    ∃ i, 0 < i ∧ i ≤ 3^e+r ∧ a i = p * a r := by
  obtain ⟨t, _, _, hv, hused⟩ := visit e r hr ht
  have hbt := Nat.mul_right_cancel (output_pos _ hr) (hv.symm.trans hval)
  subst t
  rcases hpb.eq_or_lt with heq | hlt
  · subst p
    exact ⟨_, by omega, le_rfl, hval⟩
  obtain ⟨i, hi, hil, hv⟩ := hused p hp hp3 hlt
  exact ⟨i, hi, hil.le, hv⟩

/- Suppose two parents differ by replacing p with a smaller allowed q (including 1).
   If the lower parent chose c below the choice for the upper parent, then c times
   the upper parent was used between their two visits. Its own parent has multiplier
   d>c. Removing d either leaves the same exchange or compares q directly with c.
   In both cases an earlier instance of monotonicity rules this out. -/
private theorem visit_comparison {e r s b c p q x : ℕ}
    (hr : 0 < r) (ht : r < 2*3^e) (hs : 0 < s) (hsr : s < r)
    (hpr : a r = p*x) (hqs : a s = q*x) (hp : p.Prime) (hp3 : p ≠ 3)
    (hqp : q < p) (hq3 : q ≠ 3) (hq : q = 1 ∨ q.Prime)
    (hbv : a (3^e+r) = b * a r) (hcv : a (3^e+s) = c * a s)
    (down : ∀ i, 0 < i → i < 3^e+r → ∀ P Q y : ℕ, a i = P*y →
      P.Prime → P ≠ 3 → Q < P → Q ≠ 3 → Q = 1 ∨ Q.Prime →
      ∃ j, 0 < j ∧ j < i ∧ a j = Q*y)
    (mono : ∀ k w d f P Q y : ℕ, k < r → 0 < w → w < k →
      a k = P*y → a w = Q*y → P.Prime → P ≠ 3 → Q < P → Q ≠ 3 → Q = 1 ∨ Q.Prime →
      a (3^e+k) = d * a k → a (3^e+w) = f * a w → d ≤ f) :
    b ≤ c := by
  by_contra! hcb
  obtain ⟨b', _, _, hv, hused⟩ := visit e r hr ht
  have := Nat.mul_right_cancel (output_pos _ hr) (hv.symm.trans hbv)
  subst b'
  obtain ⟨c', hc, hc3, hcval, _⟩ := visit e s hs (by omega)
  have := Nat.mul_right_cancel (output_pos _ hs) (hcval.symm.trans hcv)
  subst c'
  obtain ⟨i, hi, hir, hiv⟩ := hused c hc hc3 hcb
  have hie : a i = p * (c*x) := by rw [hiv, hpr]; ac_rfl
  obtain ⟨j, hj, hji, hjv⟩ := down i hi hir p q (c*x) hie hp hp3 hqp hq3 hq
  have hji' : j = 3^e+s := index_unique hj (by omega) (by rw [hjv, hcv, hqs]; ac_rfl)
  obtain ⟨k, hsk, hkr, rfl⟩ : ∃ k : ℕ, s < k ∧ k < r ∧ i = 3^e+k :=
    ⟨i - 3^e, by omega, by omega, by omega⟩
  have hk : 0 < k := by omega
  obtain ⟨d, hd, hd3, hdv, _⟩ := visit e k hk (by omega)
  have heq : d * a k = c * a r := hdv.symm.trans hiv
  have hne : d ≠ c := by
    rintro rfl
    exact no_index_repeat hk hkr (Nat.mul_left_cancel hd.pos heq)
  have hddiv : d ∣ a r := by
    have h : d ∣ c * a r := by rw [← heq]; exact dvd_mul_right _ _
    exact (hd.dvd_mul.mp h).resolve_left (fun hdc =>
      hne ((Nat.prime_dvd_prime_iff_eq hd hc).mp hdc))
  have hcd : c < d := by
    by_contra! hdc
    obtain ⟨y, hy⟩ := hddiv
    have hky : a k = c*y := Nat.mul_left_cancel hd.pos (by rw [heq, hy]; ac_rfl)
    obtain ⟨l, hl, hlk, hlv⟩ := down k hk (by omega) c d y hky hc hc3
      (lt_of_le_of_ne hdc hne) hd3 (.inr hd)
    exact no_index_repeat hl (hlk.trans hkr) (hlv.trans hy.symm)
  by_cases hdp : d = p
  · subst d
    have hkv : a k = c*x := Nat.mul_left_cancel hp.pos (by rw [heq, hpr]; ac_rfl)
    have hqc : q < c := by
      rcases lt_trichotomy q c with hlt|heq'|hgt
      · exact hlt
      · rw [heq'] at hqs
        exact (no_index_repeat hs hsk (hqs.trans hkv.symm)).elim
      have hq' : q.Prime := hq.resolve_left (by have := hc.two_le; omega)
      obtain ⟨l, hl, hls, hlv⟩ := down s hs (by omega) q c x hqs hq' hq3 hgt hc3 (.inr hc)
      exact (no_index_repeat hl (hls.trans hsk) (hlv.trans hkv.symm)).elim
    exact (not_le_of_gt hcd) (mono k s p c c q x hkr hs hsk hkv hqs
      hc hc3 hqc hq3 hq hdv hcv)
  rw [hpr] at hddiv
  have hdx := (hd.dvd_mul.mp hddiv).resolve_left (fun h =>
    hdp ((Nat.prime_dvd_prime_iff_eq hd hp).mp h))
  obtain ⟨y, rfl⟩ := hdx
  have hkv : a k = p*(c*y) := Nat.mul_left_cancel hd.pos (by rw [heq, hpr]; ac_rfl)
  have hsv : a s = d*(q*y) := by rw [hqs]; ac_rfl
  obtain ⟨w, hw, hws, hwv⟩ := down s hs (by omega) d c (q*y) hsv hd hd3 hcd hc3 (.inr hc)
  obtain ⟨f, _, _, hfv, _⟩ := visit e w hw (by omega)
  have hdf := mono k w d f p q (c*y) hkr hw (hws.trans hsk) hkv
    (by rw [hwv]; ac_rfl) hp hp3 hqp hq3 hq hdv hfv
  obtain ⟨l, hl, hlt, hlv⟩ := used_at_visit hw (by omega) hfv hd hd3 hdf
  exact no_index_repeat hl (show l < 3^e+s by omega) (by rw [hlv, hcv, hsv, hwv]; ac_rfl)

/-- Every initial segment is closed under deleting a prime other than 3, or replacing
it with a smaller prime other than 3. In each row, the greedy multiplier is weakly
larger at the resulting smaller parent. The two assertions support each other. -/
theorem exchange (n : ℕ) (hn : 0 < n) :
    (∀ p q x : ℕ, a n = p*x → p.Prime → p ≠ 3 → q < p → q ≠ 3 → q = 1 ∨ q.Prime →
      ∃ j, 0 < j ∧ j < n ∧ a j = q*x) ∧
    (∀ e r s b c p q x : ℕ, n = 3^e+r → 0 < s → s < r → r < 2*3^e →
      a r = p*x → a s = q*x → p.Prime → p ≠ 3 → q < p → q ≠ 3 → q = 1 ∨ q.Prime →
      a (3^e+r) = b * a r → a (3^e+s) = c * a s → b ≤ c) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have row (e r s b c p q x : ℕ) (he : n = 3^e+r) (hs : 0 < s) (hsr : s < r)
        (hrt : r < 2*3^e) (hpr : a r = p*x) (hqs : a s = q*x)
        (hp : p.Prime) (hp3 : p ≠ 3) (hqp : q < p) (hq3 : q ≠ 3) (hq : q = 1 ∨ q.Prime)
        (hbv : a (3^e+r) = b * a r) (hcv : a (3^e+s) = c * a s) : b ≤ c := by
      apply visit_comparison (by omega) hrt hs hsr hpr hqs hp hp3 hqp hq3 hq hbv hcv
      · intro i hi hil
        exact (ih i (by omega) hi).1
      · intro k w d f P Q y hkr hw hwk
        exact (ih (3^e+k) (by omega) (by omega)).2 e k w d f P Q y rfl hw hwk (by omega)
    refine ⟨?_, row⟩
    intro p q x hpv hp hp3 hqp hq3 hq
    let e := Nat.log 3 n
    have hm : 0 < 3^e := by positivity
    have hle : 3^e ≤ n := Nat.pow_log_le_self _ hn.ne'
    have hlt : n < 3^e * 3 := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    by_cases heq : n = 3^e
    · have ha := recurrenceFacts.2.2.1 e
      rw [← heq] at ha
      have hd : p ∣ 3^e := by rw [← heq, ← ha, hpv]; exact dvd_mul_right _ _
      exact (hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow hd))).elim
    let r := n - 3^e
    have he : n = 3^e+r := by dsimp [r]; omega
    have hr : 0 < r := by omega
    have hrt : r < 2*3^e := by omega
    obtain ⟨b, hb, hb3, hbv, hused⟩ := visit e r hr hrt
    have heq' : p*x = b * a r := by rw [← hpv, ← hbv, ← he]
    by_cases hpb : p = b
    · subst p
      have hx := Nat.mul_left_cancel hb.pos heq'
      rw [hx]
      rcases hq with rfl | hqp'
      · exact ⟨r, hr, by omega, by rw [one_mul]⟩
      rw [he]
      exact hused q hqp' hq3 hqp
    have hd : p ∣ b * a r := by rw [← heq']; exact dvd_mul_right _ _
    obtain ⟨y, hy⟩ := (hp.dvd_mul.mp hd).resolve_left (fun h =>
      hpb ((Nat.prime_dvd_prime_iff_eq hp hb).mp h))
    have hx : x = b*y := Nat.mul_left_cancel hp.pos (by rw [heq',hy]; ac_rfl)
    obtain ⟨s, hs, hsr, hsv⟩ := (ih r (by omega) hr).1 p q y hy hp hp3 hqp hq3 hq
    obtain ⟨c, _, _, hcv, _⟩ := visit e s hs (by omega)
    have hbc := row e r s b c p q y he hs hsr hrt hy hsv hp hp3 hqp hq3 hq hbv hcv
    obtain ⟨i, hi, hil, hiv⟩ := used_at_visit hs (by omega) hcv hb hb3 hbc
    exact ⟨i, hi, by omega, by rw [hiv, hx, hsv]; ac_rfl⟩

/-- Every positive primitive value brings all of its divisors with it. -/
theorem divisor_position (n : ℕ) (hn : 0 < n) (hc : ¬3 ∣ a n) (d : ℕ) (hd : d ∣ a n) :
    ∃ i, 0 < i ∧ i ≤ n ∧ a i = d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, h⟩ := hd
    by_cases hm : m = 1
    · rw [hm, mul_one] at h
      exact ⟨n, hn, le_rfl, h⟩
    obtain ⟨p, hp, y, hy⟩ := Nat.exists_prime_and_dvd hm
    have hpy : a n = p * (d*y) := by rw [h, hy]; ac_rfl
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact hc (by rw [hpy]; exact dvd_mul_right _ _)
    obtain ⟨j, hj, hjn, hjv⟩ := (exchange n hn).1 p 1 (d*y) hpy hp hp3 hp.one_lt
      (by decide) (.inl rfl)
    rw [one_mul] at hjv
    have hdj : d ∣ a j := by rw [hjv]; exact dvd_mul_right _ _
    have hcj : ¬3 ∣ a j := by
      intro h3
      apply hc
      rw [hpy, ← hjv]
      exact h3.trans (dvd_mul_left _ _)
    obtain ⟨i, hi, hij, hiv⟩ := ih j hjn hj hcj hdj
    exact ⟨i, hi, hij.trans hjn.le, hiv⟩

/-- The maximum prime in row e is q_e, with q_0 = 2, q_1 = 5, etc.
The upper bound is attained at 3^e+1 by Semiprime.primeSlot_actual. -/
theorem row_bound (n e : ℕ) (hn : 0 < n) (hu : n < 3^(e+1)) (hc : ¬3 ∣ a n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ a n) :
    p ≤ Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3) e := by
  have hp3 : p ≠ 3 := fun h => hc (h ▸ hd)
  obtain ⟨k, hkp⟩ := exists_q ⟨hp, hp3⟩
  obtain ⟨i, hi, hil, hiv⟩ := divisor_position n hn hc p hd
  have heq : i = 3^k+1 := index_unique hi (by positivity)
    (hiv.trans (hkp.symm.trans (primeSlot_actual k).symm))
  have hke : k ≤ e := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  rw [← hkp]
  exact q_strict.monotone hke

/-- The newest prime cannot appear twice, because its square first appears
in the next row. -/
theorem no_row_square (n e : ℕ) (hn : 0 < n) (hu : n < 3^(e+1)) (hc : ¬3 ∣ a n) :
    let p := Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3) e
    ¬ p*p ∣ a n := by
  let p := Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3) e
  have hpair : a (3^(e+1)+(3^e+1)) = p*p := by
    have h := pairSlot_actual (3^(e+1)+(3^e+1)) (e+1) e (by omega) (by omega) rfl
    change a _ = p * Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3)
      (if e+1 = 1 then 0 else if e+1 < e+1 then e+1 else e+1-1) at h
    have hif : (if e+1 = 1 then 0 else if e+1 < e+1 then e+1 else e+1-1) = e := by
      split_ifs <;> omega
    rw [hif] at h
    exact h
  change ¬ p*p ∣ a n
  intro hd
  obtain ⟨i, hi, hil, hiv⟩ := divisor_position n hn hc (p*p) hd
  exact no_index_repeat hi (show i < 3^(e+1)+(3^e+1) by omega) (hiv.trans hpair.symm)

/-- Every additional visit to the same parent forces a strictly larger multiplier. -/
theorem visit_rank (w j r : ℕ) (hr : 0 < r) (ht : r < 2*3^w)
    (b : ℕ) (hb : a (3^(w+j)+r) = b * a r) :
    Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3) j ≤ b := by
  induction j generalizing b with
  | zero =>
    obtain ⟨c, hc, _, hcv, _⟩ := visit w r hr ht
    have hcb := Nat.mul_right_cancel (output_pos _ hr) (hcv.symm.trans hb)
    subst b
    exact q_zero.le.trans hc.two_le
  | succ j ih =>
    have hrt : r < 2*3^(w+j) := by
      have := Nat.pow_le_pow_right (show 0 < 3 from by decide) (Nat.le_add_right w j)
      omega
    have hlt : 3^(w+j) < 3^(w+j.succ) := by
      rw [show w+j.succ = w+j+1 by omega, pow_succ]
      have : 0 < 3^(w+j) := by positivity
      omega
    obtain ⟨c, _, _, hcv, _⟩ := visit (w+j) r hr hrt
    obtain ⟨b', hb', hb3, hbv, _⟩ := visit (w+j.succ) r hr (by omega)
    have := Nat.mul_right_cancel (output_pos _ hr) (hbv.symm.trans hb)
    subst b'
    have hcb : c < b := by
      by_contra! hbc
      obtain ⟨i, hi, hil, hiv⟩ := used_at_visit hr hrt hcv hb' hb3 hbc
      exact no_index_repeat hi (show i < 3^(w+j.succ)+r by omega) (hiv.trans hb.symm)
    obtain ⟨k, hk⟩ := exists_q ⟨hb', hb3⟩
    have hjk : j < k := by
      apply q_strict.lt_iff_lt.mp
      rw [hk]
      exact (ih c hcv).trans_lt hcb
    rw [← hk]
    exact q_strict.monotone hjk

private theorem lower_factor (e r : ℕ) (hr : 0 < r) (ht : r < 3^e)
    (p : ℕ) (hp : a (3^e+r) = p * a r) :
    Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3) (e - Nat.clog 3 (r/2+1)) ≤ p := by
  let w := Nat.clog 3 (r/2+1)
  have hwe : w ≤ e := Nat.clog_le_of_le_pow (by omega : r/2+1 ≤ 3^e)
  have hw : r/2+1 ≤ 3^w := Nat.le_pow_clog (by decide) _
  apply visit_rank w (e-w) r hr (by omega) p
  rwa [Nat.add_sub_of_le hwe]

private theorem suffix_gcd (e r t : ℕ) (hc : ¬3 ∣ r) (h : a r ∣ t*3^e+r) :
    Nat.gcd r (a r) ∣ t := by
  have hg := Nat.gcd_dvd_left r (a r)
  have h3 : ¬3 ∣ Nat.gcd r (a r) := fun h' => hc (h'.trans hg)
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right e
  exact hcop.dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left hg).mpr ((Nat.gcd_dvd_right _ _).trans h))

private theorem trit_sum (e r : ℕ) (h : r < 2*3^e) :
    (Nat.digits 3 (3^e+r)).sum = (Nat.digits 3 r).sum + 1 :=
  A364958TernaryWeight.weight_bump e r h

/- The two remaining questions involve a(r) only in an earlier row. The current
   row need not be generated. Even the final greedy choices have been relaxed to
   arithmetic restrictions on the allowed primes. These are sufficient conditions,
   not assertions that either question has been solved. -/
def H1 : Prop :=
  ∀ e r : ℕ, 0 < r → r < 3^e → ¬3 ∣ r → 9 ≤ (Nat.digits 3 r).sum →
    Nat.Coprime r (a r) →
    ∀ p : ℕ, p.Prime → p ≠ 3 →
      Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3) (e - Nat.clog 3 (r/2+1)) ≤ p →
      p ≤ Nat.nth (fun q : ℕ => q.Prime ∧ q ≠ 3) e →
      3^e+r ≠ p * a r

def H2 : Prop :=
  ∀ e r : ℕ, 0 < r → r < 3^e → ¬3 ∣ r → 8 ≤ (Nat.digits 3 r).sum →
    Nat.gcd r (a r) ∣ 2 →
    ∀ p q : ℕ, p.Prime → p ≠ 3 → q.Prime → q ≠ 3 →
      Nat.nth (fun s : ℕ => s.Prime ∧ s ≠ 3) (e - Nat.clog 3 (r/2+1)) ≤ p →
      p ≤ Nat.nth (fun s : ℕ => s.Prime ∧ s ≠ 3) e →
      q ≤ p → q < Nat.nth (fun s : ℕ => s.Prime ∧ s ≠ 3) e →
      2*3^e+r ≠ q * (p * a r)

theorem main : H1 → H2 → OMA.R_oeis_a364958_R3.H2 := by
  intro h₁ h₂ n hn hc d e hd _ hs _ hf
  have hn' : 0 < n := by omega
  have ha : ¬3 ∣ a n := by rwa [hf]
  have hl : 3^e ≤ n := Nat.pow_log_le_self _ hn'.ne'
  have hu : n < 3^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hu' := hu
  rw [pow_succ] at hu'
  have he0 : e ≠ 0 := by
    intro he
    rw [he, pow_zero] at hu'
    omega
  have hm : 3 ∣ 3^e := dvd_pow_self 3 he0
  by_cases single : n < 2*3^e
  · let r := n - 3^e
    have he : n = 3^e+r := by dsimp [r]; omega
    have hr : 0 < r := by omega
    have ht : r < 3^e := by omega
    have hr3 : ¬3 ∣ r := by omega
    have htrit := trit_sum e r (by omega)
    rw [he] at hs
    have hweight : 9 ≤ (Nat.digits 3 r).sum := by omega
    obtain ⟨p, hp, hp3, hpv, _⟩ := visit e r hr (by omega)
    have hfix : 3^e+r = p * a r := by rw [← hpv, ← he, hf]
    have hdiv : a r ∣ 1*3^e+r := by rw [one_mul, hfix]; exact dvd_mul_left _ _
    have hcop := Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one (suffix_gcd e r 1 hr3 hdiv))
    have hmax := row_bound n e hn' hu ha p hp (by rw [hf, he, hfix]; exact dvd_mul_right _ _)
    exact h₁ e r hr ht hr3 hweight hcop p hp hp3 (lower_factor e r hr ht p hpv) hmax hfix
  · let r := n - 2*3^e
    have he : n = 3^e+(3^e+r) := by dsimp [r]; omega
    have he' : n = 2*3^e+r := by omega
    have hr : 0 < r := by omega
    have ht : r < 3^e := by omega
    have hr3 : ¬3 ∣ r := by omega
    have htrit := trit_sum e r (by omega)
    have htrit' := trit_sum e (3^e+r) (by omega)
    rw [he] at hs
    have hweight : 8 ≤ (Nat.digits 3 r).sum := by omega
    obtain ⟨p, hp, hp3, hpv, _⟩ := visit e r hr (by omega)
    obtain ⟨q, hq, hq3, hqv, _⟩ := visit e (3^e+r) (by omega) (by omega)
    have hfix : 2*3^e+r = q * (p * a r) := by rw [← hpv, ← hqv, ← he, hf, he']
    have hdiv : a r ∣ 2*3^e+r := by rw [hfix, ← mul_assoc]; exact dvd_mul_left _ _
    have hmax := row_bound n e hn' hu ha p hp (by
      rw [hf, he', hfix]
      exact (dvd_mul_right _ _).trans (dvd_mul_left _ _))
    have hqp := (exchange n hn').2 e (3^e+r) r q p p 1 (a r) he hr (by omega) (by omega)
      hpv (by rw [one_mul]) hp hp3 hp.one_lt (by decide) (.inl rfl) hqv hpv
    let u := Nat.nth (fun s : ℕ => s.Prime ∧ s ≠ 3) e
    have hqu : q < u := by
      by_contra! huq
      change p ≤ u at hmax
      have hpu : p = u := by omega
      have hqu : q = u := by omega
      apply no_row_square n e hn' hu ha
      change u*u ∣ a n
      rw [hf, he', hfix, hpu, hqu, ← mul_assoc]
      exact dvd_mul_right _ _
    exact h₂ e r hr ht hr3 hweight (suffix_gcd e r 2 hr3 hdiv)
      p q hp hp3 hq hq3 (lower_factor e r hr ht p hpv) hmax hqp hqu hfix

end OMA.R_oeis_a364958_R3_H2_R1
