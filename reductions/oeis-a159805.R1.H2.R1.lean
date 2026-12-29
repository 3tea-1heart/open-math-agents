import OMAReductions.R_oeis_a159805_R1

-- Reduction oeis-a159805.R1.H2.R1 of step oeis-a159805.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a159805_R1_H2_R1

open Finset

/- Let n = 2m and L = floor(log₂ n). Count the offsets remaining after a
   cube-root sieve. A composite survivor has a prime factor p below n and
   a prime cofactor above n. For p in the last n/128 rows, oddness gives
   uniqueness and a weighted binomial estimate bounds the number of rows.
   Elsewhere it suffices to sieve both coordinates only up to sqrt(n).
   The margins leave at least n/(60L) primes in the original interval. -/

/-- Lower bound for offsets avoiding one residue for each small modulus. -/
def H1 : Prop := ∀ m : ℕ, 200 < m →
  let n := 2*m
  9*n ≤ 10 * Nat.log 2 n *
    ((Ico 1 n).filter (fun d => ∀ t ∈ Icc 2 n, t^3 < n^2 →
      d % t ≠ n^2 % t)).card

/-- Upper bound on sifted pairs in a hyperbolic strip.
The cofactor q may be composite. -/
def H2 : Prop := ∀ m : ℕ, 200 < m →
  let n := 2*m
  5 * Nat.log 2 n *
    (∑ p ∈ (Icc 2 (n-n/128)).filter (fun p => n^2 ≤ p^3),
      ((Ioc (n*(n-1)/p) ((n^2-1)/p)).filter
        (fun q => (p*q).Coprime n.sqrt.factorial)).card) ≤ 4*n

theorem factors_of_rough {n x : ℕ} (hn : 2 ≤ n)
    (hx : n^2 - (n-1) ≤ x) (hlt : x < n^2)
    (hc : ¬ x.Prime) (hr : n^2 ≤ x.minFac ^ 3) :
    x.minFac.Prime ∧ x.minFac < n ∧ (x / x.minFac).Prime ∧
    n < x / x.minFac ∧ x.minFac * (x / x.minFac) = x := by
  have hx' : n * (n-1) < x := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.mul_le_mul_left n (show 2 ≤ n from hn)
    rw [sq] at hx
    omega
  have h2 : 2 ≤ x := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ n-1 by omega)
    omega
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hpn : p < n := by
    by_contra! h
    have hu : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans hu)) hlt
  have hqn : n < q := by
    by_contra! h
    have := Nat.mul_le_mul (show p ≤ n-1 by omega) h
    rw [Nat.mul_comm (n-1)] at this
    omega
  have hq : q.Prime := by
    by_contra nq
    have hm : p ≤ q.minFac := by
      apply Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      exact (Nat.minFac_dvd q).trans (he ▸ dvd_mul_left q p : q ∣ x)
    have hu : p^2 ≤ q := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) nq)
    have hbad : p^3 ≤ x := by
      rw [show p^3 = p * p^2 by ring, ← he]
      exact Nat.mul_le_mul_left p hu
    exact (not_lt_of_ge (hr.trans hbad)) hlt
  exact ⟨hp, hpn, hq, hqn, he⟩

/-- Keep the k-th term in the expansion of (1 + 128)^n. -/
theorem strip_choose_upper {n k : ℕ} (hk : k ≤ n) :
    (n.choose k)^80 ≤ 2^(n + 560*k) := by
  have h1 : 128^(n-k) * n.choose k ≤ 129^n := by
    have h := single_le_sum (s := range (n+1))
      (f := fun m => (1 : ℕ)^m * 128^(n-m) * (n.choose m : ℕ))
      (fun _ _ => Nat.zero_le _) (show k ∈ range (n+1) from mem_range.mpr (by omega))
    rw [show (129:ℕ) = 1+128 by decide, add_pow]
    simpa only [one_pow, one_mul, Nat.cast_id] using h
  have h2 : 129^80 ≤ 2 * (128:ℕ)^80 := by norm_num
  apply Nat.le_of_mul_le_mul_left (c := 128^((n-k)*80)) _ (by positivity)
  calc
    _ = (128^(n-k) * n.choose k)^80 := by rw [pow_mul, mul_pow]
    _ ≤ (129^n)^80 := Nat.pow_le_pow_left h1 _
    _ = (129^80)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2 * 128^80)^n := Nat.pow_le_pow_left h2 _
    _ = _ := by
      rw [mul_pow, show (128:ℕ) = 2^7 by decide, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_add, ← pow_add]
      congr 1
      omega

/-- Every prime in this short end interval divides the same binomial coefficient. -/
theorem strip_prime_count {n : ℕ} (hn : 402 ≤ n) :
    12 * Nat.log 2 n * ((Ioo (n-n/128) n).filter Nat.Prime).card ≤ n := by
  let s := (Ioo (n-n/128) n).filter Nat.Prime
  have hd : (∏ p ∈ s, p) ∣ n.choose (n/128) := by
    apply Finset.prod_primes_dvd
    · exact fun _ h => (mem_filter.mp h).2.prime
    intro p h
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
    exact hp.dvd_choose (by omega) hl hu.le
  have hcard : 2^((Nat.log 2 n - 1)*s.card) ≤ n.choose (n/128) := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd)
    rw [pow_mul]
    have h := Finset.prod_le_prod' (s := s) (f := fun _ => (2:ℕ)^(Nat.log 2 n - 1))
      (g := fun p => p) (by
        intro p hp
        obtain ⟨hl,_⟩ := mem_Ioo.mp (mem_filter.mp hp).1
        have hl1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
        have ha := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
        have he : 2^(Nat.log 2 n - 1) * 2 = 2^Nat.log 2 n := by
          rw [← pow_succ, Nat.sub_add_cancel hl1]
        omega)
    simpa only [prod_const] using h
  have hup := (Nat.pow_le_pow_left hcard 80).trans (strip_choose_upper (by omega))
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at hup
  have hl8 : 8 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have h := Nat.mul_le_mul_right s.card
    (show 12 * Nat.log 2 n ≤ 14 * (Nat.log 2 n - 1) by omega)
  rw [Nat.mul_assoc 14] at h
  change 12 * Nat.log 2 n * s.card ≤ n
  omega

/-- Two distinct odd cofactors would give products at least n apart. -/
theorem unique_odd_row {n p q r : ℕ} (hlarge : n ≤ 2*p)
    (hq : Odd q) (hr : Odd r)
    (hq1 : n^2 - (n-1) ≤ p*q) (hq2 : p*q < n^2)
    (hr1 : n^2 - (n-1) ≤ p*r) (hr2 : p*r < n^2) :
    q = r := by
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := hr
  rcases lt_trichotomy q r with h|h|h
  · have hle := Nat.mul_le_mul_left p (show q+2 ≤ r by omega)
    rw [Nat.mul_add] at hle
    omega
  · exact h
  · have hle := Nat.mul_le_mul_left p (show r+2 ≤ q by omega)
    rw [Nat.mul_add] at hle
    omega

theorem strip_composite_count {n : ℕ} (hn : 402 ≤ n) :
    12 * Nat.log 2 n * ((Ico (n^2 - (n-1)) (n^2)).filter (fun x =>
      n^2 ≤ x.minFac^3 ∧ ¬x.Prime ∧ n-n/128 < x.minFac)).card ≤ n := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn Nat.minFac ?_ ?_))
    (strip_prime_count hn)
  · intro x hx
    obtain ⟨hi, hcut, hc, htop⟩ := mem_filter.mp hx
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    obtain ⟨hp, hpn,_⟩ := factors_of_rough (by omega) hl hu hc hcut
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨htop,hpn⟩,hp⟩
  intro x hx y hy he
  obtain ⟨hi, hcut, hc, htop⟩ := mem_filter.mp hx
  obtain ⟨hj, hcut', hc', _⟩ := mem_filter.mp hy
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  obtain ⟨hl', hu'⟩ := mem_Ico.mp hj
  obtain ⟨_,_,hq,hqn,heq⟩ := factors_of_rough (by omega) hl hu hc hcut
  obtain ⟨_,_,hr,hrn,her⟩ := factors_of_rough (by omega) hl' hu' hc' hcut'
  rw [← he] at hr hrn her
  have h := unique_odd_row (n := n) (p := x.minFac) (by omega)
    (hq.odd_of_ne_two (by omega)) (hr.odd_of_ne_two (by omega))
    (heq.symm ▸ hl) (heq.symm ▸ hu) (her.symm ▸ hl') (her.symm ▸ hu')
  exact heq.symm.trans ((congrArg (x.minFac * ·) h).trans her)

/-- Send an offset d to n² − d and test the omitted residue at its least factor. -/
theorem offset_count {n : ℕ} (hn : 402 ≤ n) :
    ((Ico 1 n).filter (fun d => ∀ t ∈ Icc 2 n, t^3 < n^2 →
      d % t ≠ n^2 % t)).card ≤
    ((Ico (n^2 - (n-1)) (n^2)).filter (fun x => n^2 ≤ x.minFac^3)).card := by
  have hn2 : 2*n ≤ n^2 := by nlinarith
  apply card_le_card_of_injOn (fun d => n^2-d)
  · intro d hd
    obtain ⟨hi,hgood⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    dsimp only
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩
    by_contra! h
    let p := (n^2-d).minFac
    have hp2 : 2 ≤ p := (Nat.minFac_prime (show n^2-d ≠ 1 by omega)).two_le
    have hpn : p ≤ n := by
      by_contra! hp
      have ha := Nat.pow_le_pow_left hp.le 3
      have hb : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
      exact h.not_ge (hb.trans ha)
    exact hgood p (mem_Icc.mpr ⟨hp2,hpn⟩) h
      ((Nat.modEq_iff_dvd' (show d ≤ n^2 by omega)).mpr (Nat.minFac_dvd _))
  · intro d hd e he h
    have hd' := (mem_Ico.mp (mem_filter.mp hd).1).2
    have he' := (mem_Ico.mp (mem_filter.mp he).1).2
    dsimp at h
    omega

/-- Use ordered factor pairs, keeping only a square-root sieve on the product. -/
theorem middle_composite_count {n : ℕ} (hn : 402 ≤ n) :
    ((Ico (n^2 - (n-1)) (n^2)).filter (fun x =>
       n^2 ≤ x.minFac^3 ∧ ¬x.Prime ∧ x.minFac ≤ n-n/128)).card ≤
    ∑ p ∈ (Icc 2 (n-n/128)).filter (fun p => n^2 ≤ p^3),
      ((Ioc (n*(n-1)/p) ((n^2-1)/p)).filter
        (fun q => (p*q).Coprime n.sqrt.factorial)).card := by
  let Q := fun p : ℕ => (Ioc (n*(n-1)/p) ((n^2-1)/p)).filter
    (fun q => (p*q).Coprime n.sqrt.factorial)
  let P := (Icc 2 (n-n/128)).filter (fun p => n^2 ≤ p^3)
  change _ ≤ ∑ p ∈ P, (Q p).card
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun x => (⟨x.minFac, x / x.minFac⟩ : Σ _ : ℕ, ℕ))
  · intro x hx
    obtain ⟨hi, hr, hc, hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    obtain ⟨hpr,hpn,_,_,he⟩ := factors_of_rough (by omega) hl hu hc hr
    have hh : 2*n ≤ n^2 := by nlinarith
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hp⟩,hr⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩⟩
    · apply (Nat.div_lt_iff_lt_mul hpr.pos).mpr
      dsimp
      rw [Nat.mul_comm _ x.minFac, he, Nat.mul_sub, Nat.mul_one, ← sq]
      omega
    · apply (Nat.le_div_iff_mul_le hpr.pos).mpr
      dsimp
      rw [Nat.mul_comm _ x.minFac, he]
      omega
    · dsimp
      rw [he,Nat.coprime_factorial_iff (by omega)]
      by_contra! h
      have hb := Nat.mul_le_mul_right x.minFac (Nat.le_sqrt.mp h)
      have hlt := Nat.mul_lt_mul_of_pos_left hpn (show 0 < n by omega)
      rw [sq, pow_succ, sq] at hr
      exact (not_lt_of_ge hr) (hb.trans_lt hlt)
  · intro x _ y _ h
    have h1 := congrArg (fun z : Σ _ : ℕ, ℕ => z.fst*z.snd) h
    exact (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm.trans
      (h1.trans (Nat.mul_div_cancel' (Nat.minFac_dvd y)))

/-- Count prime survivors, then separate the two ranges of least factors. -/
theorem sieve_accounting {n : ℕ} (hn : 402 ≤ n) :
    ((Ico 1 n).filter (fun d => ∀ t ∈ Icc 2 n, t^3 < n^2 →
      d % t ≠ n^2 % t)).card ≤
    ((Ico (n^2 - (n-1)) (n^2)).filter Nat.Prime).card +
    (∑ p ∈ (Icc 2 (n-n/128)).filter (fun p => n^2 ≤ p^3),
      ((Ioc (n*(n-1)/p) ((n^2-1)/p)).filter
        (fun q => (p*q).Coprime n.sqrt.factorial)).card) +
    ((Ico (n^2 - (n-1)) (n^2)).filter (fun x =>
      n^2 ≤ x.minFac^3 ∧ ¬x.Prime ∧ n-n/128 < x.minFac)).card := by
  let s := Ico (n^2 - (n-1)) (n^2)
  let R := s.filter (fun x => n^2 ≤ x.minFac^3)
  let C := R.filter (fun x => ¬ x.Prime)
  refine (offset_count hn).trans ?_
  have h1 := card_filter_add_card_filter_not (s := R) Nat.Prime
  have h2 := card_filter_add_card_filter_not (s := C) (fun x => x.minFac ≤ n-n/128)
  have h3 : (R.filter Nat.Prime).card ≤ (s.filter Nat.Prime).card :=
    card_le_card (filter_subset_filter Nat.Prime (filter_subset _ _))
  have h4 := middle_composite_count hn
  dsimp [C, R, s] at h1 h2 h3
  simp only [filter_filter, not_le, and_assoc] at h1 h2 h3
  omega

theorem conditional_prime_lower {n : ℕ} (hn : 402 ≤ n)
    (hA : 9*n ≤ 10 * Nat.log 2 n *
      ((Ico 1 n).filter (fun d => ∀ t ∈ Icc 2 n, t^3 < n^2 →
        d % t ≠ n^2 % t)).card)
    (hB : 5 * Nat.log 2 n *
      (∑ p ∈ (Icc 2 (n-n/128)).filter (fun p => n^2 ≤ p^3),
        ((Ioc (n*(n-1)/p) ((n^2-1)/p)).filter
          (fun q => (p*q).Coprime n.sqrt.factorial)).card) ≤ 4*n) :
    n ≤ 60 * Nat.log 2 n * ((Ico (n^2 - (n-1)) (n^2)).filter Nat.Prime).card := by
  have ht := strip_composite_count hn
  have h := Nat.mul_le_mul_left (Nat.log 2 n) (sieve_accounting hn)
  simp only [Nat.mul_add] at h
  rw [Nat.mul_assoc] at hA hB ht ⊢
  omega

theorem main : H1 → H2 → OMA.R_oeis_a159805_R1.H2 := by
  intro ha hb m hm
  have h := conditional_prime_lower (n := 2*m) (by omega) (ha m hm) (hb m hm)
  change 2*m ≤ 60 * Nat.log 2 (2*m) * OMA.S_oeis_a159805.a m at h
  by_contra! hzero
  rw [show OMA.S_oeis_a159805.a m = 0 by omega, Nat.mul_zero] at h
  omega

end OMA.R_oeis_a159805_R1_H2_R1
