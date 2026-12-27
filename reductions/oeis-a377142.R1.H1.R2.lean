import OMAReductions.R_oeis_a377142_R1

-- Reduction oeis-a377142.R1.H1.R2 of step oeis-a377142.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a377142_R1_H1_R2

open OMA.S_oeis_a377142
open Finset

/- For the exceptional family let k count the distinct primes of m.
   The two product identities determine the products of the primes and their
   predecessors. Removing the smallest prime repeatedly bounds e in terms of
   k alone. For k ≤ 8, the running difference is 22 modulo 24 after the
   first removal. Keeping this gap gives e < 2^k. The mod 9 identity then
   rules out k = 4. The following cases concern only explicit prime products. -/

-- Classification of the odd neighbour, with the conclusion expanded.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/961c2ca1e02f2450932729505a647efdbaeb8b2a/proofs/oeis-a377142.R1.H1.R1.H1.lean#L4-L27 (via LTS Wiki)
-- Induct on prime-power blocks. Two coprime odd blocks each contribute a 2.
private lemma classify (n : ℕ) (hn : 1 < n) (ho : ¬ 2 ∣ n) (h : ¬ 4 ∣ n.totient) :
    ∃ p e : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < e ∧ n = p ^ e := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow p e hp he =>
    have odd : ¬ 2 ∣ p := fun d => ho (d.trans (dvd_pow_self p he.ne'))
    rw [Nat.totient_prime_pow hp he] at h
    have : ¬ 4 ∣ p - 1 := fun d => h (dvd_mul_of_dvd_right d _)
    exact ⟨p,e,hp,by omega,he,rfl⟩
  | coprime a b ha hb hab _ _ =>
    rw [Nat.totient_mul hab] at h
    have x : ¬ 2 ∣ a := fun d => ho (dvd_mul_of_dvd_left d _)
    have y : ¬ 2 ∣ b := fun d => ho (dvd_mul_of_dvd_right d _)
    exact (h (mul_dvd_mul (Nat.totient_even (by omega : 2 < a)).two_dvd
      (Nat.totient_even (by omega : 2 < b)).two_dvd)).elim

private lemma structureBound : ∀ m : ℕ, T m → ∃ r e : ℕ, r.Prime ∧ r % 4 = 3 ∧ 0 < e ∧ 2 * m - 1 = r ^ e := by
  rintro m ⟨hm,eq⟩
  by_cases h : m = 1
  · subst m
    norm_num at eq
  obtain ⟨a,ha⟩ := Nat.totient_even (by omega : 2 < 2*m)
  exact classify _ (by omega) (by omega) (by omega)

-- The prime, square and odd exponent cases, then the initial four factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/961c2ca1e02f2450932729505a647efdbaeb8b2a/reductions/oeis-a377142.R1.H1.R1.lean#L32-L557 (via LTS Wiki)
/-- When the neighbour is prime, the odd part of m must be one. -/
theorem prime_neighbour {m : ℕ} (hm : T m) (hp : (2 * m - 1).Prime) :
    ∃ q : ℕ, q.Prime ∧ m = 2 ^ (q - 1) := by
  obtain ⟨hmpos, heq⟩ := hm
  rw [Nat.totient_prime hp] at heq
  have hphi : (2 * m).totient = m := by omega
  obtain ⟨k, b, hodd, hmb⟩ := Nat.exists_eq_two_pow_mul_odd hmpos.ne'
  have hcop : (2 ^ (k + 1)).Coprime b :=
    (Nat.coprime_two_left.mpr hodd).pow_left _
  have hdouble : 2 * m = 2 ^ (k + 1) * b := by rw [hmb, pow_succ', mul_assoc]
  rw [hdouble, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two,
    hmb] at hphi
  have hbphi : b.totient = b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
    simpa using hphi
  have hb : b = 1 := by
    have hbpos : 0 < b := by obtain ⟨u, hu⟩ := hodd; omega
    by_contra h
    exact (Nat.totient_lt b (by omega)).ne hbphi
  have hm2 : m = 2 ^ k := by simpa [hb] using hmb
  have hmersenne : (2 ^ (k + 1) - 1).Prime := by
    simpa only [hm2, pow_succ'] using hp
  have hnotone : k + 1 ≠ 1 := by
    rintro h
    rw [h] at hmersenne
    exact Nat.not_prime_one (by simpa only [pow_one] using hmersenne)
  exact ⟨k + 1, (Nat.prime_of_pow_sub_one_prime hnotone hmersenne).2, by simpa using hm2⟩

/-- The divisors of a proper divisor b already account for b in the sum of
the totients of the divisors of m. The term at m is additional. -/
private theorem totient_add_divisor_le {m b : ℕ} (hm : 0 < m) (hd : b ∣ m) (hlt : b < m) :
    m.totient + b ≤ m := by
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hd hm
  have hnot : m ∉ b.divisors := fun h =>
    hlt.not_ge (Nat.le_of_dvd hbpos (Nat.dvd_of_mem_divisors h))
  have sub : insert m b.divisors ⊆ m.divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hib
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hib).trans hd, hm.ne'⟩
  have bound : (insert m b.divisors).sum Nat.totient ≤ m.divisors.sum Nat.totient :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_insert hnot, Nat.sum_totient] using bound

/-- A square neighbour forces m to be prime: otherwise its largest proper
divisor would already exceed the whole deficit m - φ(m). -/
theorem square_neighbour {m r : ℕ} (hm : T m) (hr : r.Prime) (hmod : r % 4 = 3)
    (hsquare : 2 * m - 1 = r ^ 2) : m = 5 := by
  obtain ⟨hmpos, heq⟩ := hm
  have doubled : 2 * m = r ^ 2 + 1 := by omega
  have modd : Odd m := by
    obtain ⟨u, hru⟩ : ∃ u : ℕ, r = 4 * u + 3 := ⟨r / 4, by omega⟩
    rw [hru] at doubled
    exact ⟨4 * u ^ 2 + 6 * u + 2, by nlinarith⟩
  rw [hsquare, Nat.totient_prime_pow_succ hr 1, pow_one, Nat.totient_two_mul_of_odd modd] at heq
  have rid : r * (r - 1) + r = r ^ 2 := by
    calc
      r * (r - 1) + r = r * ((r - 1) + 1) := by ring
      _ = r ^ 2 := by rw [Nat.sub_add_cancel hr.one_le, pow_two]
  have deficit : 2 * m + 1 = 2 * m.totient + r := by omega
  have hm2 : 1 < m := by nlinarith [Nat.pow_le_pow_left (by omega : 3 ≤ r) 2]
  have mprime : m.Prime := by
    by_contra h
    let a := m.minFac
    let b := m / a
    have ha : 1 < a := (Nat.minFac_prime hm2.ne').one_lt
    have hab : a * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hbd : b ∣ m := ⟨a, hab.symm.trans (Nat.mul_comm a b)⟩
    have hblt : b < m := Nat.div_lt_self hmpos ha
    have hbound := totient_add_divisor_le hmpos hbd hblt
    have hsmall : 2 * b < r := by omega
    have habLe : a ≤ b := by
      have hs : a * a ≤ a * b := by
        calc
          a * a = a ^ 2 := (pow_two a).symm
          _ ≤ m := Nat.minFac_sq_le_self hmpos h
          _ = a * b := hab.symm
      exact Nat.le_of_mul_le_mul_left hs (by omega)
    have mLe : m ≤ b ^ 2 := by
      calc
        m = a * b := hab.symm
        _ ≤ b * b := Nat.mul_le_mul_right b habLe
        _ = b ^ 2 := (pow_two b).symm
    nlinarith [Nat.pow_le_pow_left hsmall.le 2]
  rw [Nat.totient_prime mprime] at deficit
  have : r = 3 := by omega
  subst r
  norm_num at doubled
  omega

private theorem totient_mult_bound (k n : ℕ) : (k * n).totient ≤ k * n.totient := by
  induction k using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases hd : p ∣ a * n
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- An odd prime factor of twice a candidate exceeds the base of its
    neighbouring prime power. -/
theorem odd_factor_gt_base {m r e p : ℕ} (hr : r.Prime) (he : 0 < e)
    (hm : 2 * m = r ^ e + 1)
    (hφ : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 * m) : r < p := by
  have hpm : p ∣ m := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
  obtain ⟨k, hk⟩ := hpm
  have hn : 2 * m = k * (2 * p) := by rw [hk]; ac_rfl
  have hbound := totient_mult_bound k (2 * p)
  rw [← hn, Nat.totient_two_mul_of_odd (hp.odd_of_ne_two hp2), Nat.totient_prime hp] at hbound
  set u := r ^ (e - 1) with hu
  have hpow : r ^ e = u * r := by
    rw [hu, ← pow_succ, Nat.sub_add_cancel he]
  rw [hpow] at hm
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_le
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hur : u * (r - 1) + u = u * r := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hr1]
  have hkp : k * (p - 1) + k = k * p := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hp1]
  have hm' : m = k * p := hk.trans (Nat.mul_comm p k)
  have hdef : 2 * k < u := by omega
  by_contra! hle
  have hlow := Nat.mul_le_mul_left (2 * k) hle
  have hhigh := Nat.mul_le_mul_right r hdef.le
  nlinarith

/-- Multiplication by r modulo r^e+1 has exact order 2e. -/
theorem twice_exp_dvd_totient {r e : ℕ} (hr : 1 < r) (he : 0 < e) :
    2 * e ∣ (r ^ e + 1).totient := by
  let n := r ^ e + 1
  let x : ZMod n := r
  have hn : 1 < n := by dsimp [n]; have := pow_pos (by omega : 0 < r) e; omega
  have : NeZero n := ⟨by omega⟩
  have hx : x ^ e = -1 := by
    apply eq_neg_of_add_eq_zero_left
    change (r : ZMod n) ^ e + 1 = 0
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add]
    exact ZMod.natCast_self n
  have hperiod : orderOf x ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hx]
    simp
  have hpos := Nat.pos_of_dvd_of_pos hperiod (by omega)
  have hexact : orderOf x = 2 * e := by
    by_contra h
    obtain ⟨k, hk⟩ := hperiod
    have hk2 : 2 ≤ k := by
      rcases k with _ | k
      · simp at hk; omega
      · rcases k with _ | k
        · simp at hk; omega
        · omega
    have hhalf : orderOf x ≤ e := by
      have := Nat.mul_le_mul_left (orderOf x) hk2
      omega
    have hlt : r ^ orderOf x < n :=
      Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) hhalf)
    have heq : r ^ orderOf x ≡ 1 [MOD n] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one, x] using pow_orderOf_eq_one x
    change r ^ orderOf x % n = 1 % n at heq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at heq
    exact (Nat.one_lt_pow (by omega) hr).ne' heq
  have hc : r.Coprime n := (Nat.coprime_pow_left_iff he _ _).mp (by
    dsimp [n]
    simp)
  let u := ZMod.unitOfCoprime r hc
  have hu : u ^ n.totient = 1 := by
    rw [← ZMod.card_units_eq_totient n]
    exact pow_card_eq_one
  rw [← hexact]
  apply orderOf_dvd_of_pow_eq_one
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime, x]
    using congrArg (fun a : (ZMod n)ˣ => (a : ZMod n)) hu

theorem mersenne_of_odd_exponent (r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3)
    (he : Odd e) (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ r ^ e + 1 → r < p) :
    ∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a := by
  have hd : r + 1 ∣ r ^ e + 1 := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow r 1
  have hpowers := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2)
    (Nat.succ_ne_zero r) (by
      intro p hp hpd
      by_contra hne
      have hbig := large p hp hne (hpd.trans hd)
      have hsmall := Nat.le_of_dvd (Nat.succ_pos r) hpd
      have hodd := hp.eq_two_or_odd.resolve_left hne
      omega)
  let a := (r + 1).primeFactorsList.length
  change r + 1 = 2 ^ a at hpowers
  have ha : a ≠ 1 := by
    intro hh
    rw [hh, pow_one] at hpowers
    omega
  have hr' : 2 ^ a - 1 = r := by omega
  exact ⟨a, (Nat.prime_of_pow_sub_one_prime ha (hr' ▸ hr)).2, hpowers⟩

/-- Every proper power-of-two divisor of a positive integer divides its totient.
For an even cofactor use the next power of two. For an odd cofactor greater
than one, the missing factor of two comes from its even totient. -/
private theorem proper_two_pow_dvd_totient {a n : ℕ} (ha : 0 < a)
    (hd : 2 ^ a ∣ n) (hlt : 2 ^ a < n) : 2 ^ a ∣ n.totient := by
  obtain ⟨b, rfl⟩ := hd
  have hb : 1 < b := by
    by_contra h
    exact hlt.not_ge (by simpa using Nat.mul_le_mul_left (2 ^ a) (Nat.le_of_not_gt h))
  rcases Nat.even_or_odd b with he | ho
  · have hd : 2 ^ (a + 1) ∣ 2 ^ a * b := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp he)
    have h := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
    simpa using h
  · have hc := (Nat.coprime_two_left.mpr ho).pow_left a
    have hb' : 2 < b := by obtain ⟨k, hk⟩ := ho; omega
    have hdiv := even_iff_two_dvd.mp (Nat.totient_even hb')
    cases a with
    | zero => omega
    | succ k =>
      rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]
      simpa using Nat.mul_dvd_mul_left (2 ^ k) hdiv

/-- For odd e > 1, the Mersenne condition makes r+1 a proper power-of-two
divisor of N = r^e+1. The identity r·2φ(N) = (r−1)N + (r+1)
then forces 2(r+1) to divide r+1. -/
theorem no_odd_exponent (r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3)
    (he : 2 ≤ e) (odd : Odd e) (hmers : ∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (r ^ e + 1).totient) : False := by
  obtain ⟨a, ha, hpow⟩ := hmers
  have hd : r + 1 ∣ r ^ e + 1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow r 1
  have hlt : r + 1 < r ^ e + 1 := by
    have h := Nat.pow_lt_pow_right hr.one_lt (show 1 < e by omega)
    rw [pow_one] at h
    omega
  have ht : r + 1 ∣ (r ^ e + 1).totient := by
    rw [hpow] at hd hlt ⊢
    exact proper_two_pow_dvd_totient ha.pos hd hlt
  have ident : r * (2 * (r ^ e + 1).totient) = (r - 1) * (r ^ e + 1) + (r + 1) := by
    have hp : r * r ^ (e - 1) = r ^ e := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [← eqn]
    nlinarith [Nat.sub_add_cancel hr.one_le, congrArg (fun x => x * (r - 1)) hp]
  have left : 2 * (r + 1) ∣ r * (2 * (r ^ e + 1).totient) :=
    dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ ht) _
  have right : 2 * (r + 1) ∣ (r - 1) * (r ^ e + 1) :=
    Nat.mul_dvd_mul (by omega) hd
  rw [ident] at left
  have := Nat.le_of_dvd (Nat.succ_pos r) ((Nat.dvd_add_right right).mp left)
  omega

/-- For a squarefree number prime to three, each prime contributes either
zero or one modulo three to the product giving its totient. -/
private theorem totient_mod_three (n : ℕ) (sq : Squarefree n) (h3 : ¬ 3 ∣ n) :
    n.totient % 3 ≠ 2 := by
  induction n using induction_on_primes with
  | zero => simp at h3
  | one => decide
  | prime_mul p k hp ih =>
    have hpk : ¬ p ∣ k := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp sq p hp (mul_dvd_mul dvd_rfl h)
    have hp3 : ¬ 3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h k)
    have hk3 : ¬ 3 ∣ k := fun h => h3 (dvd_mul_of_dvd_right h p)
    have sqk : Squarefree k := fun a ha => sq a (ha.trans (dvd_mul_left k p))
    have ht := ih sqk hk3
    have := hp.two_le
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpk, Nat.mul_mod]
    rcases (show (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 by omega) with h | h <;>
      simp [h, ht]

private theorem even_power_mod {r e k : ℕ} (ev : Even e) (h : r * r ≡ 1 [MOD k]) :
    r ^ e ≡ 1 [MOD k] := by
  obtain ⟨t, rfl⟩ := ev
  rw [← two_mul, pow_mul, pow_two]
  simpa only [one_pow] using h.pow t

/-- For an even exponent the entire even neighbour is squarefree. A repeated
prime would divide both that neighbour and its totient, hence also r+1. -/
theorem even_neighbour_squarefree (m r e : ℕ) (hr : r.Prime) (he : 4 ≤ e)
    (ev : Even e) (hm : 2 * m = r ^ e + 1)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p) :
    Squarefree (2 * m) := by
  have odd : Odd r := hr.odd_of_ne_two (by
    rintro rfl
    have : 2 ∣ 2 ^ e := dvd_pow_self _ (by omega)
    omega)
  have rmod : r * r ≡ 1 [MOD 4] := by
    obtain ⟨k, hk⟩ := odd
    change r * r % 4 = 1
    rw [Nat.mul_mod]
    rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with h | h <;> rw [h]
  have emod := even_power_mod ev rmod
  change r ^ e % 4 = 1 at emod
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hd : p ∣ 2 * m := (dvd_mul_right p p).trans hsq
  have ht : p ∣ (2 * m).totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hsq)
    rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]
    exact dvd_mul_right _ _
  have hpow : r * r ^ (e - 1) = r ^ e := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
  have hid : (2 * m) * (r - 1) + (r + 1) = r * (2 * (2 * m).totient) := by
    rw [← eqn, hm, ← hpow]
    have h₁ := Nat.sub_add_cancel hr.one_le
    generalize r - 1 = u at h₁ ⊢
    rw [← h₁]
    ring
  have hdiv : p ∣ r + 1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (r - 1))).mp
    rw [hid]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht 2) r
  have lt := large p hp hp2 hd
  have le := Nat.le_of_dvd (Nat.succ_pos r) hdiv
  obtain ⟨a, ha⟩ := odd
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two hp2
  omega

theorem squarefree_and_mod (m r e : ℕ) (hr : r.Prime) (he : 4 ≤ e) (ev : Even e)
    (hm : 2 * m = r ^ e + 1)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p) :
    Squarefree m ∧ r % 3 ≠ 2 := by
  have sq := even_neighbour_squarefree m r e hr he ev hm eqn large
  refine ⟨fun a ha => sq a (ha.trans (dvd_mul_left m 2)), ?_⟩
  intro bad
  have hmod : r * r ≡ 1 [MOD 3] := by
    change r * r % 3 = 1
    rw [Nat.mul_mod, bad]
  have powmod := even_power_mod ev hmod
  change r ^ e % 3 = 1 at powmod
  have ht := totient_mod_three _ sq (by omega)
  have hpow : r * r ^ (e - 1) = r ^ e := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
  rw [← hpow, Nat.mul_mod, bad] at powmod
  have hmod' : (r ^ (e - 1) * (r - 1)) % 3 = 2 := by
    rw [Nat.mul_mod, show (r - 1) % 3 = 1 by omega, mul_one, Nat.mod_mod]
    omega
  omega

/-- With two distinct prime factors, the totient equation determines their sum.
Both factors are at least r+2, so their product is too large for that sum. -/
theorem not_semiprime (m r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3) (he : 4 ≤ e)
    (hm : 2 * m = r ^ e + 1) (odd : Odd m) (sf : Squarefree m)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p) :
    ¬m.Prime ∧ ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  let u := r ^ (e - 1)
  have hu : r ^ 3 ≤ u := Nat.pow_le_pow_right hr.pos (by omega)
  have hr3 : 3 ≤ r := by omega
  have hu3 : 3 < u := lt_of_lt_of_le (by
    exact lt_of_lt_of_le (by decide : 3 < 3 ^ 3) (Nat.pow_le_pow_left hr3 3)) hu
  have prod : 2 * m = u * r + 1 := by
    rw [hm, show u * r = r ^ e by
      unfold u
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  have split : u * (r - 1) + u = u * r := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.one_le]
  rw [Nat.totient_two_mul_of_odd odd] at eqn
  have deficit : 2 * m + 1 = 2 * m.totient + u := by
    change u * (r - 1) + 2 = _ at eqn
    omega
  constructor
  · intro hp
    rw [Nat.totient_prime hp] at deficit
    omega
  · rintro ⟨p, q, hp, hq, hpq⟩
    have gap (a : ℕ) (ha : a.Prime) (hd : a ∣ m) : r + 2 ≤ a := by
      have ne : a ≠ 2 := by
        intro h
        subst a
        obtain ⟨k, hk⟩ := odd
        omega
      have gt := large a ha ne (hd.trans (dvd_mul_left m 2))
      obtain ⟨k, hk⟩ := ha.odd_of_ne_two ne
      omega
    have gp := gap p hp ⟨q, hpq⟩
    have gq := gap q hq ⟨p, hpq.trans (mul_comm p q)⟩
    have ne : p ≠ q := by
      rintro rfl
      exact hp.not_isUnit (sf p (hpq ▸ dvd_rfl))
    rw [hpq, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr ne),
      Nat.totient_prime hp, Nat.totient_prime hq] at deficit
    have sum : 2 * (p + q) = u + 1 := by
      have mul : p * q = (p - 1 + 1) * (q - 1 + 1) := by
        rw [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hq.one_le]
      nlinarith [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hq.one_le]
    have bound : (r + 2) * (p + q) ≤ p * q + (r + 2)^2 := by
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le gp
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le gq
      rw [ha, hb]
      nlinarith [Nat.zero_le (a * b)]
    have upper : 2 * u ≤ 2 * r^2 + 7 * r + 7 := by
      nlinarith [congrArg (fun x => (r + 2) * x) sum]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr3
    rw [hk] at hu upper
    nlinarith [Nat.zero_le (k ^ 3)]

theorem odd_half_of_even_exponent {m r e : ℕ} (hmod : r % 4 = 3)
    (ev : Even e) (hm : 2 * m = r ^ e + 1) : Odd m := by
  obtain ⟨k, hk⟩ := ev
  have hr : r ≡ 3 [MOD 4] := hmod
  have sq : r ^ 2 ≡ 1 [MOD 4] := (hr.pow 2).trans (by decide)
  have h := sq.pow k
  rw [← pow_mul, one_pow, two_mul, ← hk] at h
  change r ^ e % 4 = 1 at h
  rw [Nat.odd_iff]
  omega

/-- Three nontrivial odd coprime factors force eight to divide the totient.
For even e, reducing the defining equation modulo sixteen now fixes r mod 16. -/
private theorem base_residue {r e : ℕ} (hmod : r % 4 = 3) (he : 4 ≤ e)
    (ev : Even e) (hd : 16 ∣ r ^ (e - 1) * (r - 1) + 2) : r % 16 = 11 := by
  obtain ⟨k, hk⟩ : ∃ k, e - 1 = 2 * k + 1 := ⟨(e - 2) / 2, by rw [Nat.even_iff] at ev; omega⟩
  have sq : r ^ 2 ≡ 1 [MOD 8] := by
    have t : r % 8 = 3 ∨ r % 8 = 7 := by omega
    rcases t with h|h
    · exact ((show r ≡ 3 [MOD 8] from h).pow 2).trans (by decide)
    · exact ((show r ≡ 7 [MOD 8] from h).pow 2).trans (by decide)
  have h := (sq.pow k).mul_right r
  rw [← pow_mul, ← pow_succ, ← hk, one_pow, one_mul] at h
  change r ^ (e - 1) % 8 = r % 8 at h
  have z := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mul_mod] at z
  have vals : ∀ a b c : Fin 16, a.val % 4 = 3 → b.val % 8 = a.val % 8 →
      c.val + 1 = a.val → (b.val * c.val % 16 + 2 % 16) % 16 = 0 → a.val = 11 := by
    decide
  exact vals ⟨r % 16, by omega⟩ ⟨r ^ (e - 1) % 16, by omega⟩
    ⟨(r - 1) % 16, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) z

/-- Extract three prime divisors. Reduction modulo three forces another
nontrivial factor, so the fourth power is already too small. -/
theorem four_factors (m r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3)
    (he : 4 ≤ e) (ev : Even e) (hm : 2 * m = r ^ e + 1) (odd : Odd m)
    (sf : Squarefree m) (hthree : r % 3 ≠ 2)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p)
    (four : 4 * e ∣ r ^ (e - 1) * (r - 1) + 2)
    (np : ¬m.Prime) (ns : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q) :
    r % 48 = 43 ∧ 8 ≤ e ∧ ¬3 ∣ e ∧
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) ∧
    ∃ p q t u : ℕ, p.Prime ∧ q.Prime ∧ t.Prime ∧ u.Prime ∧ p*q*t*u ∣ m := by
  have mp : 1 < m := by have := Nat.one_lt_pow (by omega : e ≠ 0) hr.one_lt; omega
  have big (p : ℕ) (hp : p.Prime) (d : p ∣ m) : r < p := by
    have ne : p ≠ 2 := by
      intro h
      subst p
      rw [Nat.odd_iff] at odd
      omega
    exact large p hp ne (dvd_mul_of_dvd_right d 2)
  obtain ⟨p, hp, a, ha⟩ := Nat.exists_prime_and_dvd mp.ne'
  have da : a ∣ m := ⟨p, by rw [ha, mul_comm]⟩
  have ap := Nat.pos_of_dvd_of_pos da (by omega : 0 < m)
  obtain ⟨q, hq, b, hb⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 from by
    intro h; rw [h, mul_one] at ha; exact np (ha.symm ▸ hp))
  have db : b ∣ m := (show b ∣ a from ⟨q, by rw [hb, mul_comm]⟩).trans da
  have bp := Nat.pos_of_dvd_of_pos db (by omega : 0 < m)
  have bn : b ≠ 1 := by
    intro h; rw [h, mul_one] at hb; exact ns ⟨p,q,hp,hq,by rw [ha,hb]⟩
  obtain ⟨t, ht, c, hc⟩ := Nat.exists_prime_and_dvd bn
  have dp : p ∣ m := ⟨a,ha⟩
  have dq : q ∣ m := (show q ∣ a from ⟨b,hb⟩).trans da
  have dt : t ∣ m := (show t ∣ b from ⟨c,hc⟩).trans db
  have lp := big p hp dp
  have lq := big q hq dq
  have lt' := big t ht dt
  have tb := Nat.le_of_dvd bp (show t ∣ b from ⟨c,hc⟩)
  have div8 : 8 ∣ m.totient := by
    have ca := Nat.coprime_of_squarefree_mul (show Squarefree (p*a) by rwa [← ha])
    have cb := Nat.coprime_of_squarefree_mul (show Squarefree (q*b) by
      rw [← hb]
      exact fun x hx => sf x (hx.trans da))
    rw [ha, Nat.totient_mul ca, hb, Nat.totient_mul cb]
    exact mul_dvd_mul (Nat.totient_even (by omega : 2 < p)).two_dvd
      (mul_dvd_mul (Nat.totient_even (by omega : 2 < q)).two_dvd
        (Nat.totient_even (by omega : 2 < b)).two_dvd)
  rw [Nat.totient_two_mul_of_odd odd] at eqn
  have mod16 := base_residue hmod he ev (by rw [eqn]; exact mul_dvd_mul_left 2 div8)
  have r3 : r % 3 = 1 := by
    have nd : ¬3 ∣ r := fun h => ((Nat.dvd_prime hr).mp h).elim (by omega) (by omega)
    omega
  have m3 : m % 3 = 1 := by
    have h := (show r ≡ 1 [MOD 3] from r3).pow e
    rw [one_pow] at h
    change r ^ e % 3 = 1 at h
    omega
  have nd : ¬3 ∣ r ^ (e - 1) * (r - 1) + 2 := by
    have h := dvd_mul_of_dvd_right (by omega : 3 ∣ r - 1) (r ^ (e - 1))
    omega
  have ne3 : ¬3 ∣ e := fun h => nd ((dvd_mul_of_dvd_right h 4).trans four)
  have residue (v : ℕ) (hv : v.Prime) (dv : v ∣ m) : v % 3 = 2 := by
    have h0 : ¬3 ∣ v := fun h => (by have := h.trans dv; omega)
    have h1 : ¬3 ∣ v - 1 := by
      intro h
      have d := Nat.totient_dvd_of_dvd dv
      rw [Nat.totient_prime hv] at d
      exact nd (eqn.symm ▸ dvd_mul_of_dvd_right (h.trans d) 2)
    omega
  have cn : c ≠ 1 := by
    intro h
    have mm : m = p * (q * t) := by rw [ha,hb,hc,h,mul_one]
    have x : m ≡ 2 * (2 * 2) [MOD 3] := by
      rw [mm]
      exact (show p ≡ 2 [MOD 3] from residue p hp dp).mul
        ((show q ≡ 2 [MOD 3] from residue q hq dq).mul (residue t ht dt))
    change m % 3 = 2 at x
    omega
  obtain ⟨u, hu, du⟩ := Nat.exists_prime_and_dvd cn
  have prod : p*q*t*u ∣ m := by
    rw [ha,hb,hc,mul_assoc p q t,mul_assoc p (q*t) u,mul_assoc q t u]
    exact mul_dvd_mul_left p (mul_dvd_mul_left q (mul_dvd_mul_left t du))
  have lu := big u hu ((dvd_mul_left u (p*q*t)).trans prod)
  have low : r^4 ≤ m := by
    calc
      _ = r*r*r*r := by ring
      _ ≤ p*q*t*u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lp.le lq.le) lt'.le) lu.le
      _ ≤ m := Nat.le_of_dvd (by omega) prod
  have e4 : e ≠ 4 := by intro h; subst e; omega
  rw [Nat.even_iff] at ev
  exact ⟨by omega, by omega, ne3, residue, p,q,t,u,hp,hq,ht,hu,prod⟩

-- Congruences and squarefree products from the earlier even-exponent analysis.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/961c2ca1e02f2450932729505a647efdbaeb8b2a/reductions/oeis-a377142.R1.H1.R1.H2.R1.lean#L16-L109 (via LTS Wiki)
lemma four_dvd {m r e : ℕ} (hr : r % 48 = 43) (ev : Even e)
    (eq : 2*m = r^e+1)
    (big : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) : 4 ∣ e := by
  obtain ⟨d,hd⟩ := ev.two_dvd
  by_contra hn
  have ho : Odd d := by rw [Nat.odd_iff]; omega
  have h : r^2+1 ∣ 2*m := by
    rw [eq,hd,pow_mul]
    simpa using ho.nat_add_dvd_pow_add_pow (r^2) 1
  have hodd : Odd r := by rw [Nat.odd_iff]; omega
  have h2 : Odd (r^2) := hodd.pow
  rw [Nat.odd_iff] at h2
  let a := (r^2+1)/2
  have ha : 2*a=r^2+1 := by unfold a; omega
  rw [← ha] at h
  have da := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have h3 : r^2 % 3 = 1 := by
    have hmod : r ≡ 1 [MOD 3] := by simp only [Nat.ModEq]; omega
    simpa [Nat.ModEq] using hmod.pow 2
  have np : ¬ a.Prime := by
    intro hp
    have := (big a hp da).2
    omega
  have hl : 1 < a := by nlinarith [show 43 ≤ r by omega]
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd hl.ne'
  have nb : b ≠ 1 := by
    intro hi
    rw [hi,mul_one] at hb
    exact np (hb.symm ▸ hp)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd nb
  have dpq : p*q ∣ a := by rw [hb]; exact mul_dvd_mul_left p dq
  have lp := (big p hp (((dvd_mul_right p q).trans dpq).trans da)).1
  have lq := (big q hq (((dvd_mul_left q p).trans dpq).trans da)).1
  have := Nat.le_of_dvd (by omega : 0 < a) dpq
  nlinarith [Nat.mul_le_mul lp lq]

lemma progression {p r s d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : p ∣ r^(2^s*d)+1) : 2^(s+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  let x := (r : ZMod p)^d
  have hx : x^(2^s) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [mul_comm (2^s) d,pow_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_one] at hh
    exact hh
  have horder : orderOf x ∣ 2^(s+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,pow_mul,hx]
    norm_num
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp horder
  have hie : i = s+1 := by
    by_contra ne
    have hh : orderOf x ∣ 2^s := he ▸ pow_dvd_pow 2 (by omega : i ≤ s)
    exact ZMod.neg_one_ne_one (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hh))
  have hne : x ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : (2:ℕ)^s ≠ 0)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  rw [← hie,← he]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

lemma countFour {m p q t u : ℕ} (sf : Squarefree m)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hu : u.Prime)
    (h : p*q*t*u ∣ m) : 4 ≤ m.primeFactors.card := by
  have hm : m ≠ 0 := sf.ne_zero
  have len (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
    simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq
  have h₁ := hp.ne_zero
  have h₂ := hq.ne_zero
  have h₃ := ht.ne_zero
  have h₄ := hu.ne_zero
  obtain ⟨v,hv⟩ := h
  have hv0 : v ≠ 0 := by intro h; rw [h,mul_zero] at hv; contradiction
  change 4 ≤ m.primeFactorsList.toFinset.card
  rw [List.toFinset_card_of_nodup sf.nodup_primeFactorsList, hv,
    len _ v (by positivity) hv0,len _ u (by positivity) h₄,
    len _ t (by positivity) h₃, len p q h₁ h₂,
    Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq,
    Nat.primeFactorsList_prime ht,Nat.primeFactorsList_prime hu]
  simp

lemma squarefree_prod {m : ℕ} (sf : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p-1) := by
  rw [Nat.totient_eq_prod_factorization sf.ne_zero,Finsupp.prod]
  apply prod_congr (by rfl)
  intro p hp
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree sf h d]
  simp

-- Bound each next prime using the loss when p is replaced by p - 1.
private lemma lost_le (P : Finset ℕ) (q : ℕ) (h : ∀ p ∈ P, q ≤ p) :
    q * (∏ p ∈ P, p) ≤ q * (∏ p ∈ P, (p-1)) + P.card * (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have hxq := h x (mem_insert_self ..)
    have hi := ih (fun p hp => h p (mem_insert_of_mem hp))
    have ht : (∏ p ∈ P, (p-1)) ≤ (∏ p ∈ P, p) :=
      prod_le_prod' fun p _ => Nat.sub_le p 1
    rw [prod_insert hx, prod_insert hx, card_insert_of_notMem hx]
    nlinarith only [Nat.mul_le_mul_left x hi, Nat.mul_le_mul hxq ht,
      Nat.mul_le_mul_left (q * (∏ p ∈ P, (p-1))) (show x ≤ x - 1 + 1 by omega)]

-- A and B record products already removed, n and t the remaining products.
-- Keep the exact positive coefficient rB - (r-1)A of the next prime.
private lemma least_bound {q n t r A B k : ℕ} (hn : q ≤ n) (hp : 0 < n)
    (hr : 1 < r) (ht : t ≤ n) (hb : 1 ≤ B) (hba : B ≤ A)
    (hl : q * n ≤ q * t + k * n)
    (he : 2*r*B*t = 2*(r-1)*A*n + (r+1)) :
    q ≤ (k+1)*r*A ∧ (r-1)*A + 1 ≤ r*B ∧ (r*B - (r-1)*A)*q ≤ (k+1)*r*A := by
  have hgap : (r-1)*A + 1 ≤ r*B := by
    by_contra! hh
    have h := Nat.mul_le_mul (show r*B ≤ (r-1)*A by omega) ht
    nlinarith only [h, he]
  have small : q*(r+1) ≤ 2*r*B*n := by
    calc
      _ ≤ n*(2*r*B) := Nat.mul_le_mul hn
        (by nlinarith only [hr, Nat.mul_le_mul_left (2*r) hb])
      _ = _ := mul_comm ..
  suffices aux : (r*B - (r-1)*A)*q ≤ (k+1)*r*A by
    exact ⟨le_trans (Nat.le_mul_of_pos_left q (by omega)) aux, hgap, aux⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*n by omega)
  nlinarith only [Nat.mul_le_mul_left (2*r*B) hl, small,
    congrArg (q * ·) he, congrArg (· * (2*q*n)) (Nat.sub_add_cancel
      (show (r-1)*A ≤ r*B by omega)), Nat.mul_le_mul_left ((k+1)*r*2*n) hba]

private lemma peel {P : Finset ℕ} {r A B : ℕ} (hp : ∀ p ∈ P, 1 < p)
    (hr : 1 < r) (hb : 1 ≤ B) (hba : B ≤ A)
    (he : 2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p) + (r+1))
    (hn : P.Nonempty) :
    ∃ q ∈ P, q ≤ (P.card+1)*r*A ∧ (r-1)*A + 1 ≤ r*B ∧ (r*B - (r-1)*A)*q ≤ (P.card+1)*r*A ∧
      2*r*(B*(q-1))*(∏ p ∈ P.erase q, (p-1)) =
        2*(r-1)*(A*q)*(∏ p ∈ P.erase q, p) + (r+1) := by
  let q := P.min' hn
  have hq := P.min'_mem hn
  have po : 0 < ∏ p ∈ P, p := prod_pos fun p h => Nat.lt_trans Nat.zero_lt_one (hp p h)
  have hs := least_bound (Nat.le_of_dvd po (dvd_prod_of_mem (fun p => p) hq)) po hr
    (prod_le_prod' fun p _ => Nat.sub_le p 1) hb hba (lost_le P q (fun _ h => P.min'_le _ h)) he
  refine ⟨q,hq,hs.1,hs.2.1,hs.2.2,?_⟩
  rw [← mul_prod_erase _ (fun p => p-1) hq, ← mul_prod_erase _ (fun p => p) hq] at he
  dsimp [q] at *
  simpa only [mul_assoc] using he

-- Each removal at most squares the scaled prefix product C*A.
private lemma support_limit {r C : ℕ} (hr : 1 < r) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 1 < p) (hc : (P.card+1)*r ≤ C)
    (A B : ℕ) (hb : 1 ≤ B) (hba : B ≤ A)
    (he : 2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p) + (r+1)) :
    C * (A * (∏ p ∈ P, p)) ≤ (C*A)^(2^P.card) := by
  induction P using Finset.strongInductionOn generalizing A B with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨q,hq,lq,_,_,he'⟩ := peel hp hr hb hba he h
    have hq2 := hp q hq
    have hcard := card_erase_add_one hq
    have sub := ih (P.erase q) (erase_ssubset hq)
      (fun p h => hp p (mem_of_mem_erase h)) (le_trans
        (Nat.mul_le_mul_right r (by omega)) hc) (A*q) (B*(q-1))
      (Nat.mul_pos hb (by omega)) (Nat.mul_le_mul hba (Nat.sub_le ..)) he'
    rw [← mul_prod_erase _ (fun p => p) hq, ← mul_assoc A, ← hcard, pow_succ, mul_comm _ 2, pow_mul]
    apply sub.trans
    apply Nat.pow_le_pow_left
    have hq' : q ≤ C*A := lq.trans (Nat.mul_le_mul_right A hc)
    rw [sq, ← mul_assoc C]
    exact Nat.mul_le_mul_left _ hq'

-- For a nonempty prefix, B is 16 mod 24 and A is 1 or 17.
-- Thus rB - (r-1)A is positive and 22 mod 24.
private lemma keep_gap {r A B : ℕ} (hr : r % 48 = 43)
    (ha : A % 24 = 1 ∨ A % 24 = 17) (hb : B % 24 = 16)
    (h : (r-1)*A + 1 ≤ r*B) : 22 ≤ r*B - (r-1)*A := by
  have r₁ : r*B % 24 = 16 := by rw [Nat.mul_mod, show r%24=19 by omega, hb]
  have r₂ : (r-1)*A % 24 = 18 := by
    rw [Nat.mul_mod, show (r-1)%24=18 by omega]
    rcases ha with h|h <;> rw [h]
  omega

private lemma tight_tail {r : ℕ} (hr : r % 48 = 43) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p % 24 = 17) (hc : P.card ≤ 10)
    (A B L : ℕ) (ha : A % 24 = 1 ∨ A % 24 = 17)
    (hb : B % 24 = 16) (hba : B ≤ A) (hl : r*A ≤ 2*r^L)
    (he : 2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p) + (r+1)) :
    r*(A*(∏ p ∈ P, p)) ≤ 2*r^(L*2^P.card) := by
  induction P using Finset.strongInductionOn generalizing A B L with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · simpa [h] using hl
    obtain ⟨q,hq,_,gap,bd,he'⟩ := peel (fun p h => by have := hp p h; omega)
      (by omega) (by omega) hba he h
    have hgap := keep_gap hr ha hb gap
    have hq' : 2*q ≤ r*A := by
      have u := Nat.mul_le_mul_right q hgap
      have v := Nat.mul_le_mul_right (r*A) (show P.card+1 ≤ 11 by omega)
      rw [mul_assoc] at bd
      omega
    have hq'' : q ≤ r^L := by omega
    have la : r*(A*q) ≤ 2*r^(L*2) := by
      rw [pow_mul,sq,← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul hl hq''
    have mq := hp q hq
    have a' : (A*q)%24 = 1 ∨ (A*q)%24 = 17 := by
      rw [Nat.mul_mod,mq]
      rcases ha with a|a <;> rw [a] <;> decide
    have b' : (B*(q-1))%24 = 16 := by
      rw [Nat.mul_mod,hb,show (q-1)%24=16 by omega]
    have hcard := card_erase_add_one hq
    have sub := ih (P.erase q) (erase_ssubset hq)
      (fun p h => hp p (mem_of_mem_erase h)) (by omega) _ _ _ a' b'
      (Nat.mul_le_mul hba (Nat.sub_le ..)) la he'
    rw [← mul_prod_erase _ (fun p => p) hq,← mul_assoc A,← hcard,pow_succ',
      ← mul_assoc L]
    exact sub

-- The first difference is p-r. Control the first two primes together.
private lemma first_pair {r p q : ℕ} (hr : 43 ≤ r) (hp : r+22 ≤ p)
    (h : p ≤ 9*r) (h' : (p-r)*q ≤ 8*r*p) : p*q ≤ 2*r^3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ p by omega)
  rw [Nat.add_sub_cancel_left] at h'
  have hd : 22 ≤ d := by omega
  have sqb : 4*(r+d)^2 ≤ r^2*d := by
    by_cases hs : d ≤ 2*r
    · have x : 4*r + 16*d ≤ r*d := by nlinarith
      nlinarith only [Nat.mul_le_mul_left r x,Nat.mul_le_mul_left d hs]
    · have x : 4*r + 40*d ≤ r*d := by nlinarith
      nlinarith only [Nat.mul_le_mul_left r x,
        Nat.mul_le_mul_left d (show d ≤ 8*r by omega)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  nlinarith only [Nat.mul_le_mul_right (r+d) h', Nat.mul_le_mul_left r sqb]

-- Start the sharper tail estimate after two removals.
private lemma tight_cap {P : Finset ℕ} {r e : ℕ} (hr : r % 48 = 43)
    (hp : ∀ p ∈ P, r < p ∧ p % 24 = 17) (hc : 4 ≤ P.card) (hc8 : P.card ≤ 8)
    (he : 2*r*1*(∏ p ∈ P, (p-1)) = 2*(r-1)*1*(∏ p ∈ P, p) + (r+1))
    (eq : 2*(∏ p ∈ P, p) = r^e + 1) : e < 2^P.card := by
  have h : 1 < r := by omega
  have good (p) (h : p ∈ P) : 1 < p := by have := (hp p h).1; omega
  obtain ⟨p,hp₀,lp,_,_,h₁⟩ := peel good h le_rfl le_rfl he (card_pos.mp (by omega))
  simp only [one_mul,mul_one] at h₁ lp
  have cp := card_erase_add_one hp₀
  have g₁ (v) (hv : v ∈ P.erase p) := good v (mem_of_mem_erase hv)
  obtain ⟨p₀,mp⟩ := hp p hp₀
  obtain ⟨q,hq,_,_,lq,h₂⟩ := peel g₁ h (by omega) (Nat.sub_le ..) h₁ (card_pos.mp (by omega))
  rw [cp, show r*(p-1)-(r-1)*p=p-r by
    rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]
    have := Nat.le_mul_of_pos_left p (show 0 < r by omega)
    omega] at lq
  have lpq := first_pair (show 43 ≤ r by omega) (show r+22 ≤ p by omega)
    (lp.trans (Nat.mul_le_mul_right _ (by omega)))
    (lq.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc8)))
  have cq := card_erase_add_one hq
  have mq := (hp q (mem_of_mem_erase hq)).2
  have a₂ : p*q%24 = 1 := by rw [Nat.mul_mod,mp,mq]
  have b₂ : (p-1)*(q-1)%24 = 16 := by
    rw [Nat.mul_mod,show (p-1)%24=16 by omega,show (q-1)%24=16 by omega]
  have qq : r*(p*q) ≤ 2*r^4 := by nlinarith only [Nat.mul_le_mul_left r lpq]
  have z := tight_tail hr _ (fun v hv => (hp v (mem_of_mem_erase (mem_of_mem_erase hv))).2)
    (by omega) _ _ _ (Or.inl a₂) b₂ (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)) qq h₂
  rw [← cp, ← cq, pow_succ', pow_succ' 2 (P.erase p |>.erase q).card, ← mul_assoc (2:ℕ) 2]
  rw [← mul_prod_erase _ (fun p => p) hp₀, ← mul_prod_erase _ (fun p => p) hq,
    ← mul_assoc p] at eq
  apply (Nat.pow_lt_pow_iff_right h).mp
  change r^e < r^(4*2^((P.erase p).erase q).card)
  have := Nat.mul_le_mul_right (p*q*(∏ v ∈ (P.erase p).erase q, v)) (show 4 ≤ r by omega)
  omega
private lemma cap {P : Finset ℕ} {r e : ℕ} (hr : 1 < r)
    (hp : ∀ p ∈ P, 1 < p)
    (he : 2*r*1*(∏ p ∈ P, (p-1)) = 2*(r-1)*1*(∏ p ∈ P, p) + (r+1))
    (eq : 2*(∏ p ∈ P, p) = r^e + 1) :
    e < (P.card+1)*2^P.card := by
  have h := support_limit hr P hp le_rfl 1 1 le_rfl le_rfl he
  simp only [one_mul,mul_one] at h
  have hb : P.card+1 ≤ r^P.card :=
    le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left hr _)
  apply (Nat.pow_lt_pow_iff_right hr).mp
  rw [pow_mul, pow_succ r P.card]
  refine lt_of_lt_of_le ?_ (h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right r hb) _))
  have := Nat.mul_le_mul_right (∏ p ∈ P, p) (show 2 ≤ (P.card+1)*r by
    exact le_trans hr (Nat.le_mul_of_pos_left _ (by omega)))
  omega

-- First-order expansion modulo 9 about factors congruent to -1 mod 3.
private lemma mod_product (P : Finset ℕ) (hp : ∀ p ∈ P, p % 3 = 2) :
    ((∏ p ∈ P, p : ℕ) : ℤ) ≡ (-1)^P.card [ZMOD 3] ∧
    2*((∏ p ∈ P, (p-1) : ℕ) : ℤ) ≡
      2^P.card * (((∏ p ∈ P, p : ℕ) : ℤ) + (-1)^P.card) [ZMOD 9] := by
  induction P using Finset.induction_on with
  | empty => norm_num
  | @insert x P hx ih =>
    obtain ⟨a,b⟩ := ih (fun p h => hp p (mem_insert_of_mem h))
    have hx' := hp x (mem_insert_self ..)
    have hx3 : (x : ℤ) ≡ -1 [ZMOD 3] := by rw [Int.ModEq]; omega
    rw [prod_insert hx,prod_insert hx,card_insert_of_notMem hx,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ x by omega),Nat.cast_one,pow_succ,pow_succ]
    constructor
    · rw [mul_comm _ (-1 : ℤ)]
      exact hx3.mul a
    rw [Int.modEq_iff_dvd] at a b hx3 ⊢
    convert dvd_add (dvd_mul_of_dvd_right b ((x:ℤ)-1))
      (dvd_mul_of_dvd_left (mul_dvd_mul hx3 a) ((2:ℤ)^P.card)) using 1
    · rfl
    ring

private lemma support_even {P : Finset ℕ} {r e : ℕ} (hr : r % 48 = 43)
    (hp : ∀ p ∈ P, p % 3 = 2)
    (eq : 2*(∏ p ∈ P, p) = r^e + 1) : Even P.card := by
  have h := (mod_product P hp).1
  have hr3 : r ≡ 1 [MOD 3] := by rw [Nat.ModEq]; omega
  have hv : r^e ≡ 1 [MOD 3] := by simpa using hr3.pow e
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  rw [ho.neg_one_pow,Int.ModEq] at h
  rw [Nat.ModEq] at hv
  omega

private lemma mod_power (x : ℤ) (h : x ≡ 1 [ZMOD 3]) (e : ℕ) :
    x^e ≡ 1 + e*(x-1) [ZMOD 9] := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply (ih.mul_right x).trans
    rw [Int.modEq_iff_dvd] at h ⊢
    convert dvd_mul_of_dvd_right (mul_dvd_mul h h) (-(n:ℤ)) using 1
    all_goals try rfl
    simp only [Nat.cast_succ]
    ring

private lemma residue_nine {P : Finset ℕ} {r e : ℕ} (hr : r % 48 = 43)
    (hp : ∀ p ∈ P, p % 3 = 2)
    (eq : 2*(∏ p ∈ P, p) = r^e + 1)
    (he : r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))) :
    (2-(e:ℤ))*((r:ℤ)-1) ≡ 6*P.card [ZMOD 9] := by
  have even := support_even hr hp eq
  have a := (mod_product P hp).2
  rw [even.neg_one_pow] at a
  have r3 : (r:ℤ) ≡ 1 [ZMOD 3] := by rw [Int.ModEq]; omega
  have b := mod_power r r3 e
  have c : (2:ℤ)^P.card ≡ 1+6*(P.card:ℤ) [ZMOD 9] := by
    obtain ⟨l,hl⟩ := even
    rw [hl, ← two_mul, pow_mul]
    have := mod_power 4 (by decide) l
    change 4^l ≡ _ [ZMOD 9]
    rw [Int.ModEq] at this ⊢
    push_cast
    omega
  have d : (r:ℤ)^(e-1)*((r:ℤ)-1) ≡ (r:ℤ)-1 [ZMOD 9] := by
    have hr' : (r:ℤ)^(e-1) ≡ 1 [ZMOD 3] := by simpa using r3.pow (e-1)
    rw [Int.modEq_iff_dvd] at r3 hr' ⊢
    convert dvd_neg.mpr (mul_dvd_mul hr' r3) using 1
    all_goals try rfl
    ring
  have g : (2:ℤ)*((∏ p ∈ P, p : ℕ) : ℤ) = (r:ℤ)^e + 1 := by exact_mod_cast eq
  have f : (r:ℤ)^(e-1)*((r:ℤ)-1)+2 = 2*((∏ p ∈ P, (p-1) : ℕ) : ℤ) := by
    have := show 1 ≤ r by omega
    exact_mod_cast he
  have mm : ((∏ p ∈ P, p : ℕ) : ℤ) ≡ 1 [ZMOD 3] := by
    simpa [even.neg_one_pow] using (mod_product P hp).1
  have z := a.trans (c.mul_right _)
  have y : (1+6*(P.card:ℤ))*(((∏ p ∈ P, p : ℕ) : ℤ)+1) ≡
      ((∏ p ∈ P, p : ℕ) : ℤ)+1+12*(P.card:ℤ) [ZMOD 9] := by
    rw [Int.modEq_iff_dvd] at mm ⊢
    convert dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (3:ℤ)) mm) (2*(P.card:ℤ)) using 1
    all_goals try rfl
    ring
  have w := z.trans y
  rw [← f] at w
  rw [Int.modEq_iff_dvd] at b d w ⊢
  obtain ⟨i, hi⟩ := b
  obtain ⟨j, hj⟩ := d
  obtain ⟨k, hk⟩ := w
  refine ⟨2*k-2*j+i-2*P.card, ?_⟩
  linear_combination 2*hk - 2*hj + hi - g

-- With four factors only e = 8 is left, incompatible with the mod 9 identity.
private lemma six_le {P : Finset ℕ} {r e : ℕ}
    (hr : r % 48 = 43) (hp : ∀ p ∈ P, r < p ∧ p % 24 = 17)
    (hc : 4 ≤ P.card) (hv : Even P.card)
    (h8 : 8 ≤ e) (h4 : 4 ∣ e) (nd : ¬ 3 ∣ e)
    (hn : (2-(e:ℤ))*((r:ℤ)-1) ≡ 6*P.card [ZMOD 9])
    (he : 2*r*1*(∏ p ∈ P, (p-1)) = 2*(r-1)*1*(∏ p ∈ P, p) + (r+1))
    (eq : 2*(∏ p ∈ P, p) = r^e + 1) : 6 ≤ P.card := by
  rw [Nat.even_iff] at hv
  by_contra! h
  have hc4 : P.card = 4 := by omega
  have he16 := tight_cap hr hp hc (by omega) he eq
  rw [hc4] at he16
  have he8 : e = 8 := by omega
  rw [Int.ModEq, he8, hc4] at hn
  norm_num at hn
  omega

private lemma unfold_phi {P : Finset ℕ} {r e : ℕ}
    (hr : 1 < r) (he : 0 < e) (eq : 2*(∏ p ∈ P, p) = r^e + 1)
    (h : r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))) :
    2*r*1*(∏ p ∈ P, (p-1)) = 2*(r-1)*1*(∏ p ∈ P, p) + (r+1) := by
  have pow : r^(e-1)*r = r^e := by rw [← pow_succ, Nat.sub_add_cancel he]
  nlinarith only [congrArg (r * ·) h, congrArg ((r-1) * ·) eq,
    congrArg (· * (r-1)) pow, show r-1+1=r by omega]

private lemma more_degree {r e : ℕ} {P : Finset ℕ} (hr : 1 < r) (he : 0 < e)
    (hp : ∀ p ∈ P, r < p) (eq : 2*(∏ p ∈ P, p) = r^e + 1) :
    P.card < e := by
  have hl : r^P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact prod_le_prod' fun p h => (hp p h).le
  have h := Nat.one_lt_pow he.ne' hr
  apply (Nat.pow_lt_pow_iff_right hr).mp
  omega

private lemma eight_residue {r e : ℕ} (hr : r%48=43) (h4 : 4 ∣ e) (nd : ¬3 ∣ e)
    (hn : (2-(e:ℤ))*((r:ℤ)-1) ≡ 6*(8:ℕ) [ZMOD 9]) :
    e % 12 = 4 ∧ r % 9 = 4 := by
  rcases (show r % 9 = 1 ∨ r % 9 = 4 ∨ r % 9 = 7 by omega) with h|h|h
  · have m : (r:ℤ)-1 ≡ 0 [ZMOD 9] := by rw [Int.ModEq]; omega
    have z := (m.mul_left (2-(e:ℤ))).symm.trans hn
    norm_num [Int.ModEq] at z
  · have m : (r:ℤ)-1 ≡ 3 [ZMOD 9] := by rw [Int.ModEq]; omega
    have z := (m.mul_left (2-(e:ℤ))).symm.trans hn
    rw [Int.ModEq] at z
    omega
  · have m : (r:ℤ)-1 ≡ 6 [ZMOD 9] := by rw [Int.ModEq]; omega
    have z := (m.mul_left (2-(e:ℤ))).symm.trans hn
    rw [Int.ModEq] at z
    omega

/-- Six primes leave just nine exponents. -/
def H1 : Prop :=
  ¬ ∃ (r e : ℕ) (P : Finset ℕ), r.Prime ∧ r % 48 = 43 ∧ P.card = 6 ∧
    e ∈ ({8,16,20,28,32,40,44,52,56} : Finset ℕ) ∧
    (2-(e:ℤ))*((r:ℤ)-1) ≡ 6*P.card [ZMOD 9] ∧
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 24 = 17 ∧
      ∀ s : ℕ, 2^s ∣ e → 2^(s+1) ∣ p-1) ∧
    4*e ∣ r^(e-1)*(r-1)+2 ∧
    2*(∏ p ∈ P, p) = r^e+1 ∧
    r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))

/-- Eight primes require e = 4 mod 12 and r = 4 mod 9. -/
def H2 : Prop :=
  ¬ ∃ (r e : ℕ) (P : Finset ℕ), r.Prime ∧ r % 48 = 43 ∧ P.card = 8 ∧
    8 < e ∧ e < 256 ∧ e % 12 = 4 ∧ r % 9 = 4 ∧
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 24 = 17 ∧
      ∀ s : ℕ, 2^s ∣ e → 2^(s+1) ∣ p-1) ∧
    4*e ∣ r^(e-1)*(r-1)+2 ∧
    2*(∏ p ∈ P, p) = r^e+1 ∧
    r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))

/-- Larger even supports have a finite window of exponents for each size. -/
def H3 : Prop :=
  ¬ ∃ (r e : ℕ) (P : Finset ℕ), r.Prime ∧ r % 48 = 43 ∧ 10 ≤ P.card ∧
    Even P.card ∧ P.card < e ∧ e < (P.card+1)*2^P.card ∧ 4 ∣ e ∧ ¬3 ∣ e ∧
    (2-(e:ℤ))*((r:ℤ)-1) ≡ 6*P.card [ZMOD 9] ∧
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 24 = 17 ∧
      ∀ s : ℕ, 2^s ∣ e → 2^(s+1) ∣ p-1) ∧
    4*e ∣ r^(e-1)*(r-1)+2 ∧
    2*(∏ p ∈ P, p) = r^e+1 ∧
    r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))

-- Start with the earlier case split and continue past four factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/961c2ca1e02f2450932729505a647efdbaeb8b2a/reductions/oeis-a377142.R1.H1.R1.lean#L558-L599 (via LTS Wiki)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a377142_R1.H1 := by
  intro h₆ h₈ h₁₀ m hm
  obtain ⟨r, e, hr, hmod, he, hn⟩ := structureBound m hm
  by_cases h : e = 1
  · have hnprime : (2 * m - 1).Prime := by simpa [hn, h] using hr
    obtain ⟨q, hq, hm2⟩ := prime_neighbour hm hnprime
    exact ⟨2, q, Nat.prime_two, hq, hm2⟩
  · by_cases hs : e = 2
    · have hm5 := square_neighbour hm hr hmod (by simpa [hs] using hn)
      exact ⟨5, 2, by decide, by decide, by simpa using hm5⟩
    · have hpos := hm.1
      have doubled : 2 * m = r ^ e + 1 := by omega
      have eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient := by
        rw [← Nat.totient_prime_pow hr he, ← hn]
        exact hm.2
      have large (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 * m) : r < p :=
        odd_factor_gt_base hr he doubled eqn hp hp2 hd
      have orderBound := twice_exp_dvd_totient hr.one_lt he
      rw [← doubled] at orderBound
      have four : 4 * e ∣ r ^ (e - 1) * (r - 1) + 2 := by
        rw [eqn]
        simpa [← mul_assoc] using Nat.mul_dvd_mul_left 2 orderBound
      have ev : Even e := by
        apply Nat.not_odd_iff_even.mp
        intro odd
        have mers := mersenne_of_odd_exponent r e hr hmod odd (by rwa [← doubled])
        exact no_odd_exponent r e hr hmod (by omega) odd mers (by rwa [← doubled])
      have ge : 4 ≤ e := by rw [Nat.even_iff] at ev; omega
      have odd := odd_half_of_even_exponent hmod ev doubled
      obtain ⟨sf, mod3⟩ := squarefree_and_mod m r e hr ge ev doubled eqn large
      obtain ⟨np, ns⟩ := not_semiprime m r e hr hmod ge doubled odd sf eqn large
      obtain ⟨mod48, bound, nd, residues, factors⟩ :=
        four_factors m r e hr hmod ge ev doubled odd sf mod3 eqn large four np ns

      have big (p : ℕ) (hp : p.Prime) (dp : p ∣ m) : r < p ∧ p % 3 = 2 := by
        have ne : p ≠ 2 := by
          intro h
          subst p
          rw [Nat.odd_iff] at odd
          omega
        exact ⟨large p hp ne (dvd_mul_of_dvd_right dp 2), residues p hp dp⟩
      obtain ⟨p,q,t,u,hp,hq,ht,hu,hd⟩ := factors
      have hc := countFour sf hp hq ht hu hd
      have h4 := four_dvd mod48 ev doubled big
      have facts : ∀ v ∈ m.primeFactors, v.Prime ∧ r < v ∧ v % 24 = 17 ∧
          ∀ s : ℕ, 2^s ∣ e → 2^(s+1) ∣ v-1 := by
        intro v hv
        obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hv
        obtain ⟨hl,hv3⟩ := big v pr dv
        have step : ∀ s : ℕ, 2^s ∣ e → 2^(s+1) ∣ v-1 := by
          rintro s ⟨d,hd⟩
          apply progression (r:=r) (d:=d) pr (by omega)
          rw [← hd, ← doubled]
          exact dvd_mul_of_dvd_right dv 2
        have h8 : 8 ∣ v-1 := step 2 h4
        exact ⟨pr,hl,by omega,step⟩
      have pe := Nat.prod_primeFactors_of_squarefree sf
      have eq : 2*(∏ v ∈ m.primeFactors, v) = r^e+1 := by rwa [pe]
      rw [Nat.totient_two_mul_of_odd odd, squarefree_prod sf] at eqn
      have gt3 (v) (hv : v ∈ m.primeFactors) : r < v ∧ v % 24 = 17 :=
        ⟨(facts v hv).2.1,(facts v hv).2.2.1⟩
      have rem3 (v) (hv : v ∈ m.primeFactors) : v % 3 = 2 := by
        have := (gt3 v hv).2
        omega
      have hh := unfold_phi hr.one_lt he eq eqn
      have even := support_even mod48 rem3 eq
      have nine := residue_nine mod48 rem3 eq eqn
      have low := more_degree hr.one_lt he (fun v hv => (gt3 v hv).1) eq
      have six := six_le mod48 gt3 hc even bound h4 nd nine hh eq
      exfalso
      by_cases a : m.primeFactors.card = 6
      · have hi := tight_cap mod48 gt3 hc (by omega) hh eq
        rw [a] at hi
        refine h₆ ⟨r,e,m.primeFactors,hr,mod48,a,?_,nine,facts,four,eq,eqn⟩
        simp only [mem_insert,mem_singleton]
        omega
      by_cases b : m.primeFactors.card = 8
      · have hi := tight_cap mod48 gt3 hc (by omega) hh eq
        rw [b] at nine hi low
        obtain ⟨em,rm⟩ := eight_residue mod48 h4 nd nine
        exact h₈ ⟨r,e,m.primeFactors,hr,mod48,b,low,hi,em,rm,facts,four,eq,eqn⟩
      have hi := cap hr.one_lt (fun v hv => (facts v hv).1.one_lt) hh eq
      have ev' := Nat.even_iff.mp even
      exact h₁₀ ⟨r,e,m.primeFactors,hr,mod48,by omega,even,low,hi,h4,nd,nine,
        facts,four,eq,eqn⟩

end OMA.R_oeis_a377142_R1_H1_R2
