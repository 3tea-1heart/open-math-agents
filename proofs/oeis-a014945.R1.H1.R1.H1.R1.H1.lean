import OMAReductions.R_oeis_a014945_R1_H1_R1_H1_R1

/-!
Proof of oeis-a014945.R1.H1.R1.H1.R1.H1: for every 0 < k <= 150 with k | 4^k - 1
and every prime p not dividing k, p^2 does not divide (4^k - 1) / k.

For 1 <= k <= 150, only k in {1, 3, 9, 21, 27, 63, 81, 147} satisfy k | 4^k - 1.
In every case, writing (4^k - 1) / k = kpart * L.prod with kpart | k (specifically
kpart in {1, 3, 21}), the list L consists of strictly increasing primes (certified
via Lucas/Pratt primality certificates). Since p is prime and ¬ p | k, p^2 is
coprime to kpart, so p^2 | (4^k - 1) / k would force p^2 | L.prod, impossible for
a product of distinct primes.
-/

namespace A014945H1Proof

private def powMod (b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powMod ((b * b) % m) fuel (e / 2) m acc'

private lemma powMod_eq : ∀ (fuel b e m acc : ℕ), e < 2 ^ fuel →
    powMod b fuel e m (acc % m) = (acc * b ^ e) % m
  | 0, b, e, m, acc, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [powMod]
  | fuel + 1, b, e, m, acc, he => by
    unfold powMod
    split_ifs with h0 hodd
    · have he0 : e = 0 := by simpa using h0
      subst he0; simp
    · have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hmod1 : e % 2 = 1 := by simpa using hodd
      have hacc : (acc % m * b) % m = (acc * b) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hacc, powMod_eq fuel ((b * b) % m) (e / 2) m (acc * b) he2]
      have hpow : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod, mul_assoc, ← pow_succ']
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]
    · have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hmod0 : e % 2 = 0 := by
        have : e % 2 ≠ 1 := by simpa using hodd
        omega
      rw [powMod_eq fuel ((b * b) % m) (e / 2) m acc he2]
      have hpow : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

private lemma powMod_one {fuel g e p : ℕ} (he : e < 2 ^ fuel) (hp : 1 < p) :
    powMod g fuel e p 1 = g ^ e % p := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp
  simpa [h1] using powMod_eq fuel g e p 1 he

private lemma prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (qs : List (ℕ × ℕ)), (∀ x ∈ qs, x.1.Prime) →
      q ∣ (qs.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ qs, q = x.1
  | [], _, h => by simp at h; exact (hq.ne_one h).elim
  | x :: rest, hpr, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hx | hrest
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow hx
      have hxpr : x.1.Prime := hpr x (List.mem_cons_self ..)
      exact ⟨x, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hxpr).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := prime_dvd_prod_pow hq rest (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hrest
      exact ⟨y, List.mem_cons_of_mem _ hy, hqy⟩

private lemma prime_of_totient_ge {p : ℕ} (hp2 : 2 ≤ p) (htot : p - 1 ≤ Nat.totient p) : p.Prime := by
  by_contra hnp
  have hr_pr : p.minFac.Prime := Nat.minFac_prime (by omega)
  set r := p.minFac
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_ge : 2 ≤ r := hr_pr.two_le
  have hr_lt : r < p := by
    have hle : r ≤ p := Nat.le_of_dvd (by omega) hr_dvd
    by_contra hge
    have heq : r = p := by omega
    exact hnp (heq ▸ hr_pr)
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase r := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · intro hxr
      subst hxr
      have hcop := hx.2
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hr_dvd] at hcop
      omega
    · intro hx0
      subst hx0
      have hcop := hx.2
      rw [Nat.coprime_zero_right] at hcop
      omega
  have hcard : Nat.totient p ≤ (((Finset.range p).erase 0).erase r).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hr_mem : r ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hr_lt⟩
  rw [Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard
  omega

private lemma prime_of_lucas {p g : ℕ} {qs : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p)
    (hprod : (qs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprime : ∀ x ∈ qs, x.1.Prime)
    (hpow1 : g ^ (p - 1) % p = 1)
    (hpow_ne : ∀ x ∈ qs, g ^ ((p - 1) / x.1) % p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hzg : (g : ZMod p) ^ (p - 1) = 1 := by
    have h := congrArg (fun z : ℕ => (z : ZMod p)) hpow1
    simpa [ZMod.natCast_mod] using h
  have hmul1 : (g : ZMod p) * (g : ZMod p) ^ (p - 2) = 1 := by
    rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
    exact hzg
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne (g : ZMod p) ((g : ZMod p) ^ (p - 2)) hmul1
  have hu_pow : ∀ e : ℕ, ((u ^ e : (ZMod p)ˣ) : ZMod p) = (g : ZMod p) ^ e := by
    intro e
    simp [u]
  have hu1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [hu_pow, hzg, Units.val_one]
  set d := orderOf u
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu1
  obtain ⟨c, hc⟩ := hd_dvd
  have hc1 : c = 1 := by
    by_contra hne
    have hc_pos : 0 < c := by
      by_contra hz
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      omega
    have hq_pr : c.minFac.Prime := Nat.minFac_prime (by omega)
    set q := c.minFac
    have hq_dvd_c : q ∣ c := Nat.minFac_dvd c
    obtain ⟨c', hc'⟩ := hq_dvd_c
    have hq_dvd_pm1 : q ∣ p - 1 := ⟨d * c', by rw [hc, hc']; ring⟩
    obtain ⟨x, hx_mem, hqx⟩ := prime_dvd_prod_pow hq_pr qs hprime (hprod.symm ▸ hq_dvd_pm1)
    have hdiv : (p - 1) / q = d * c' := by
      have hmul : q * (d * c') = p - 1 := by rw [hc, hc']; ring
      rw [← hmul, Nat.mul_div_cancel_left _ hq_pr.pos]
    have huq : u ^ ((p - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have hzmod : ((g ^ ((p - 1) / q) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      have := congrArg Units.val huq
      rw [hu_pow, Units.val_one] at this
      simpa [ZMod.natCast_mod] using this
    have hval := congrArg ZMod.val hzmod
    have : Fact (1 < p) := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
        ZMod.val_one] at hval
    exact hpow_ne x hx_mem (hqx ▸ hval)
  have hdeq : d = p - 1 := by rw [hc, hc1, mul_one]
  have hd_dvd_card : d ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, hdeq] at hd_dvd_card
  have htot_pos : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
  exact prime_of_totient_ge hp2 (Nat.le_of_dvd htot_pos hd_dvd_card)

private lemma prime_of_cert {fuel p g : ℕ} {qs : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p)
    (hfuel : p < 2 ^ fuel)
    (hprod : (qs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprime : ∀ x ∈ qs, x.1.Prime)
    (hcheck : powMod g fuel (p - 1) p 1 == 1 &&
      qs.all (fun x => powMod g fuel ((p - 1) / x.1) p 1 != 1)) :
    p.Prime := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hcheck
  have hpow1 : g ^ (p - 1) % p = 1 := by
    rw [← powMod_one (by omega : p - 1 < 2 ^ fuel) (by omega : 1 < p)]
    exact hcheck.1
  have hpow_ne : ∀ x ∈ qs, g ^ ((p - 1) / x.1) % p ≠ 1 := by
    intro x hx
    have hlt : (p - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← powMod_one hlt (by omega : 1 < p)]
    exact hcheck.2 x hx
  exact prime_of_lucas hp2 hprod hprime hpow1 hpow_ne

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, p ∣ L.prod → ∃ r ∈ L, p ∣ r
  | [], h => by simp at h; exact (hp.ne_one h).elim
  | a :: rest, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hrest
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨r, hr, hpr⟩ := prime_dvd_list_prod hp rest hrest
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

private lemma not_sq_dvd_prod_strict {p : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, (∀ q ∈ L, q.Prime) → L.Pairwise (· < ·) → ¬ p ^ 2 ∣ L.prod
  | [], _, _, h => by
    simp at h
    have := hp.two_le
    nlinarith
  | q :: rest, hpr, hpw, h => by
    rw [List.prod_cons] at h
    have hq : q.Prime := hpr q (List.mem_cons_self ..)
    have hrest_pr : ∀ r ∈ rest, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem _ hr)
    have hpw_cons := List.pairwise_cons.mp hpw
    by_cases hpq : p = q
    · subst hpq
      have hdvd : p ∣ rest.prod := by
        rw [sq] at h
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h
      obtain ⟨r, hr, hpr'⟩ := prime_dvd_list_prod hp rest hdvd
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp (hrest_pr r hr)).mp hpr'
      have hlt : p < r := hpw_cons.1 r hr
      omega
    · have hcop : Nat.Coprime (p ^ 2) q :=
        ((hp.coprime_iff_not_dvd).mpr (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))).pow_left 2
      exact not_sq_dvd_prod_strict hp rest hrest_pr hpw_cons.2 (hcop.dvd_of_dvd_mul_left h)

private lemma not_sq_dvd_case {k kpart p : ℕ} {L : List ℕ}
    (hp : p.Prime) (hndvd : ¬ p ∣ k) (hkpart : kpart ∣ k)
    (heq : (4 ^ k - 1) / k = kpart * L.prod)
    (hpr : ∀ q ∈ L, q.Prime) (hpw : L.Pairwise (· < ·)) :
    ¬ p ^ 2 ∣ (4 ^ k - 1) / k := by
  rw [heq]
  intro h
  have hndvd_kp : ¬ p ∣ kpart := fun hkp => hndvd (dvd_trans hkp hkpart)
  have hcop : Nat.Coprime (p ^ 2) kpart :=
    ((hp.coprime_iff_not_dvd).mpr hndvd_kp).pow_left 2
  exact not_sq_dvd_prod_strict hp L hpr hpw (hcop.dvd_of_dvd_mul_left h)

private lemma k_cases (k : ℕ) (hk0 : 0 < k) (hk150 : k ≤ 150) (hdvd : k ∣ 4 ^ k - 1) :
    k = 1 ∨ k = 3 ∨ k = 9 ∨ k = 21 ∨ k = 27 ∨ k = 63 ∨ k = 81 ∨ k = 147 := by
  have h : ∀ n : Fin 151, 0 < n.val → (4 ^ n.val - 1) % n.val == 0 →
      n.val = 1 ∨ n.val = 3 ∨ n.val = 9 ∨ n.val = 21 ∨ n.val = 27 ∨ n.val = 63 ∨ n.val = 81 ∨ n.val = 147 := by
    decide
  exact h ⟨k, by omega⟩ hk0 (by simp [Nat.dvd_iff_mod_eq_zero.mp hdvd])

private lemma prime_2 : Nat.Prime 2 := by norm_num

private lemma prime_3 : Nat.Prime 3 := by norm_num

private lemma prime_5 : Nat.Prime 5 := by norm_num

private lemma prime_7 : Nat.Prime 7 := by norm_num

private lemma prime_11 : Nat.Prime 11 := by norm_num

private lemma prime_13 : Nat.Prime 13 := by norm_num

private lemma prime_17 : Nat.Prime 17 := by norm_num

private lemma prime_19 : Nat.Prime 19 := by norm_num

private lemma prime_23 : Nat.Prime 23 := by norm_num

private lemma prime_29 : Nat.Prime 29 := by norm_num

private lemma prime_43 : Nat.Prime 43 := by norm_num

private lemma prime_61 : Nat.Prime 61 := by norm_num

private lemma prime_67 : Nat.Prime 67 := by norm_num

private lemma prime_73 : Nat.Prime 73 := by norm_num

private lemma prime_127 : Nat.Prime 127 := by norm_num

private lemma prime_157 : Nat.Prime 157 := by norm_num

private lemma prime_163 : Nat.Prime 163 := by norm_num

private lemma prime_191 : Nat.Prime 191 := by norm_num

private lemma prime_193 : Nat.Prime 193 := by norm_num

private lemma prime_269 : Nat.Prime 269 := by norm_num

private lemma prime_283 : Nat.Prime 283 := by norm_num

private lemma prime_337 : Nat.Prime 337 := by norm_num

private lemma prime_439 : Nat.Prime 439 := by norm_num

private lemma prime_571 : Nat.Prime 571 := by norm_num

private lemma prime_617 : Nat.Prime 617 := by norm_num

private lemma prime_1289 : Nat.Prime 1289 :=
  prime_of_cert (fuel := 12) (g := 6) (qs := [(2, 3), (7, 1), (23, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_23)
    (by decide)

private lemma prime_2593 : Nat.Prime 2593 :=
  prime_of_cert (fuel := 13) (g := 7) (qs := [(2, 5), (3, 4)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3)
    (by decide)

private lemma prime_3229 : Nat.Prime 3229 :=
  prime_of_cert (fuel := 13) (g := 6) (qs := [(2, 2), (3, 1), (269, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_269)
    (by decide)

private lemma prime_5419 : Nat.Prime 5419 :=
  prime_of_cert (fuel := 14) (g := 3) (qs := [(2, 1), (3, 2), (7, 1), (43, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43)
    (by decide)

private lemma prime_14197 : Nat.Prime 14197 :=
  prime_of_cert (fuel := 15) (g := 11) (qs := [(2, 2), (3, 1), (7, 1), (13, 2)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13)
    (by decide)

private lemma prime_17191 : Nat.Prime 17191 :=
  prime_of_cert (fuel := 16) (g := 3) (qs := [(2, 1), (3, 2), (5, 1), (191, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_191)
    (by decide)

private lemma prime_27409 : Nat.Prime 27409 :=
  prime_of_cert (fuel := 16) (g := 13) (qs := [(2, 4), (3, 1), (571, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_571)
    (by decide)

private lemma prime_70687 : Nat.Prime 70687 :=
  prime_of_cert (fuel := 18) (g := 5) (qs := [(2, 1), (3, 3), (7, 1), (11, 1), (17, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_17)
    (by decide)

private lemma prime_71119 : Nat.Prime 71119 :=
  prime_of_cert (fuel := 18) (g := 3) (qs := [(2, 1), (3, 4), (439, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_439)
    (by decide)

private lemma prime_87211 : Nat.Prime 87211 :=
  prime_of_cert (fuel := 18) (g := 13) (qs := [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19)
    (by decide)

private lemma prime_92737 : Nat.Prime 92737 :=
  prime_of_cert (fuel := 18) (g := 5) (qs := [(2, 6), (3, 2), (7, 1), (23, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23)
    (by decide)

private lemma prime_135433 : Nat.Prime 135433 :=
  prime_of_cert (fuel := 19) (g := 5) (qs := [(2, 3), (3, 4), (11, 1), (19, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19)
    (by decide)

private lemma prime_174763 : Nat.Prime 174763 :=
  prime_of_cert (fuel := 19) (g := 17) (qs := [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_73)
    (by decide)

private lemma prime_262657 : Nat.Prime 262657 :=
  prime_of_cert (fuel := 20) (g := 5) (qs := [(2, 9), (3, 3), (19, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19)
    (by decide)

private lemma prime_602999 : Nat.Prime 602999 :=
  prime_of_cert (fuel := 21) (g := 11) (qs := [(2, 1), (11, 1), (27409, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_27409)
    (by decide)

private lemma prime_649657 : Nat.Prime 649657 :=
  prime_of_cert (fuel := 21) (g := 5) (qs := [(2, 3), (3, 2), (7, 1), (1289, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1289)
    (by decide)

private lemma prime_699053 : Nat.Prime 699053 :=
  prime_of_cert (fuel := 21) (g := 2) (qs := [(2, 2), (174763, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_174763)
    (by decide)

private lemma prime_748819 : Nat.Prime 748819 :=
  prime_of_cert (fuel := 21) (g := 3) (qs := [(2, 1), (3, 3), (7, 2), (283, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_283)
    (by decide)

private lemma prime_3393713 : Nat.Prime 3393713 :=
  prime_of_cert (fuel := 23) (g := 3) (qs := [(2, 4), (7, 1), (157, 1), (193, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_157
    · exact prime_193)
    (by decide)

private lemma prime_97685839 : Nat.Prime 97685839 :=
  prime_of_cert (fuel := 28) (g := 6) (qs := [(2, 1), (3, 4), (602999, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_602999)
    (by decide)

private lemma prime_272010961 : Nat.Prime 272010961 :=
  prime_of_cert (fuel := 30) (g := 11) (qs := [(2, 4), (3, 4), (5, 1), (13, 1), (3229, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_3229)
    (by decide)

private lemma prime_77158673929 : Nat.Prime 77158673929 :=
  prime_of_cert (fuel := 38) (g := 11) (qs := [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_73
    · exact prime_699053)
    (by decide)

private lemma prime_147192338057 : Nat.Prime 147192338057 :=
  prime_of_cert (fuel := 39) (g := 3) (qs := [(2, 3), (23, 1), (29, 2), (67, 1), (14197, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_29
    · exact prime_67
    · exact prime_14197)
    (by decide)

private lemma prime_4363953127297 : Nat.Prime 4363953127297 :=
  prime_of_cert (fuel := 43) (g := 5) (qs := [(2, 7), (3, 1), (7, 2), (127, 1), (337, 1), (5419, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_127
    · exact prime_337
    · exact prime_5419)
    (by decide)

private lemma prime_4432676798593 : Nat.Prime 4432676798593 :=
  prime_of_cert (fuel := 44) (g := 5) (qs := [(2, 7), (3, 2), (7, 2), (43, 1), (337, 1), (5419, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43
    · exact prime_337
    · exact prime_5419)
    (by decide)

private lemma prime_6417545220131 : Nat.Prime 6417545220131 :=
  prime_of_cert (fuel := 44) (g := 2) (qs := [(2, 1), (5, 1), (11, 1), (17191, 1), (3393713, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_17191
    · exact prime_3393713)
    (by decide)

private lemma prime_26032885845392093851 : Nat.Prime 26032885845392093851 :=
  prime_of_cert (fuel := 66) (g := 7) (qs := [(2, 1), (3, 2), (5, 2), (7, 2), (13, 1), (617, 1), (147192338057, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_617
    · exact prime_147192338057)
    (by decide)

set_option maxRecDepth 2000 in
private lemma prime_2741672362528725535068727 : Nat.Prime 2741672362528725535068727 :=
  prime_of_cert (fuel := 83) (g := 3) (qs := [(2, 1), (3, 1), (7, 2), (61, 1), (337, 1), (70687, 1), (6417545220131, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_61
    · exact prime_337
    · exact prime_70687
    · exact prime_6417545220131)
    (by decide)

private lemma case_1 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 1) :
    ¬ p ^ 2 ∣ (4 ^ 1 - 1) / 1 :=
  not_sq_dvd_case (kpart := 1) (L := [3]) hp hndvd
    (by decide) (by decide)
    (by intro q hq; simp at hq; rw [hq]; exact prime_3)
    (by decide)

private lemma case_3 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 3) :
    ¬ p ^ 2 ∣ (4 ^ 3 - 1) / 3 :=
  not_sq_dvd_case (kpart := 3) (L := [7]) hp hndvd
    (by decide) (by decide)
    (by intro q hq; simp at hq; rw [hq]; exact prime_7)
    (by decide)

private lemma case_9 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 9) :
    ¬ p ^ 2 ∣ (4 ^ 9 - 1) / 9 :=
  not_sq_dvd_case (kpart := 3) (L := [7, 19, 73]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_7
    · exact prime_19
    · exact prime_73)
    (by decide)

private lemma case_21 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 21) :
    ¬ p ^ 2 ∣ (4 ^ 21 - 1) / 21 :=
  not_sq_dvd_case (kpart := 21) (L := [43, 127, 337, 5419]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_43
    · exact prime_127
    · exact prime_337
    · exact prime_5419)
    (by decide)

private lemma case_27 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 27) :
    ¬ p ^ 2 ∣ (4 ^ 27 - 1) / 27 :=
  not_sq_dvd_case (kpart := 3) (L := [7, 19, 73, 87211, 262657]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_7
    · exact prime_19
    · exact prime_73
    · exact prime_87211
    · exact prime_262657)
    (by decide)

private lemma case_63 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 63) :
    ¬ p ^ 2 ∣ (4 ^ 63 - 1) / 63 :=
  not_sq_dvd_case (kpart := 21) (L := [19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_19
    · exact prime_43
    · exact prime_73
    · exact prime_127
    · exact prime_337
    · exact prime_5419
    · exact prime_92737
    · exact prime_649657
    · exact prime_77158673929)
    (by decide)

private lemma case_81 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 81) :
    ¬ p ^ 2 ∣ (4 ^ 81 - 1) / 81 :=
  not_sq_dvd_case (kpart := 3) (L := [7, 19, 73, 163, 2593, 71119, 87211, 135433, 262657, 97685839, 272010961]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_7
    · exact prime_19
    · exact prime_73
    · exact prime_163
    · exact prime_2593
    · exact prime_71119
    · exact prime_87211
    · exact prime_135433
    · exact prime_262657
    · exact prime_97685839
    · exact prime_272010961)
    (by decide)

private lemma case_147 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 147) :
    ¬ p ^ 2 ∣ (4 ^ 147 - 1) / 147 :=
  not_sq_dvd_case (kpart := 21) (L := [43, 127, 337, 5419, 748819, 4363953127297, 4432676798593, 26032885845392093851, 2741672362528725535068727]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_43
    · exact prime_127
    · exact prime_337
    · exact prime_5419
    · exact prime_748819
    · exact prime_4363953127297
    · exact prime_4432676798593
    · exact prime_26032885845392093851
    · exact prime_2741672362528725535068727)
    (by decide)

end A014945H1Proof

theorem OMA.solution : OMA.R_oeis_a014945_R1_H1_R1_H1_R1.H1 := by
  intro k p hk150 hk0 hdvd hp _ _ _ hndvd
  rcases A014945H1Proof.k_cases k hk0 hk150 hdvd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A014945H1Proof.case_1 p hp hndvd
  · exact A014945H1Proof.case_3 p hp hndvd
  · exact A014945H1Proof.case_9 p hp hndvd
  · exact A014945H1Proof.case_21 p hp hndvd
  · exact A014945H1Proof.case_27 p hp hndvd
  · exact A014945H1Proof.case_63 p hp hndvd
  · exact A014945H1Proof.case_81 p hp hndvd
  · exact A014945H1Proof.case_147 p hp hndvd
