import OMAReductions.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2

-- Reduction HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R2.H2.R1 of step HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2_H2_R1

open HyperperfectNumber Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.lean#L31-L41 (via LTS Wiki)
lemma hyp_eq {k n : ℕ} (h : IsHyperperfect k n) :
    n + k = 1 + k * ∑ d ∈ n.properDivisors, d := by
  obtain ⟨_, hn, h⟩ := h
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  have hge : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) h1
  obtain ⟨t, ht⟩ : ∃ t, ∑ d ∈ n.properDivisors, d = t + 1 :=
    ⟨(∑ d ∈ n.properDivisors, d) - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel] at h
  rw [ht, h]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.lean#L44-L60 (via LTS Wiki)
lemma pd_lower {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : 1 < n) (hne : n ≠ p) :
    1 + n / p ≤ ∑ d ∈ n.properDivisors, d := by
  have hsub : ({1, n / p} : Finset ℕ) ⊆ n.properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl
    · exact ⟨one_dvd _, hn⟩
    · exact ⟨Nat.div_dvd_of_dvd hpn, Nat.div_lt_self (by omega) hp.one_lt⟩
  have hne1 : (1 : ℕ) ≠ n / p := by
    intro h
    apply hne
    have := Nat.div_mul_cancel hpn
    rw [← h, one_mul] at this
    exact this.symm
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rwa [Finset.sum_pair hne1] at hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.lean#L63-L78 (via LTS Wiki)
lemma factor_gt {k n p : ℕ} (h : IsHyperperfect k n) (hp : p.Prime) (hpn : p ∣ n)
    (hne : n ≠ p) : k < p := by
  have h1 := hyp_eq h
  have h2 := pd_lower hp hpn h.2.1 hne
  obtain ⟨m, hm⟩ := hpn
  have hmp : n / p = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m hp.pos
  rw [hmp] at h2
  by_contra hle
  have hle' : p ≤ k := Nat.le_of_not_lt hle
  have h4 : p * m ≤ k * m := Nat.mul_le_mul_right m hle'
  have h5 : k * (1 + m) ≤ k * ∑ d ∈ n.properDivisors, d := Nat.mul_le_mul_left k h2
  rw [mul_add, mul_one] at h5
  rw [← hm] at h4
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.lean#L124-L141 (via LTS Wiki)
lemma not_prime_pow {k p a : ℕ} (hp : p.Prime) (ha : 0 < a) (h : IsHyperperfect k (p ^ a)) :
    False := by
  have h1 := hyp_eq h
  rw [Nat.sum_properDivisors_prime_nsmul hp] at h1
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have hs : ∑ x ∈ Finset.range (c + 1), p ^ x = p * (∑ x ∈ Finset.range c, p ^ x) + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_comm]
  rw [hs] at h1
  have h2 : p ^ (c + 1) = p * (k * ∑ x ∈ Finset.range c, p ^ x) + 1 := by
    have h3 : k * (p * (∑ x ∈ Finset.range c, p ^ x) + 1) =
        p * (k * ∑ x ∈ Finset.range c, p ^ x) + k := by ring
    omega
  have h4 : p ∣ p * (k * ∑ x ∈ Finset.range c, p ^ x) + 1 := by
    rw [← h2]
    exact dvd_pow_self p (by omega)
  have h5 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).mp h4
  exact hp.one_lt.ne' (Nat.dvd_one.mp h5)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.lean#L434-L438 (via LTS Wiki)
lemma general_eq {k n : ℕ} (h : IsHyperperfect k n) :
    n + k * (n + 1) = 1 + k * ∑ d ∈ n.divisors, d := by
  have h1 := hyp_eq h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, mul_add, mul_add, mul_one]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.lean#L441-L446 (via LTS Wiki)
lemma all_factors_gt {k n : ℕ} (h : IsHyperperfect k n) :
    ∀ p : ℕ, p.Prime → p ∣ n → k < p := by
  intro p hp hpn
  apply factor_gt h hp hpn
  rintro rfl
  exact not_prime_pow hp one_pos (by rwa [pow_one])

theorem sigma151 (k n : ℕ) (hk : 1 < k) (hn : 1 < n) :
    IsHyperperfect k n ↔ k*(∑ d ∈ n.divisors, d)=(k+1)*n+(k-1) := by
  constructor
  · intro h
    have := general_eq h
    rw [mul_add k n, mul_one] at this
    rw [add_mul, one_mul]
    omega
  · intro h
    have h1 := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
    have pos : 1 ≤ ∑ d ∈ n.properDivisors, d :=
      Finset.single_le_sum (f := fun d ↦ d) (fun d _ ↦ Nat.zero_le _) h1
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, mul_add, add_mul, one_mul] at h
    refine ⟨by omega,hn,?_⟩
    rw [Nat.mul_sub, mul_one]
    omega

lemma odd151 {k n : ℕ} (hk : 1<k) (hyp : IsHyperperfect k n) : Odd n := by
  rw [← Nat.not_even_iff_odd]
  intro even
  have := all_factors_gt hyp 2 Nat.prime_two (even.two_dvd)
  omega

lemma factorTwo151 (x y : ℕ) (h : x*y % 4 = 2) :
    (x % 4 = 2 ∧ Odd y) ∨ (Odd x ∧ y % 4 = 2) := by
  rw [Nat.mul_mod] at h
  rw [Nat.odd_iff, Nat.odd_iff]
  rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e <;>
    rw [e] at h <;> omega

lemma sumMod151 (p d : ℕ) (hp : p ≡ 1 [MOD d]) (k : ℕ) :
    (∑ i ∈ range k, p^i) ≡ k [MOD d] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [sum_range_succ]
    exact ih.add (by simpa only [one_pow] using hp.pow k)

lemma augment151 (x y : ℕ) (co : x.Coprime y)
    (hx : ∃ p a m : ℕ, Nat.Prime p ∧ p%4 = 1 ∧ a%4 = 1 ∧ x=p^a*m^2 ∧ ¬ p ∣ m)
    (hy : ∃ u : ℕ, y = u^2) :
    ∃ p a m : ℕ, Nat.Prime p ∧ p%4 = 1 ∧ a%4 = 1 ∧ x*y=p^a*m^2 ∧ ¬ p ∣ m := by
  obtain ⟨p, a, m, hp, p4, a4, rfl, nd⟩ := hx
  obtain ⟨u, rfl⟩ := hy
  have div : p ∣ p^a*m^2 := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have nu := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left div co)
  refine ⟨p, a, m*u, hp, p4, a4, by ring, ?_⟩
  intro d
  exact nu (((hp.dvd_mul.mp d).resolve_left nd).trans (dvd_pow_self u (by decide)))

lemma pattern151 (n : ℕ) (hn : Odd n) :
    (Odd (∑ d ∈ n.divisors, d) → ∃ m : ℕ, n=m^2) ∧
    ((∑ d ∈ n.divisors, d) % 4 = 2 →
      ∃ p a m : ℕ, Nat.Prime p ∧ p%4 = 1 ∧ a%4 = 1 ∧ n=p^a*m^2 ∧ ¬ p ∣ m) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [Nat.odd_iff] at hn
  | one =>
    constructor
    · exact fun _ => ⟨1, by decide⟩
    · simp
  | prime_pow p a hp ha =>
    have odd := hn.of_dvd_nat (dvd_pow_self p ha.ne')
    rw [Nat.odd_iff] at odd
    rw [Nat.sum_divisors_prime_pow hp]
    have par := sumMod151 p 2 (by exact odd) (a+1)
    unfold Nat.ModEq at par
    constructor
    · intro s
      rw [Nat.odd_iff] at s
      exact ⟨p^(a/2), by rw [← pow_mul, show a/2*2 = a by omega]⟩
    intro s
    have p4 : p%4 = 1 := by
      by_contra bad
      have div : 4 ∣ 1+p := by omega
      have pairs (t : ℕ) : 4 ∣ ∑ i ∈ range (t*2), p^i := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.succ_mul, sum_range_succ, sum_range_succ, add_assoc,
            show p^(t*2) + p^(t*2+1) = p^(t*2)*(1+p) by ring]
          exact dvd_add ih (dvd_mul_of_dvd_right div _)
      have all := pairs ((a+1)/2)
      rw [show (a+1)/2*2 = a+1 by omega] at all
      omega
    have a4 := sumMod151 p 4 (by exact p4) (a+1)
    unfold Nat.ModEq at a4
    exact ⟨p, a, 1, hp, p4, by omega, by simp, hp.not_dvd_one⟩
  | coprime x y _ _ co ihx ihy =>
    obtain ⟨xo, yo⟩ := Nat.odd_mul.mp hn
    obtain ⟨xs, xe⟩ := ihx xo
    obtain ⟨ys, ye⟩ := ihy yo
    rw [co.sum_divisors_mul]
    constructor
    · intro s
      obtain ⟨a, ex⟩ := xs (Nat.odd_mul.mp s).1
      obtain ⟨b, ey⟩ := ys (Nat.odd_mul.mp s).2
      exact ⟨a*b, by rw [ex, ey, mul_pow]⟩
    intro s
    rcases factorTwo151 _ _ s with ⟨tx, oy⟩ | ⟨ox, ty⟩
    · exact augment151 x y co (xe tx) (ys oy)
    · rw [mul_comm x y]
      exact augment151 y x co.symm (ye ty) (xs ox)

theorem euler151 (n k : ℕ) (hk : Odd k) (h : 1 < k) (hn : Odd n)
    (eq : k*(∑ d ∈ n.divisors, d) = (k+1)*n+(k-1)) :
    ∃ p a m : ℕ, Nat.Prime p ∧ p%4 = 1 ∧ a%4 = 1 ∧ n=p^a*m^2 ∧ ¬ p ∣ m := by
  apply (pattern151 n hn).2
  have step : k*(∑ d ∈ n.divisors, d) % 4 = 2 := by
    rw [eq, Nat.add_mod, Nat.mul_mod]
    rw [Nat.odd_iff] at hk hn
    rcases (show (k+1)%4 = 0 ∨ (k+1)%4 = 2 by omega) with e | e <;>
      rw [e] <;> omega
  rw [Nat.odd_iff] at hk
  rcases factorTwo151 _ _ step with s | s
  · omega
  · exact s.2

theorem geom151 {p : ℕ} (hp : 1 < p) (a : ℕ) :
    (∑ i ∈ range a, p ^ i) * (p - 1) + 1 = p ^ a := by
  simpa only [Nat.sub_add_cancel hp.le] using geom_sum_mul_add (p - 1) a

theorem geomPos151 {p a : ℕ} (ha : 0 < a) :
    0 < ∑ i ∈ range a, p^i := by
  have := single_le_sum (f := fun i : ℕ => p^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr ha)
  change 1 ≤ _
  simpa using this

theorem geomTwo151 {p a : ℕ} (ha : 2 ≤ a) : 1 + p ≤ ∑ i ∈ range a, p^i := by
  have h := sum_le_sum_of_subset (f := fun i : ℕ => p^i) (range_mono ha)
  simpa [sum_range_succ] using h

theorem reduced151 (B C t : ℕ) {p : ℕ} (hp : 1 < p) (a : ℕ) (hc : 0 < C) :
    p^a * (C - B * (p-1)) = C + t * (p-1) ↔
    C * (∑ i ∈ range a, p^i) = B * p^a + t := by
  have h₁ : p^a * C = C + C * (∑ i ∈ range a, p^i) * (p-1) := by
    rw [← geom151 hp a]
    ring
  have h₂ : C + (B * p^a + t) * (p-1) = C + t * (p-1) + p^a * (B * (p-1)) := by
    ring
  have h₃ : p^a * (C - B * (p-1)) = C + t * (p-1) ↔
      C * (∑ i ∈ range a, p^i) * (p-1) = (B * p^a + t) * (p-1) := by
    rw [Nat.mul_sub]
    omega
  rw [h₃, mul_left_inj' (show p - 1 ≠ 0 by omega)]

theorem sigmaGe151 {A k : ℕ} (hA : 0 < A) (hk : 1 < k) :
    k-1 < k * (∑ d ∈ A.divisors, d) := by
  have s : 0 < ∑ d ∈ A.divisors, d := by
    have := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr (show 1 ∣ A ∧ A ≠ 0 from ⟨one_dvd _, hA.ne'⟩))
    exact this
  exact lt_of_lt_of_le (by omega : k-1 < k) (Nat.le_mul_of_pos_right k s)

theorem finish151 {k A p a : ℕ} (hk : 1 < k) (hA : 0 < A)
    (hp : p.Prime) (ha : 0 < a) (nd : ¬ p ∣ A) :
    let C := k * (∑ d ∈ A.divisors, d)
    let B := (k+1)*A - C
    k * (∑ d ∈ (A*p^a).divisors, d) = (k+1)*(A*p^a) + (k-1) ↔
      p^a * (C - B*(p-1)) = C + (k-1)*(p-1) := by
  intro C B
  have hc : k-1 < C := sigmaGe151 hA hk
  have hcg : k-1 < C * (∑ i ∈ range a, p^i) :=
    hc.trans_le (Nat.le_mul_of_pos_right _ (geomPos151 ha))
  have cp := (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right a
  rw [reduced151 B C _ hp.one_lt a (by omega), cp.sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, sum_range_succ, ← mul_assoc, mul_add,
    ← mul_assoc (k+1)]
  change C * (∑ i ∈ range a, p^i) + C * p^a = (k+1)*A*p^a + (k-1) ↔ _
  dsimp only [B]
  rw [Nat.sub_mul]
  omega

theorem digit151 {B C k p a : ℕ} (hk : 1 < k) (hc : k-1 < C) (hp : 1 < p) :
    p^a * (C - B*(p-1)) = C + (k-1)*(p-1) ↔
    (C - B*(p-1)) * (∑ i ∈ range a, p^i) = B+k-1 := by
  rw [reduced151 B C _ hp a (by omega), Nat.sub_mul]
  have h : B * p^a = B * (p-1) * (∑ i ∈ range a, p^i) + B := by
    rw [← geom151 hp a]
    ring
  omega

theorem lastPower151 {B C k p a : ℕ} (hk : 1 < k) (hc : k-1 < C)
    (hkp : k < p) (ha : 0 < a)
    (eq : p^a * (C - B*(p-1)) = C + (k-1)*(p-1)) :
    let D := C-B*(p-1)
    0 < B ∧ B*(p-1) < C ∧ p ≤ C/B + 1 ∧ a ≤ Nat.log p (B+k-1) + 1 ∧
    D * (∑ i ∈ range a, p^i) = B+k-1 ∧
    (a = 1 → C = B*p + (k-1) ∧ p = (C-k+1)/B) ∧
    (2 ≤ a → D*(p+1) ≤ B+k-1 ∧ D < B ∧ C < B*p ∧ p = C/B + 1) := by
  intro D
  have hp := hk.trans hkp
  have red := (reduced151 B C _ hp a (by omega)).mp eq
  have hB : 0 < B := by
    have hcg := hc.trans_le (Nat.le_mul_of_pos_right C (geomPos151 (p := p) ha))
    by_contra! h
    rw [show B = 0 by omega, zero_mul] at red
    omega
  have hbc : B*(p-1) < C := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, mul_zero] at eq
    omega
  have bound : p ≤ C/B + 1 := by
    have : p-1 ≤ C/B := (Nat.le_div_iff_mul_le hB).mpr (by rw [mul_comm]; exact hbc.le)
    omega
  have hd : 0 < D := Nat.sub_pos_of_lt hbc
  have dg : D * (∑ i ∈ range a, p^i) = B+k-1 := (digit151 hk hc hp).mp eq
  have exp : a ≤ Nat.log p (B+k-1) + 1 := by
    have top := single_le_sum (f := fun i : ℕ => p^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show a-1 < a by omega))
    have top' : p^(a-1) ≤ B+k-1 := by
      rw [← dg]
      exact top.trans (Nat.le_mul_of_pos_left _ hd)
    have := Nat.le_log_of_pow_le hp top'
    omega
  refine ⟨hB, hbc, bound, exp, dg, ?_, ?_⟩
  · intro h
    subst a
    have h' : C = B*p + (k-1) := by simpa using red
    refine ⟨h', ?_⟩
    rw [show C-k+1 = B*p by omega, Nat.mul_div_cancel_left _ hB]
  · intro h
    have dle : D * (p+1) ≤ B+k-1 := by
      rw [← dg]
      exact Nat.mul_le_mul_left D (by rw [add_comm]; exact geomTwo151 h)
    have lt : D < B := by
      have := Nat.le_mul_of_pos_left p hd
      rw [mul_add, mul_one] at dle
      omega
    have lt' : C < B*p := by
      have := Nat.le_mul_of_pos_right B hp.pos
      dsimp only [D] at lt
      rw [Nat.mul_sub, mul_one] at lt
      omega
    have lt'' : C/B < p := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [mul_comm]; exact lt')
    exact ⟨dle, lt, lt', by omega⟩

theorem finishDvd151 {B C k p a : ℕ} (hc : k-1 < C) (hp : 1 < p) (ha : 0 < a)
    (eq : p^a * (C - B*(p-1)) = C + (k-1)*(p-1)) : p ∣ C-(k-1) := by
  have dvd : p ∣ C + (k-1)*(p-1) := by
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _
  have h : C + (k-1)*(p-1) = C-(k-1) + (k-1)*p := by
    have := Nat.le_mul_of_pos_right (k-1) hp.pos
    rw [Nat.mul_sub, mul_one]
    omega
  rw [h] at dvd
  exact (Nat.dvd_add_iff_left (dvd_mul_left p (k-1))).mpr dvd

theorem finishLe151 {B C k p q a b : ℕ} (hk : 1 < k) (hc : k-1 < C)
    (hp : p.Prime) (hkp : k < p) (ha : 0 < a)
    (hq : q.Prime) (hkq : k < q) (hb : 0 < b)
    (ep : p^a * (C - B*(p-1)) = C + (k-1)*(p-1))
    (eq : q^b * (C - B*(q-1)) = C + (k-1)*(q-1)) : p ≤ q := by
  by_contra! h
  have gap : q+1 ≤ p-1 := by
    obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
    omega
  obtain ⟨hB, hbc, _⟩ := lastPower151 hk hc hkp ha ep
  have below := (Nat.mul_le_mul_left B gap).trans_lt hbc
  rw [mul_add, mul_one] at below
  obtain ⟨_, _, _, _, _, first, higher⟩ := lastPower151 hk hc hkq hb eq
  have b1 : b = 1 := by
    by_contra neg
    have lt := (higher (by omega)).2.2.1
    omega
  have e := (first b1).1
  have dv := finishDvd151 hc hp.one_lt ha ep
  rw [e, Nat.add_sub_cancel] at dv
  rcases hp.dvd_mul.mp dv with h₁ | h₂
  · have := Nat.le_of_dvd hB h₁
    omega
  · exact h.not_ge (Nat.le_of_dvd hq.pos h₂)

theorem finishUnique151 {k A p q a b : ℕ} (hk : 1 < k) (hA : 0 < A)
    (hp : p.Prime) (hkp : k < p) (ha : 0 < a) (ndp : ¬ p ∣ A)
    (hq : q.Prime) (hkq : k < q) (hb : 0 < b) (ndq : ¬ q ∣ A)
    (ep : k * (∑ d ∈ (A*p^a).divisors, d) = (k+1)*(A*p^a) + (k-1))
    (eq : k * (∑ d ∈ (A*q^b).divisors, d) = (k+1)*(A*q^b) + (k-1)) :
    p = q ∧ a = b := by
  have hc := sigmaGe151 hA hk
  have ep' := (finish151 hk hA hp ha ndp).mp ep
  have eq' := (finish151 hk hA hq hb ndq).mp eq
  have pq := le_antisymm (finishLe151 hk hc hp hkp ha hq hkq hb ep' eq')
    (finishLe151 hk hc hq hkq hb hp hkp ha eq' ep')
  subst q
  obtain ⟨_, hbc, _⟩ := lastPower151 hk hc hkp ha ep'
  exact ⟨rfl, Nat.pow_right_injective hp.two_le
    (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hbc) (ep'.trans eq'.symm))⟩

theorem finishSum151 {k A p a : ℕ} (hk : 1 < k) (hA : 0 < A)
    (hp : p.Prime) (ha : 0 < a) (nd : ¬ p ∣ A) :
    let C := k * (∑ d ∈ A.divisors, d)
    let B := (k+1)*A - C
    let D := C-B*(p-1)
    k * (∑ d ∈ (A*p^a).divisors, d) = (k+1)*(A*p^a) + (k-1) ↔
      D * (∑ i ∈ range a, p^i) = B+k-1 :=
  (finish151 hk hA hp ha nd).trans (digit151 hk (sigmaGe151 hA hk) hp.one_lt)

theorem finishBounds151 {k A p a : ℕ} (hk : 1 < k) (hA : 0 < A)
    (hp : p.Prime) (hkp : k < p) (ha : 0 < a) (nd : ¬ p ∣ A)
    (eq : k * (∑ d ∈ (A*p^a).divisors, d) = (k+1)*(A*p^a) + (k-1)) :
    let C := k * (∑ d ∈ A.divisors, d)
    let B := (k+1)*A - C
    let D := C-B*(p-1)
    0 < B ∧ B*(p-1) < C ∧ p ≤ C/B + 1 ∧ a ≤ Nat.log p (B+k-1) + 1 ∧
    D * (∑ i ∈ range a, p^i) = B+k-1 ∧
    (a = 1 → C = B*p + (k-1) ∧ p = (C-k+1)/B) ∧
    (2 ≤ a → D*(p+1) ≤ B+k-1 ∧ D < B ∧ C < B*p ∧ p = C/B + 1) :=
  lastPower151 hk (sigmaGe151 hA hk) hkp ha ((finish151 hk hA hp ha nd).mp eq)


lemma exactGap151 (k : ℕ) (S T F : Finset ℕ) (a : ℕ → ℕ) (hk : 1<k)
    (h : ∀ p ∈ S, Nat.Prime p ∧ k<p ∧ 0<a p) (ft : F ⊆ T) (ts : T ⊆ S) :
    let D := (∏ p ∈ F, p^(a p))*(∏ p ∈ T \ F, (p-1))
    let N := (∏ p ∈ F, ∑ i ∈ range (a p+1), p^i)*(∏ p ∈ T \ F, p)
    k*N = (k+1)*D → Nat.Prime (k+1) ∧ T \ F = {k+1} ∧ F = ∅ := by
  intro D N eq
  have ne : (T \ F).Nonempty := by
    by_contra empty
    have co : k.Coprime D := by
      unfold D
      rw [not_nonempty_iff_eq_empty.mp empty, prod_empty, mul_one]
      apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨prime, lt, _⟩ := h p (ts (ft hp))
      apply Nat.Coprime.pow_right
      exact (prime.coprime_iff_not_dvd.mpr (fun d => lt.not_ge (Nat.le_of_dvd (by omega) d))).symm
    have kd : k ∣ k+1 := co.dvd_mul_right.mp (eq ▸ dvd_mul_right k N)
    have one : k ∣ 1 := (Nat.dvd_add_right (dvd_refl k)).mp kd
    exact hk.ne (Nat.dvd_one.mp one).symm
  obtain ⟨p, hp, mp⟩ := exists_max_image _ id ne
  obtain ⟨prime, lt, _⟩ := h p (ts (mem_sdiff.mp hp).1)
  have pd : p ∣ N := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z => z) hp) _
  have co : p.Coprime D := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.prod_right
      intro q hq
      have pn : p ≠ q := by
        rintro rfl
        exact (mem_sdiff.mp hp).2 hq
      exact ((Nat.coprime_primes prime (h q (ts (ft hq))).1).mpr pn).pow_right _
    · apply Nat.Coprime.prod_right
      intro q hq
      have pos : 0 < q-1 := Nat.sub_pos_of_lt (h q (ts (mem_sdiff.mp hq).1)).1.one_lt
      have ub : q ≤ p := mp q hq
      apply prime.coprime_iff_not_dvd.mpr
      intro div
      have := Nat.le_of_dvd pos div
      omega
  have pk : p ∣ k+1 := co.dvd_mul_right.mp (by rw [← eq]; exact dvd_mul_of_dvd_right pd _)
  have pe : p = k+1 := le_antisymm (Nat.le_of_dvd (by omega) pk) lt
  have single : T \ F = {k+1} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro hq
      have ub : q ≤ p := mp q hq
      have lb := (h q (ts (mem_sdiff.mp hq).1)).2.1
      omega
    · rintro rfl
      exact pe ▸ hp
  refine ⟨pe ▸ prime, single, ?_⟩
  by_contra nonempty
  have strict : (∏ q ∈ F, q^(a q)) < ∏ q ∈ F, ∑ i ∈ range (a q+1), q^i := by
    apply prod_lt_prod_of_nonempty _ _ (nonempty_iff_ne_empty.mpr nonempty)
    · exact fun q hq => pow_pos (h q (ts (ft hq))).1.pos _
    intro q hq
    have aq := (h q (ts (ft hq))).2.2
    rw [sum_range_succ]
    have pos : 0 < ∑ i ∈ range (a q), q^i :=
      sum_pos (fun i _ => pow_pos (h q (ts (ft hq))).1.pos _) (nonempty_range_iff.mpr aq.ne')
    omega
  dsimp only [N, D] at eq
  rw [single, prod_singleton, prod_singleton, Nat.add_sub_cancel] at eq
  have bigger := Nat.mul_lt_mul_of_pos_left strict (show 0 < k*(k+1) by positivity)
  linarith only [bigger, eq]

theorem gap151 (k : ℕ) (S T F : Finset ℕ) (a : ℕ → ℕ) (hk : 1<k)
    (comp : ¬ Nat.Prime (k+1)) (h : ∀ p ∈ S, Nat.Prime p ∧ k<p ∧ 0<a p)
    (ft : F ⊆ T) (ts : T ⊆ S) :
    let D := (∏ p ∈ F, p^(a p))*(∏ p ∈ T \ F, (p-1))
    let N := (∏ p ∈ F, ∑ i ∈ range (a p+1), p^i)*(∏ p ∈ T \ F, p)
    0<D ∧ k*N ≠ (k+1)*D := by
  intro D N
  refine ⟨?_, fun eq => comp (exactGap151 k S T F a hk h ft ts eq).1⟩
  apply Nat.mul_pos
  · exact prod_pos fun p hp => pow_pos (h p (ts (ft hp))).1.pos _
  · exact prod_pos fun p hp => Nat.sub_pos_of_lt (h p (ts (mem_sdiff.mp hp).1)).1.one_lt

theorem gapPlus151 (k : ℕ) (S T F : Finset ℕ) (a : ℕ → ℕ) (hk : 1<k)
    (safe : k+1 ∉ T ∨ (k+1) ∈ F) (h : ∀ p ∈ S, Nat.Prime p ∧ k<p ∧ 0<a p)
    (ft : F ⊆ T) (ts : T ⊆ S) :
    let D := (∏ p ∈ F, p^(a p))*(∏ p ∈ T \ F, (p-1))
    let N := (∏ p ∈ F, ∑ i ∈ range (a p+1), p^i)*(∏ p ∈ T \ F, p)
    0<D ∧ k*N ≠ (k+1)*D := by
  intro D N
  constructor
  · apply Nat.mul_pos
    · exact prod_pos fun p hp => pow_pos (h p (ts (ft hp))).1.pos _
    · exact prod_pos fun p hp => Nat.sub_pos_of_lt (h p (ts (mem_sdiff.mp hp).1)).1.one_lt
  intro eq
  have one := (exactGap151 k S T F a hk h ft ts eq).2.1
  have mem : k+1 ∈ T \ F := by rw [one]; exact mem_singleton_self _
  obtain ⟨t, f⟩ := mem_sdiff.mp mem
  exact safe.elim (fun ht => ht t) f

lemma pack151 (n k : ℕ) (hn : 0<n) (hf : ∀ p : ℕ, Nat.Prime p → p ∣ n → k<p)
    (eq : k*(∑ d ∈ n.divisors, d)=(k+1)*n+(k-1)) :
    let S := n.primeFactors
    let a := n.factorization
    (∀ p ∈ S, Nat.Prime p ∧ k<p ∧ 0<a p) ∧ (n = ∏ p ∈ S, p^(a p)) ∧
      k*(∏ p ∈ S, ∑ i ∈ range (a p+1), p^i) = (k+1)*n+(k-1) := by
  intro S a
  refine ⟨?_, Nat.prod_primeFactors_pow_factorization hn.ne', ?_⟩
  · intro p hp
    obtain ⟨prime, div, _⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨prime, hf p prime div, prime.factorization_pos_of_dvd hn.ne' div⟩
  · rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne'] at eq
    simpa only [mul_one] using eq

-- A relative shortfall of at most 1/B per factor costs at most |S|/B.
private theorem prodApprox151 (S : Finset ℕ) (u v : ℕ → ℕ) (B : ℕ) (hB : 0 < B)
    (h : ∀ i ∈ S, u i * (B-1) ≤ v i * B) :
    (∏ i ∈ S, u i) * (B-S.card) ≤ (∏ i ∈ S, v i) * B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    have hi' := h i (mem_insert_self _ _)
    have hS := ih (fun j hj => h j (mem_insert_of_mem hj))
    have step : B * (B-(S.card+1)) ≤ (B-1)*(B-S.card) := by
      by_cases small : B ≤ S.card+1
      · rw [Nat.sub_eq_zero_of_le small, mul_zero]
        exact Nat.zero_le _
      · have hb : B = B-1+1 := by omega
        have hc : B-S.card = B-(S.card+1)+1 := by omega
        rw [hc]
        have hle : B-(S.card+1) ≤ B-1 := by omega
        nlinarith
    apply Nat.le_of_mul_le_mul_left _ hB
    calc
      _ = (u i * ∏ j ∈ S, u j) * (B * (B-(S.card+1))) := by ac_rfl
      _ ≤ (u i * ∏ j ∈ S, u j) * ((B-1)*(B-S.card)) := Nat.mul_le_mul_left _ step
      _ = (u i * (B-1)) * ((∏ j ∈ S, u j) * (B-S.card)) := by ac_rfl
      _ ≤ (v i * B) * ((∏ j ∈ S, v j) * B) := Nat.mul_le_mul hi' hS
      _ = _ := by ac_rfl

theorem approx151 (n k : ℕ) (S T F : Finset ℕ) (a : ℕ → ℕ)
    (hk : 1<k) (h : ∀ p ∈ S, Nat.Prime p ∧ k<p ∧ 0<a p)
    (ft : F ⊆ T) (ts : T ⊆ S) (hn : n = ∏ p ∈ S, p^(a p))
    (he : k*(∏ p ∈ S, ∑ i ∈ range (a p+1), p^i) = (k+1)*n+(k-1))
    (B : ℕ) (hB : 0<B) (large1 : ∀ p ∈ S \ T, B < p)
    (large2 : ∀ p ∈ T \ F, B < p^(a p)) :
    let D := (∏ p ∈ F, p^(a p))*(∏ p ∈ T \ F, (p-1))
    let N := (∏ p ∈ F, ∑ i ∈ range (a p+1), p^i)*(∏ p ∈ T \ F, p)
    (k+1)*D*(B-S.card) ≤ k*N*B ∧
      k*N*(B-S.card)*n ≤ ((k+1)*n+(k-1))*D*B := by
  intro D N
  let s (p : ℕ) := ∑ i ∈ range (a p+1), p^i
  let d (p : ℕ) := if p ∈ T then (if p ∈ F then p^(a p) else p-1) else 1
  let r (p : ℕ) := if p ∈ T then (if p ∈ F then s p else p) else 1
  have split (u v : ℕ → ℕ) :
      (∏ p ∈ S, if p ∈ T then (if p ∈ F then u p else v p) else 1) =
        (∏ p ∈ F, u p)*(∏ p ∈ T \ F, v p) := by
    rw [← prod_sdiff ts, ← prod_sdiff ft, prod_eq_one (s := S \ T) (by
      intro i hi
      simp [(mem_sdiff.mp hi).2]), one_mul, mul_comm]
    congr 1
    · exact prod_congr rfl fun p hp => by simp [hp, ft hp]
    · exact prod_congr rfl fun p hp => by simp [(mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2]
  have hd : (∏ p ∈ S, d p) = D := split (fun p => p^(a p)) (fun p => p-1)
  have hr : (∏ p ∈ S, r p) = N := split s id
  have bounds (p : ℕ) (hp : p ∈ S) :
      s p*d p*(B-1) ≤ p^(a p)*r p*B ∧ p^(a p)*r p*(B-1) ≤ s p*d p*B := by
    have pp := hk.trans (h p hp).2.1
    have hg : s p*(p-1)+1 = p^(a p)*p := by
      have hh := geom_sum_mul_add (p-1) (a p+1)
      rw [Nat.sub_add_cancel pp.le, pow_succ] at hh
      exact hh
    by_cases pt : p ∈ T
    · by_cases pf : p ∈ F
      · simp only [d, r, if_pos pt, if_pos pf, mul_comm (s p)]
        exact ⟨Nat.mul_le_mul_left _ (Nat.sub_le _ _), Nat.mul_le_mul_left _ (Nat.sub_le _ _)⟩
      · have big := large2 p (mem_sdiff.mpr ⟨pt, pf⟩)
        simp only [d, r, if_pos pt, if_neg pf, ← hg]
        constructor
        · exact Nat.mul_le_mul (Nat.le_succ _) (Nat.sub_le _ _)
        · have hb : B-1+1 = B := by omega
          have big' : B ≤ s p*(p-1)+1 := hg.symm ▸
            (big.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
          nlinarith
    · have big := large1 p (mem_sdiff.mpr ⟨hp, pt⟩)
      simp only [d, r, if_neg pt, mul_one]
      have hsum : p^(a p) ≤ s p := by
        dsimp [s]
        rw [sum_range_succ]
        exact Nat.le_add_left _ _
      refine ⟨?_, Nat.mul_le_mul hsum (Nat.sub_le _ _)⟩
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hsum
      rw [hz] at hg ⊢
      have hb : B-1+1 = B := by omega
      have hpp : p-1+1 = p := by omega
      nlinarith [Nat.mul_le_mul_left z big.le]
  have h1 := prodApprox151 S (fun p => s p*d p) (fun p => p^(a p)*r p) B hB
    (fun p hp => (bounds p hp).1)
  have h2 := prodApprox151 S (fun p => p^(a p)*r p) (fun p => s p*d p) B hB
    (fun p hp => (bounds p hp).2)
  rw [prod_mul_distrib, prod_mul_distrib, hd, hr, ← hn] at h1 h2
  have hs : k*(∏ p ∈ S, s p) = (k+1)*n+(k-1) := he
  constructor
  · have np : 0 < n := by
      rw [hn]
      exact prod_pos fun p hp => Nat.pow_pos (h p hp).1.pos
    apply Nat.le_of_mul_le_mul_right _ np
    calc
      _ = (k+1)*n * D * (B-S.card) := by ac_rfl
      _ ≤ (k*(∏ p ∈ S, s p)) * D * (B-S.card) := by
        rw [hs]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      _ = k * ((∏ p ∈ S, s p)*D*(B-S.card)) := by ac_rfl
      _ ≤ k * (n*N*B) := Nat.mul_le_mul_left _ h1
      _ = _ := by ac_rfl
  · rw [← hs]
    calc
      _ = k * (n*N*(B-S.card)) := by ac_rfl
      _ ≤ k * ((∏ p ∈ S, s p)*D*B) := Nat.mul_le_mul_left _ h2
      _ = _ := by ac_rfl

lemma breakGap151 (n k D N B s : ℕ) (hk : 1 < k) (hd : 0 < D)
    (e : B=(k+2)*(s+1)*D) (hn : B<n) (ne : k*N ≠ (k+1)*D)
    (lo : (k+1)*D*(B-s) ≤ k*N*B)
    (hi : k*N*(B-s)*n ≤ ((k+1)*n+(k-1))*D*B) : False := by
  rcases ne.lt_or_gt with h|h
  · have a := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
    have b : (k+1)*D*s < B := by rw [e]; nlinarith
    rw [Nat.mul_sub] at lo
    rw [Nat.sub_le_iff_le_add] at lo
    rw [Nat.succ_eq_add_one] at a
    nlinarith only [lo,a,b]
  · have a := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (B-s) (Nat.succ_le_of_lt h))
    have b : ((k+1)*D+1)*s+(k-1)*D ≤ B := by
      have := Nat.mul_le_mul_right s hd
      have := Nat.mul_le_mul_right D (Nat.sub_le k 1)
      nlinarith
    have hs : s ≤ B := by
      exact le_trans (Nat.le_mul_of_pos_left s (by positivity)) ((Nat.le_add_right _ _).trans b)
    have c := Nat.mul_le_mul_right n b
    have d := Nat.mul_lt_mul_of_pos_left hn (show 0 < (k-1)*D from
      Nat.mul_pos (Nat.sub_pos_of_lt hk) hd)
    have z := congrArg (fun t : ℕ => ((k+1)*D+1)*t*n) (Nat.sub_add_cancel hs)
    rw [Nat.succ_eq_add_one] at a
    nlinarith only [a,hi,c,d,z]

lemma stepDen151 (S T F : Finset ℕ) (a : ℕ → ℕ) (h : ∀ p ∈ S, Nat.Prime p)
    (ft : F ⊆ T) (ts : T ⊆ S) (B : ℕ)
    (small : (∃ p ∈ S \ T, p ≤ B) ∨ (∃ p ∈ T \ F, p^(a p) ≤ B)) :
    let den (U V : Finset ℕ) := (∏ p ∈ V, p^(a p))*(∏ p ∈ U \ V, (p-1))
    ∃ U V : Finset ℕ, T ⊆ U ∧ F ⊆ V ∧ V ⊆ U ∧ U ⊆ S ∧
      U.card + V.card = T.card + F.card + 1 ∧ den U V ≤ B * den T F := by
  intro den
  rcases small with ⟨p,hp,le⟩|⟨p,hp,le⟩
  · obtain ⟨ps,pt⟩ := mem_sdiff.mp hp
    refine ⟨insert p T,F,subset_insert _ _,Subset.rfl,ft.trans (subset_insert _ _),
      insert_subset ps ts,by rw [card_insert_of_notMem pt];omega,?_⟩
    have pf : p ∉ F := fun e => pt (ft e)
    have same : insert p T \ F = insert p (T \ F) := by
      ext q; simp only [mem_sdiff,mem_insert]; grind
    unfold den
    rw [same,prod_insert (by simp [pt]),mul_left_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨pt,pf⟩ := mem_sdiff.mp hp
    refine ⟨T,insert p F,Subset.rfl,subset_insert _ _,insert_subset pt ft,ts,
      by rw [card_insert_of_notMem pf];omega,?_⟩
    have same : T \ F = insert p (T \ insert p F) := by
      ext q; simp only [mem_sdiff,mem_insert]; grind
    have hp1 := (h p (ts pt)).one_lt
    unfold den
    rw [same,prod_insert pf,prod_insert (by simp)]
    have hi : p^(a p) ≤ B * (p-1) :=
      le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have t := Nat.mul_le_mul_right ((∏ p ∈ F, p^(a p))*(∏ p ∈ T \ insert p F, (p-1))) hi
    nlinarith only [t]

set_option maxHeartbeats 850000 in
theorem iterate151 (n k : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (hk : 1<k)
    (h : ∀ p ∈ S, Nat.Prime p ∧ k<p ∧ 0<a p)
    (hn : n = ∏ p ∈ S, p^(a p))
    (he : k*(∏ p ∈ S, ∑ i ∈ range (a p+1), p^i) = (k+1)*n+(k-1))
    (L : ℕ) (T F : Finset ℕ) (ft : F ⊆ T) (ts : T ⊆ S)
    (safe : k+1 ∉ S ∨ k+1 ∈ F) (size : 2*S.card ≤ F.card + T.card + L) :
    let C := (k+2)*(S.card+1)
    let D := (∏ p ∈ F, p^(a p))*(∏ p ∈ T \ F, (p-1))
    n ≤ (C*D)^(2^L) := by
  let C := (k+2)*(S.card+1)
  let den (U V : Finset ℕ) := (∏ p ∈ V, p^(a p))*(∏ p ∈ U \ V, (p-1))
  change n ≤ (C*den T F)^(2^L)
  have hc : 0 < C := by unfold C; positivity
  induction L generalizing T F with
  | zero =>
    have ft' := card_le_card ft
    have ts' := card_le_card ts
    have te := eq_of_subset_of_card_le ts (by omega)
    have fe := eq_of_subset_of_card_le ft (by omega)
    subst F
    subst T
    simp only [den, sdiff_self, Finset.bot_eq_empty, prod_empty, mul_one, pow_zero, pow_one, ← hn]
    exact Nat.le_mul_of_pos_left _ hc
  | succ L ih =>
    let D := den T F
    let B := C*D
    have ok : k+1 ∉ T ∨ k+1 ∈ F := safe.imp_left (fun g v => g (ts v))
    obtain ⟨hd,ne⟩ := gapPlus151 k S T F a hk ok h ft ts
    have pos : 0 < B := Nat.mul_pos hc hd
    by_cases small : n ≤ B
    · exact small.trans (Nat.le_self_pow (by positivity) B)
    have ex : (∃ p ∈ S \ T, p ≤ B) ∨ (∃ p ∈ T \ F, p^(a p) ≤ B) := by
      by_contra! hno
      obtain ⟨lo,hi⟩ := approx151 n k S T F a hk h ft ts hn he B pos hno.1 hno.2
      exact breakGap151 n k D _ B S.card hk hd rfl (by omega) ne lo hi
    obtain ⟨U,V,_,fv,vu,us,count,bnd⟩ :=
      stepDen151 S T F a (fun p ps => (h p ps).1) ft ts B ex
    have hn' := ih U V vu us (safe.imp_right (fun g => fv g)) (by omega)
    have next : C*den U V ≤ B^2 := by
      have hh := Nat.mul_le_mul_left C bnd
      exact le_trans hh (le_of_eq (by change C*(B*D)=B^2; unfold B; ring))
    rw [pow_succ' 2 L, pow_mul]
    exact hn'.trans (Nat.pow_le_pow_left next _)

theorem explicit151 (n k : ℕ) (hk : 1<k) (hn : 0<n)
    (hf : ∀ p : ℕ, Nat.Prime p → p ∣ n → k<p)
    (eq : k*(∑ d ∈ n.divisors, d)=(k+1)*n+(k-1))
    (safe : k+1 ∉ n.primeFactors) :
    let s := n.primeFactors.card
    n ≤ ((k+2)*(s+1))^(4^s) := by
  intro s
  obtain ⟨h,prod,e⟩ := pack151 n k hn hf eq
  have t := iterate151 n k _ _ hk h prod e (2*s) ∅ ∅ (by simp) (by simp)
    (.inl safe) (by unfold s; simp)
  simpa only [prod_empty,sdiff_self, Finset.bot_eq_empty,mul_one,pow_mul,show (2:ℕ)^2 = 4 by decide] using t

theorem explicitPlus151 (n k : ℕ) (hk : 1<k) (hn : 0<n)
    (hf : ∀ p : ℕ, Nat.Prime p → p ∣ n → k<p)
    (eq : k*(∑ d ∈ n.divisors, d)=(k+1)*n+(k-1))
    (inside : k+1 ∈ n.primeFactors) :
    let s := n.primeFactors.card
    n ≤ ((k+2)*(s+1)*(k+1)^(n.factorization (k+1)))^(4^(s-1)) := by
  intro s
  obtain ⟨h,prod,e⟩ := pack151 n k hn hf eq
  have t := iterate151 n k _ _ hk h prod e (2*(s-1)) {k+1} {k+1} Subset.rfl
    (singleton_subset_iff.mpr inside) (.inr (mem_singleton_self _)) (by
      simp only [card_singleton];unfold s;omega)
  simpa only [prod_singleton,sdiff_self,Finset.bot_eq_empty,prod_empty,mul_one,
    pow_mul,show (2:ℕ)^2 = 4 by decide] using t

lemma atMost151 (p a : ℕ) (hp : 1<p) :
    (∑ i ∈ range (a+1), p^i)*(p-1) < p*p^a := by
  have g : (∑ i ∈ range (a+1), p^i)*(p-1)+1 = p^(a+1) := by
    simpa only [Nat.sub_add_cancel hp.le] using geom_sum_mul_add (p-1) (a+1)
  rw [pow_succ'] at g
  omega

lemma raw151 (p q r a b c : ℕ) (hp : 1<p) (hq : 1<q) (hr : 1<r)
    (e : 5*((∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i)*
      (∑ i ∈ range (c+1), r^i)) = 6*(p^a*q^b*r^c)+4) :
    6*(p-1)*(q-1)*(r-1) < 5*p*q*r := by
  have ep := (atMost151 p a hp).le
  have eq := (atMost151 q b hq).le
  have er := (atMost151 r c hr).le
  have h := Nat.mul_le_mul_right 5 (Nat.mul_le_mul (Nat.mul_le_mul ep eq) er)
  have he := congrArg (fun t : ℕ => t*((p-1)*(q-1)*(r-1))) e
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p^a*q^b*r^c))
  have pos : 0 < (p-1)*(q-1)*(r-1) := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  nlinarith only [h,he,pos]

lemma range151 (p q r : ℕ) (kp : 5<p) (pq : p<q) (qr : q<r)
    (h : 6*(p-1)*(q-1)*(r-1) < 5*p*q*r) (np : p ≠ 6) :
    p < 17 ∧ q < 73 ∧ 6*(p-1)*(q-1)*(q-1) < 5*p*q*q := by
  have bound : 6*(p-1)*(q-1)*(q-1) < 5*p*q*q := by
    have d : r*(q-1) ≤ q*(r-1) := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_comm r q]; omega
    have g := Nat.mul_le_mul_left (6*(p-1)*(q-1)) d
    have t := Nat.mul_lt_mul_of_pos_right h (show 0<q by omega)
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
    nlinarith only [g,t]
  refine ⟨?_,?_,bound⟩
  · by_contra! e
    have d := Nat.mul_le_mul (Nat.mul_le_mul (show 16*p ≤ 17*(p-1) by omega)
      (show 16*q ≤ 17*(q-1) by omega)) (show 16*q ≤ 17*(q-1) by omega)
    nlinarith only [bound,d,show 0 ≤ p*q*q by omega]
  · by_contra! e
    have d := Nat.mul_le_mul (Nat.mul_le_mul (show 6*p ≤ 7*(p-1) by omega)
      (show 72*q ≤ 73*(q-1) by omega)) (show 72*q ≤ 73*(q-1) by omega)
    nlinarith only [bound,d,show 0 ≤ p*q*q by omega]

lemma pair151 (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (pq : p<q)
    (kp : 5<p) (cut : p ≠ 7 ∨ 37 ≤ q) :
    5*p*q < 6*(p-1)*(q-1) := by
  by_cases e : p = 7
  · subst p; omega
  have eleven : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> contradiction
  have thirteen : 13 ≤ q := by
    by_contra! h
    have : q = 12 := by omega
    subst q
    norm_num at hq
  have d := Nat.mul_le_mul (show 10*p ≤ 11*(p-1) by omega)
    (show 12*q ≤ 13*(q-1) by omega)
  nlinarith only [d,show 0<p*q by positivity]

lemma clip151 (p a t : ℕ) (hp : 1<p) (ha : 0<a) (ht : 0<t) :
    ∃ j : Fin t, j.val+1=min a t ∧
    let u := j.val+1
    let m := p^u
    let v := (p^(u+1)-1)/(p-1)
    let M := if u = t then p-1 else m
    let V := if u = t then p else v
    let s := ∑ i ∈ range (a+1), p^i
    0 < m ∧ m ≤ p^a ∧ v*p^a ≤ s*m ∧ 0 < M ∧ s*M ≤ V*p^a := by
  let u := min a t
  have pos : 0 < u := lt_min ha ht
  have ue : u-1+1=u := by omega
  refine ⟨⟨u-1, by unfold u; omega⟩, ue, ?_⟩
  dsimp only
  rw [ue]
  have lt : 0 < p-1 := by omega
  have ge (i : ℕ) : (∑ j ∈ range (i+1), p^j)*(p-1)+1 = p^(i+1) := by
    simpa only [Nat.sub_add_cancel hp.le] using geom_sum_mul_add (p-1) (i+1)
  have ex : (p^(u+1)-1)/(p-1) = ∑ i ∈ range (u+1), p^i := by
    rw [← ge u, Nat.add_sub_cancel, Nat.mul_div_cancel _ lt]
  rw [ex]
  have hu : p^u ≤ p^a := Nat.pow_le_pow_right (by omega) (min_le_left _ _)
  refine ⟨by positivity,hu,?_,?_,?_⟩
  · have g1 := congrArg (fun z : ℕ => z*p^a) (ge u)
    have g2 := congrArg (fun z : ℕ => z*p^u) (ge a)
    rw [pow_succ p u] at g1
    rw [pow_succ p a] at g2
    apply le_of_mul_le_mul_right _ lt
    nlinarith only [hu,g1,g2]
  · split <;> positivity
  · split
    · exact (atMost151 p a hp).le
    · have h : u = a := by unfold u at *; omega
      rw [h]

lemma squeeze151 {x y m v M V z w : ℕ} (hm : 0 < m) (sm : m≤x)
    (lo : v*x ≤ y*m) (hM : 0 < M) (hi : y*M ≤ V*x)
    (e : 5*(y*w)=6*(x*z)+4) :
    5*v*w ≤ 6*m*z+4 ∧ 6*M*z < 5*V*w := by
  have hx := hm.trans_le sm
  constructor
  · have g := Nat.mul_le_mul_right (5*w) lo
    have d := congrArg (fun t : ℕ => t*m) e
    apply le_of_mul_le_mul_right _ hx
    nlinarith only [d,g,sm]
  · have g := Nat.mul_le_mul_right (5*w) hi
    have d := congrArg (fun t : ℕ => t*M) e
    apply lt_of_mul_lt_mul_right _ hx.le
    nlinarith only [d,g,hM]

lemma tailCut151 (p d t : ℕ) :
    (∑ i ∈ range (d+1), p^i) * p^t ≤ ∑ i ∈ range (d+t+1), p^i := by
  rw [show d+t+1 = t+(d+1) by omega, sum_range_add _ t (d+1), sum_mul]
  apply le_trans _ (Nat.le_add_left _ _)
  exact le_of_eq (sum_congr rfl fun i _ => by rw [pow_add, mul_comm])

lemma fiveCut151 (p q r a b c : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (pq : p<q) (qr : q<r) (kp : 5<p) (ha : 0<a) (hb : 0<b)
    (e : 5*((∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i)*
      (∑ i ∈ range (c+1), r^i)) = 6*(p^a*q^b*r^c)+4) : p≠7 ∨ (2≤a ∧ 37≤q) := by
  have po := hp.odd_of_ne_two (by omega)
  have qo := hq.odd_of_ne_two (by omega)
  have ro := hr.odd_of_ne_two (by omega)
  by_cases eq : p = 7
  case neg => exact .inl eq
  subst p
  have a2 : 2 ≤ a := by
    by_contra! h
    have one : a = 1 := by omega
    subst a
    have odd : Odd (7^1*q^b*r^c) := (po.pow.mul qo.pow).mul ro.pow
    rw [Nat.odd_iff] at odd
    have div : 4 ∣ 6*(7^1*q^b*r^c)+4 := by
      rw [← e]
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    omega
  refine .inr ⟨a2, ?_⟩
  have q32 : 32 ≤ q := by
    by_contra! small
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le a2
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
    have left : 57*7^u ≤ ∑ i ∈ range (2+u+1), (7:ℕ)^i := by
      simpa only [show (∑ i ∈ range (2+1), (7:ℕ)^i) = 57 by decide] using tailCut151 7 2 u
    have mid : (q+1)*q^v ≤ ∑ i ∈ range (1+v+1), q^i := by
      have init : (∑ i ∈ range (1+1), q^i) = q+1 := by
        rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]
      simpa only [init] using tailCut151 q 1 v
    have last : r^c ≤ ∑ i ∈ range (c+1), r^i := by
      rw [sum_range_succ]
      omega
    have bound := (Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.mul_le_mul left mid) last)).trans e.le
    rw [pow_add 7 2 u, pow_add q 1 v, pow_one] at bound
    have extra := Nat.mul_le_mul_right (7^u*q^v*r^c) (show 9*q+6 ≤ 285 by omega)
    have pos : 1 ≤ 7^u*q^v*r^c := by
      have := hq.pos
      have := hr.pos
      exact Nat.one_le_of_lt (by positivity)
    linarith only [bound, extra, pos]
  by_contra! lt
  interval_cases q <;> norm_num at hq

-- Each final bin covers every exponent at or above its endpoint.
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem test151 :
    let lo (p a : ℕ) := (p^(a+1)-1)/(p-1)
    let top (p a t : ℕ) := if a=t then p else lo p a
    let bot (p a t : ℕ) := if a=t then p-1 else p^a
    ∀ i : Fin 17, ∀ j : Fin 73,
    let p := i.val
    let q := j.val
    5 < p → p < q → p.Prime → q.Prime → (p ≠ 7 ∨ 37 ≤ q) →
    6*(p-1)*(q-1)*(q-1) < 5*p*q*q →
    ∀ u v : Fin 8, (p ≠ 7 ∨ 2 ≤ u.val+1) →
    let a := u.val+1
    let b := v.val+1
    let m := p^a*q^b
    let w := lo p a * lo q b
    let M := bot p a 8 * bot q b 8
    let W := top p a 8 * top q b 8
    let l := max (q+1) ((6*m-5)/(6*m-5*w))
    let hi := (6*M-1)/(6*M-5*W)+1
    5*W < 6*M ∧ ∀ d : Fin (hi-l), ∀ z : Fin 4,
      let r := l+d.val
      let c := z.val+1
      6*m*r^c+4 < 5*w*lo r c ∨ 5*W*top r c 4 ≤ 6*M*bot r c 4 := by
  decide +kernel

lemma mulClip151 {x y m v M V z w t u T U : ℕ}
    (hm : 0 < m) (sm : m≤x) (lo : v*x ≤ y*m) (hM : 0 < M) (hi : y*M ≤ V*x)
    (ht : 0 < t) (st : t≤z) (lo' : u*z ≤ w*t) (hT : 0 < T) (hi' : w*T ≤ U*z) :
    0 < m*t ∧ m*t ≤ x*z ∧ (v*u)*(x*z) ≤ (y*w)*(m*t) ∧
    0 < M*T ∧ (y*w)*(M*T) ≤ (V*U)*(x*z) := by
  refine ⟨Nat.mul_pos hm ht, Nat.mul_le_mul sm st, ?_, Nat.mul_pos hM hT, ?_⟩
  · rw [mul_mul_mul_comm v u x z, mul_mul_mul_comm y w m t]
    exact Nat.mul_le_mul lo lo'
  · rw [mul_mul_mul_comm y w M T, mul_mul_mul_comm V U x z]
    exact Nat.mul_le_mul hi hi'

lemma finalCut151 {x y m v M V z w t u T U : ℕ}
    (hm : 0 < m) (sm : m≤x) (lo : v*x ≤ y*m) (hM : 0 < M) (hi : y*M ≤ V*x)
    (ht : 0 < t) (st : t≤z) (lo' : u*z ≤ w*t) (hT : 0 < T) (hi' : w*T ≤ U*z)
    (e : 5*(y*w) = 6*(x*z)+4) :
    5*v*u ≤ 6*m*t+4 ∧ 6*M*T < 5*V*U := by
  obtain ⟨h, s, l, H, L⟩ := mulClip151 hm sm lo hM hi ht st lo' hT hi'
  have e' : 5*((y*w)*1) = 6*((x*z)*1)+4 := by simpa only [mul_one] using e
  simpa only [mul_one, mul_assoc] using squeeze151 h s l H L e'

lemma middle151 {x y m v M V q r c : ℕ}
    (hm : 0 < m) (sm : m≤x) (lo : v*x ≤ y*m) (hM : 0 < M) (hi : y*M ≤ V*x)
    (gc : 0<c) (hr : 1<r) (qr : q<r) (gap : 5*V < 6*M)
    (e : 5*(y*(∑ i ∈ range (c+1), r^i)) = 6*(x*r^c)+4) :
    max (q+1) ((6*m-5)/(6*m-5*v)) ≤ r ∧ r < (6*M-1)/(6*M-5*V)+1 := by
  have rz : r ≤ r^c := Nat.le_of_dvd (pow_pos hr.pos c) (dvd_pow_self r gc.ne')
  have lower : (r+1)*r^c ≤ (∑ i ∈ range (c+1), r^i)*r := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c from gc)
    have h := tailCut151 r 1 t
    have init : (∑ i ∈ range (1+1), r^i) = r+1 := by
      rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]
    rw [init] at h
    rw [pow_add, pow_one, mul_comm r (r^t), ← mul_assoc]
    exact Nat.mul_le_mul_right r h
  obtain ⟨l,u⟩ := finalCut151 hm sm lo hM hi hr.pos rz lower
    (by omega : 0 < r-1) (atMost151 r c hr).le e
  refine ⟨max_le qr ?_, ?_⟩
  · by_cases d : 0 < 6*m-5*v
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul d, Nat.mul_sub]
      rw [mul_comm (r+1) (6*m), mul_comm (r+1) (5*v)]
      rw [mul_add (6*m), mul_one]
      omega
    · rw [show 6*m-5*v = 0 by omega, Nat.div_zero]
      exact Nat.zero_le _
  · apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 6*M-5*V), Nat.mul_sub,
      mul_comm r (6*M), mul_comm r (5*V)]
    rw [Nat.mul_sub, mul_one] at u
    omega


set_option maxHeartbeats 1200000 in
theorem noThree151 (p q r a b c : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (pq : p<q) (qr : q<r) (kp : 5<p) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (e : 5*((∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i)*
      (∑ i ∈ range (c+1), r^i)) = 6*(p^a*q^b*r^c)+4) : False := by
  have cut := fiveCut151 p q r a b c hp hq hr pq qr kp ha hb e
  have np : p ≠ 6 := by rintro rfl; norm_num at hp
  obtain ⟨pp,qq,d⟩ := range151 p q r kp pq qr
    (raw151 p q r a b c hp.one_lt hq.one_lt hr.one_lt e) np
  obtain ⟨u,eu,um,us,ul,uM,uh⟩ := clip151 p a 8 hp.one_lt ha (by decide)
  obtain ⟨v,ev,vm,vs,vl,vM,vh⟩ := clip151 q b 8 hq.one_lt hb (by decide)
  obtain ⟨z,ez,zm,zs,zl,zM,zh⟩ := clip151 r c 4 hr.one_lt hc (by decide)
  obtain ⟨hm,sm,lo,hM,hi⟩ := mulClip151 um us ul uM uh vm vs vl vM vh
  obtain ⟨gap,test⟩ := test151 ⟨p,pp⟩ ⟨q,qq⟩ kp pq hp hq (cut.imp_right And.right) d u v
    (cut.imp_right (fun g => by rw [eu]; exact le_min g.1 (by decide)))
  obtain ⟨lb,ub⟩ := middle151 hm sm lo hM hi hc hr.one_lt qr gap e
  have check := finalCut151 hm sm lo hM hi zm zs zl zM zh e
  let m := p^(u.val+1)*q^(v.val+1)
  let w := ((p^(u.val+1+1)-1)/(p-1))*((q^(v.val+1+1)-1)/(q-1))
  let l := max (q+1) ((6*m-5)/(6*m-5*w))
  change l ≤ r at lb
  have sub (j : ℕ) (g : r < j) : r-l < j-l := by omega
  have res := test ⟨r-l,sub _ ub⟩ z
  dsimp only at res
  have eq : l+(r-l) = r := Nat.add_sub_of_le lb
  unfold l m w at eq
  rw [eq] at res
  exact res.elim (not_lt_of_ge check.1) (not_le_of_gt check.2)

theorem shapes151 (n : ℕ) (hn : 1 < n) (h : n.primeFactors.card ≤ 3) :
    (∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n=p^a) ∨
    (∃ p q a b : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ 0 < a ∧ 0 < b ∧ n=p^a*q^b) ∨
    (∃ p q r a b c : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      p<q ∧ q<r ∧ 0<a ∧ 0<b ∧ 0<c ∧ n=p^a*q^b*r^c) := by
  have nz : n ≠ 0 := by omega
  have data (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ 0 < n.factorization p := by
    obtain ⟨prime, div, _⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨prime, prime.factorization_pos_of_dvd nz div⟩
  have eq := Nat.prod_primeFactors_pow_factorization nz
  obtain ⟨p, hp, mp⟩ := exists_min_image n.primeFactors id (Nat.nonempty_primeFactors.mpr hn)
  obtain ⟨pp, pa⟩ := data p hp
  rw [← mul_prod_erase _ _ hp] at eq
  by_cases ep : n.primeFactors.erase p = ∅
  · rw [ep, prod_empty, mul_one] at eq
    exact .inl ⟨p, _, pp, pa, eq⟩
  obtain ⟨q, hq, mq⟩ := exists_min_image _ id (nonempty_iff_ne_empty.mpr ep)
  obtain ⟨qp, qb⟩ := data q (mem_erase.mp hq).2
  have pq : p < q := lt_of_le_of_ne (mp q (mem_erase.mp hq).2) (mem_erase.mp hq).1.symm
  rw [← mul_prod_erase _ _ hq] at eq
  by_cases eq' : (n.primeFactors.erase p).erase q = ∅
  · rw [eq', prod_empty, mul_one] at eq
    exact .inr (.inl ⟨p, q, _, _, pp, qp, pq, pa, qb, eq⟩)
  have size : ((n.primeFactors.erase p).erase q).card = 1 := by
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr eq')
    rw [card_erase_of_mem hq, card_erase_of_mem hp] at pos ⊢
    omega
  obtain ⟨r, er⟩ := card_eq_one.mp size
  have hr : r ∈ (n.primeFactors.erase p).erase q := by rw [er]; exact mem_singleton_self _
  obtain ⟨rp, rc⟩ := data r (mem_erase.mp (mem_erase.mp hr).2).2
  have qr : q < r := lt_of_le_of_ne (mq r (mem_erase.mp hr).2) (mem_erase.mp hr).1.symm
  rw [er, prod_singleton, ← mul_assoc] at eq
  exact .inr (.inr ⟨p, q, r, _, _, _, pp, qp, rp, pq, qr, pa, qb, rc, eq⟩)

lemma sumsTwo151 (p q a b : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (pq : p<q) :
    (∑ d ∈ (p^a*q^b).divisors, d) =
      (∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i) := by
  have co : Nat.Coprime (p^a) (q^b) :=
    Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).mpr pq.ne)
  rw [co.sum_divisors_mul, Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hq]

lemma sums151 (p q r a b c : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (pq : p<q) (qr : q<r) :
    (∑ d ∈ (p^a*q^b*r^c).divisors, d) =
      (∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i)*(∑ i ∈ range (c+1), r^i) := by
  have co : Nat.Coprime (p^a*q^b) (r^c) := Nat.Coprime.mul_left
    (Nat.Coprime.pow a c ((Nat.coprime_primes hp hr).mpr (pq.trans qr).ne))
    (Nat.Coprime.pow b c ((Nat.coprime_primes hq hr).mpr qr.ne))
  rw [co.sum_divisors_mul, sumsTwo151 p q a b hp hq pq, Nat.sum_divisors_prime_pow hr]

theorem noTwo151 (p q a b : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pq : p<q) (kp : 5<p) (ha : 0<a) (hb : 0<b)
    (e : 5*((∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i)) =
      6*(p^a*q^b)+4) : False := by
  obtain ⟨r,qr,hr⟩ := Nat.exists_infinite_primes (q+1)
  have cut := fiveCut151 p q r a b 0 hp hq hr pq qr kp ha hb (by simpa using e)
  have bound := pair151 p q hp hq pq kp (cut.imp_right And.right)
  have small := Nat.mul_le_mul (atMost151 p a hp.one_lt).le (atMost151 q b hq.one_lt).le
  have d := Nat.mul_lt_mul_of_pos_right bound (show 0<p^a*q^b from Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
  have m := congrArg (fun t : ℕ => t*((p-1)*(q-1))) e
  nlinarith only [d,m,small,show 0≤(p-1)*(q-1) by omega]

theorem four151 {n : ℕ} (hyp : IsHyperperfect 5 n) : 4 ≤ n.primeFactors.card := by
  by_contra! h
  have eq := (sigma151 5 n (by decide) hyp.2.1).mp hyp
  have prime := all_factors_gt hyp
  rcases shapes151 n hyp.2.1 (by omega) with
    ⟨p,a,hp,ha,rfl⟩|⟨p,q,a,b,hp,hq,pq,ha,hb,rfl⟩|⟨p,q,r,a,b,c,hp,hq,hr,pq,qr,ha,hb,hc,rfl⟩
  · exact not_prime_pow hp ha hyp
  · rw [sumsTwo151 p q a b hp hq pq] at eq
    exact noTwo151 p q a b hp hq pq (prime p hp (dvd_mul_of_dvd_left
      (dvd_pow_self _ ha.ne') _)) ha hb eq
  · rw [sums151 p q r a b c hp hq hr pq qr] at eq
    exact noThree151 p q r a b c hp hq hr pq qr (prime p hp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _)) ha hb hc eq

theorem spec151 (p a m : ℕ) (hp : Nat.Prime p) (h5 : 5<p) (ep : p%4=1)
    (ea : a%4=1) (hm : 0 < m) (nd : ¬ p ∣ m)
    (eq : 5*(∑ d ∈ (p^a*m^2).divisors, d) = 6*(p^a*m^2)+4) :
    (p%60 = 1 ∨ p%60 = 49) ∧ 61 ≤ p := by
  have p3 : p%3 = 1 := by
    have nd3 : ¬ 3 ∣ p := fun d =>
      (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d)
    by_contra neg
    have div : 3 ∣ 1+p := by omega
    have pairs (t : ℕ) : 3 ∣ ∑ i ∈ range (t*2), p^i := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, sum_range_succ, sum_range_succ, add_assoc,
          show p^(t*2) + p^(t*2+1) = p^(t*2)*(1+p) by ring]
        exact dvd_add ih (dvd_mul_of_dvd_right div _)
    have all := pairs ((a+1)/2)
    rw [show (a+1)/2*2 = a+1 by omega] at all
    have cp := Nat.Coprime.pow a 2 (hp.coprime_iff_not_dvd.mpr nd)
    rw [cp.sum_divisors_mul, Nat.sum_divisors_prime_pow hp] at eq
    have d : 3 ∣ 6*(p^a*m^2)+4 := by
      rw [← eq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left all _) _
    omega
  have p5 : p%5 = 1 ∨ p%5 = 4 := by
    have sq : ∃ u : ℕ, 0 < u ∧ p^a*m^2 = p*u^2 := by
      refine ⟨p^(a/2)*m, by positivity, ?_⟩
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ', show a/2*2+1 = a by omega]
    obtain ⟨u, _, hu⟩ := sq
    have h : (p*u^2)%5 = 1 := by omega
    rw [Nat.mul_mod, Nat.pow_mod] at h
    rcases (show u%5=0 ∨ u%5=1 ∨ u%5=2 ∨ u%5=3 ∨ u%5=4 by omega) with
      h₀ | h₀ | h₀ | h₀ | h₀ <;> rw [h₀] at h <;> norm_num at h <;> omega
  have e : p%60 = 1 ∨ p%60 = 49 := by omega
  have ne : p ≠ 49 := fun h => (by decide : ¬ Nat.Prime 49) (h ▸ hp)
  exact ⟨e, by omega⟩


theorem choose151 (k A p a : ℕ) (hk : 1 < k) (hA : 0 < A) (hp : Nat.Prime p)
    (ha : 0<a) (nd : ¬ p ∣ A) (hyp : IsHyperperfect k (A*p^a)) :
    let C := k * (∑ d ∈ A.divisors, d)
    let B := (k+1)*A - C
    let D := C-B*(p-1)
    let U := C+(k-1)*(p-1)
    0 < B ∧ (p = (C-k+1)/B ∨ p = C/B + 1) ∧
      a = Nat.log p (U/D) ∧ p^a*D = U := by
  intro C B D U
  have eq := (sigma151 _ _ hk hyp.2.1).mp hyp
  have kp := all_factors_gt hyp p hp (dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _)
  obtain ⟨hb,ld,_,_,_,one,two⟩ := finishBounds151 hk hA hp kp ha nd eq
  have pow : p^a * D = U := (finish151 hk hA hp ha nd).mp eq
  have hd : 0 < D := Nat.sub_pos_of_lt ld
  refine ⟨hb,?_,?_,pow⟩
  · rcases (show a = 1 ∨ 2 ≤ a by omega) with h|h
    · exact .inl (one h).2
    · exact .inr (two h).2.2.2
  · rw [← pow, Nat.mul_div_cancel _ hd, Nat.log_pow hp.one_lt]

theorem complete151 (k A p a : ℕ) (hk : 1 < k) (hA : 0 < A) (hp : Nat.Prime p)
    (ha : 0<a) (nd : ¬ p ∣ A)
    (eq : let C := k*(∑ d ∈ A.divisors, d)
          let B := (k+1)*A-C
          p^a*(C-B*(p-1)) = C+(k-1)*(p-1)) :
    ∃ n, IsHyperperfect k n := by
  have hgt : 1 < A*p^a :=
    (Nat.one_lt_pow ha.ne' hp.one_lt).trans_le (Nat.le_mul_of_pos_left _ hA)
  exact ⟨A*p^a, (sigma151 _ _ hk hgt).mpr ((finish151 hk hA hp ha nd).mpr eq)⟩

lemma size151 (k A p a : ℕ) (hk : 1<k) (hA : 0 < A) (hp : Nat.Prime p)
    (ha : 0<a) (nd : ¬ p ∣ A) (hyp : IsHyperperfect k (A*p^a)) :
    (A*p^a).primeFactors.card = A.primeFactors.card+1 ∧
    (¬ Nat.Prime (k+1) → A ≤ ((k+2)*(A.primeFactors.card+2))^(4^(A.primeFactors.card+1))) := by
  have size : (A*p^a).primeFactors.card = A.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul hA.ne' (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_prime_pow ha.ne' hp,union_comm,singleton_union,
        card_insert_of_notMem (fun t => nd (Nat.mem_primeFactors.mp t).2.1)]
  refine ⟨size,fun comp => ?_⟩
  have h := explicit151 (A*p^a) k hk (Nat.mul_pos hA (pow_pos hp.pos _))
    (all_factors_gt hyp) ((sigma151 _ _ hk hyp.2.1).mp hyp)
    (fun t => comp (Nat.mem_primeFactors.mp t).1)
  dsimp only at h
  rw [size] at h
  exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos a)) h

lemma oddShape151 (k n : ℕ) (hk : 1<k) (odd : Odd k) (hyp : IsHyperperfect k n) :
    ∃ m p a : ℕ, 0 < m ∧ Nat.Prime p ∧ p%4 = 1 ∧ a%4 = 1 ∧
      ¬ p ∣ m^2 ∧ n = m^2*p^a := by
  obtain ⟨p,a,m,hp,ep,ea,e,nd⟩ := euler151 n k odd hk (odd151 hk hyp)
    ((sigma151 _ _ hk hyp.2.1).mp hyp)
  have hm : 0 < m := Nat.pos_of_ne_zero (fun t => nd (by rw [t]; exact dvd_zero _))
  exact ⟨m,p,a,hm,hp,ep,ea,fun t => nd (hp.dvd_of_dvd_pow t),e.trans (mul_comm _ _)⟩

lemma anyShape151 (k n : ℕ) (hyp : IsHyperperfect k n) :
    ∃ A p a : ℕ, 0 < A ∧ Nat.Prime p ∧ 0 < a ∧ ¬ p ∣ A ∧ n = A*p^a := by
  have hp := Nat.minFac_prime hyp.2.1.ne'
  obtain ⟨a,A,nd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n ≠ 0 by have := hyp.2.1; omega) n.minFac hp.ne_one
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega,pow_zero,one_mul] at e
    exact nd (by rw [← e];exact Nat.minFac_dvd n)
  exact ⟨A,n.minFac,a,Nat.pos_of_ne_zero (fun t => nd (by rw [t];exact dvd_zero _)),
    hp,ha,nd,e.trans (mul_comm _ _)⟩

-- Each cofactor leaves two integer candidates for the missing prime.
-- Its exponent is determined by the candidate, with a final exact check.
-- H1 needs a square cofactor with at least three distinct prime factors.
def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧
    let A := m^2
    let t := A.primeFactors.card
    3 ≤ t ∧ A ≤ (7*(t+2))^(4^(t+1)) ∧
    let C := 5*(∑ d ∈ A.divisors, d)
    let B := 6*A-C
    0 < B ∧ ∃ p : ℕ, (p = (C-5+1)/B ∨ p = C/B+1) ∧ p.Prime ∧ ¬ p ∣ A ∧
      (p%60 = 1 ∨ p%60 = 49) ∧ 61 ≤ p ∧
      let D := C-B*(p-1)
      let U := C+4*(p-1)
      let a := Nat.log p (U/D)
      a%4 = 1 ∧ p^a*D = U

-- Remaining odd parameters, with one square and a deterministic final test.
def H2 : Prop :=
  ∀ k ≥ 2, Odd k → k ≠ 5 → k ∉ ({1,2,3,6,11,12,18,30} : Finset ℕ) →
    ∃ m : ℕ, 0 < m ∧
      let A := m^2
      let t := A.primeFactors.card
      A ≤ ((k+2)*(t+2))^(4^(t+1)) ∧
      let C := k*(∑ d ∈ A.divisors, d)
      let B := (k+1)*A-C
      0 < B ∧ ∃ p : ℕ, (p = (C-k+1)/B ∨ p = C/B+1) ∧ p.Prime ∧ ¬ p ∣ A ∧
        p%4 = 1 ∧
        let D := C-B*(p-1)
        let U := C+(k-1)*(p-1)
        let a := Nat.log p (U/D)
        a%4 = 1 ∧ p^a*D = U

-- For even k the cofactor need not be a square. The same size bound
-- applies when k+1 is composite.
def H3 : Prop :=
  ∀ k ≥ 2, Even k → k ∉ ({1,2,3,6,11,12,18,30} : Finset ℕ) →
    ∃ A : ℕ, 0 < A ∧
      let t := A.primeFactors.card
      (¬ (k+1).Prime → A ≤ ((k+2)*(t+2))^(4^(t+1))) ∧
      let C := k*(∑ d ∈ A.divisors, d)
      let B := (k+1)*A-C
      0 < B ∧ ∃ p : ℕ, (p = (C-k+1)/B ∨ p = C/B+1) ∧ p.Prime ∧ ¬ p ∣ A ∧
        let D := C-B*(p-1)
        let U := C+(k-1)*(p-1)
        let a := Nat.log p (U/D)
        0 < a ∧ p^a*D = U

theorem five151 : H1 ↔ ∃ n, IsHyperperfect 5 n := by
  constructor
  · rintro ⟨m,hm,_,_,_,p,_,hp,nd,_,_,ha,e⟩
    exact complete151 5 (m^2) p _ (by decide) (pow_pos hm _) hp (by omega) nd e
  · rintro ⟨n,hyp⟩
    obtain ⟨m,p,a,hm,hp,ep,ea,nd,rfl⟩ :=
      oddShape151 5 n (by decide) (by decide) hyp
    have ha : 0 < a := by omega
    have kp := all_factors_gt hyp p hp (dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _)
    have num := four151 hyp
    obtain ⟨sz,bound⟩ := size151 5 _ _ _ (by decide) (pow_pos hm _) hp ha nd hyp
    obtain ⟨hb,pick,ex,eq⟩ := choose151 5 _ _ _ (by decide) (pow_pos hm _) hp ha nd hyp
    have e := (sigma151 _ _ (by decide) hyp.2.1).mp hyp
    rw [mul_comm (m^2) (p^a)] at e
    obtain ⟨good,low⟩ := spec151 p a m hp kp ep ea hm
      (fun h => nd (dvd_pow h (by decide : (2:ℕ) ≠ 0))) e
    exact ⟨m,hm,by omega,bound (by decide),hb,p,pick,hp,nd,good,low,
      ex ▸ ea,by rw [← ex]; exact eq⟩

theorem odds151 : H2 ↔ ∀ k ≥ 2, Odd k → k ≠ 5 →
    k ∉ ({1,2,3,6,11,12,18,30} : Finset ℕ) → ∃ n, IsHyperperfect k n := by
  constructor
  · intro h k hk odd ne out
    obtain ⟨m,hm,_,_,p,_,hp,nd,_,ha,e⟩ := h k hk odd ne out
    exact complete151 k (m^2) p _ hk (pow_pos hm _) hp (by omega) nd e
  · intro h k hk odd ne out
    obtain ⟨n,hyp⟩ := h k hk odd ne out
    obtain ⟨m,p,a,hm,hp,ep,ea,nd,rfl⟩ := oddShape151 k n hk odd hyp
    have ha : 0 < a := by omega
    have comp : ¬ (k+1).Prime := by
      intro pr
      have hh := pr.odd_of_ne_two (by omega)
      rw [Nat.odd_iff] at hh odd
      omega
    have bound := (size151 k _ _ _ hk (pow_pos hm _) hp ha nd hyp).2 comp
    obtain ⟨hb,pick,ex,eq⟩ := choose151 k _ _ _ hk (pow_pos hm _) hp ha nd hyp
    exact ⟨m,hm,bound,hb,p,pick,hp,nd,ep,ex ▸ ea,by rw [← ex]; exact eq⟩

theorem evens151 : H3 ↔ ∀ k ≥ 2, Even k →
    k ∉ ({1,2,3,6,11,12,18,30} : Finset ℕ) → ∃ n, IsHyperperfect k n := by
  constructor
  · intro h k hk even out
    obtain ⟨A,hA,_,_,p,_,hp,nd,ha,e⟩ := h k hk even out
    exact complete151 k A p _ hk hA hp ha nd e
  · intro h k hk even out
    obtain ⟨n,hyp⟩ := h k hk even out
    obtain ⟨A,p,a,hA,hp,ha,nd,rfl⟩ := anyShape151 k n hyp
    have bound := (size151 k _ _ _ hk hA hp ha nd hyp).2
    obtain ⟨hb,pick,ex,eq⟩ := choose151 k _ _ _ hk hA hp ha nd hyp
    exact ⟨A,hA,bound,hb,p,pick,hp,nd,ex ▸ ha,by rw [← ex]; exact eq⟩

theorem main : H1 → H2 → H3 → OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2.H2 := by
  intro five odds evens k hk out
  have two : 2 ≤ k := by
    have one : k ≠ 1 := fun e => out (by rw [e];decide)
    omega
  by_cases eq : k = 5
  · subst k
    exact five151.mp five
  rcases Nat.even_or_odd k with even|odd
  · exact evens151.mp evens k two even out
  · exact odds151.mp odds k two odd eq out

end OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2_H2_R1
