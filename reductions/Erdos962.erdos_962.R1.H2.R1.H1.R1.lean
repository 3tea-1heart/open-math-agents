import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1

-- Reduction Erdos962.erdos_962.R1.H2.R1.H1.R1 of step Erdos962.erdos_962.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos962_erdos_962_R1_H2_R1_H1_R1

open Filter Finset

/- Write t = 2^b and group r so 2t⁸ ≤ r < 512t⁸. We first rule out
m < t²⁰ by the near-square argument of Erdős and Sárközy, Utilitas
Mathematica 16 (1979), Theorem 2. The explicit construction also
follows the exposition of
L250 in Smooth integers in every short block on erdosproblems.ai. -/

private theorem no_triple {m r c u v : ℕ}
    (h : ∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ m+i)
    (hlo : m < c*(u*v)) (hhi : c*(u*v) ≤ m+r)
    (hc : c ≤ r) (hu : u ≤ r) (hv : v ≤ r) : False := by
  obtain ⟨p, hp, hpr, hpd⟩ := h (c*(u*v)-m) ⟨by omega, by omega⟩
  rw [Nat.add_sub_of_le hlo.le] at hpd
  have hpos := (Nat.zero_le m).trans_lt hlo
  have huv := Nat.pos_of_mul_pos_left hpos
  rcases hp.dvd_mul.mp hpd with hpc|hpuv
  · exact (not_le.mpr hpr) ((Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos) hpc).trans hc)
  rcases hp.dvd_mul.mp hpuv with hpu|hpv
  · exact (not_le.mpr hpr) ((Nat.le_of_dvd (Nat.pos_of_mul_pos_right huv) hpu).trans hu)
  · exact (not_le.mpr hpr) ((Nat.le_of_dvd (Nat.pos_of_mul_pos_left huv) hpv).trans hv)

private theorem scaled_square (m c : ℕ) (hc : 0 < c) :
    ∃ q : ℕ, c*q^2 ≤ m ∧ m < c*(q+1)^2 := by
  refine ⟨Nat.sqrt (m/c), ?_, ?_⟩
  · rw [mul_comm, ← Nat.le_div_iff_mul_le hc, sq]
    exact Nat.sqrt_le _
  · rw [mul_comm, ← Nat.div_lt_iff_lt_mul hc, sq]
    exact Nat.lt_succ_sqrt _

private theorem adjust_square {m c q : ℕ} (hc : 0 < c) (hq : m < c*q^2) :
    ∃ t : ℕ, t < q ∧ c*t^2 + m < c*q^2 ∧
      m < c*((q-t)*(q+t)) ∧ c*((q-t)*(q+t)) ≤ m + c*(2*t+1) := by
  obtain ⟨t, ht, ht'⟩ := scaled_square (c*q^2-m-1) c hc
  have hlt : c*t^2 + m < c*q^2 := by omega
  have htq : t < q := by
    by_contra! hn
    have : c*q^2 ≤ c*t^2 := by gcongr
    omega
  have he : c*((q-t)*(q+t)) + c*t^2 = c*q^2 := by
    have hu : q-t+t=q := Nat.sub_add_cancel htq.le
    calc
      _ = c*((q-t)+t)^2 := by
        have hv : q+t = q-t+t+t := by omega
        rw [hv]
        ring
      _ = _ := by rw [hu]
  have hm : c*q^2 ≤ m + c*(t+1)^2 := by omega
  exact ⟨t, htq, hlt, by omega, by nlinarith only [hm, he]⟩

private theorem choose_scale {s m : ℕ} (hs : 0 < s) (hm : m < 64*s^5) :
    ∃ c q : ℕ, 0 < c ∧ c ≤ s ∧ q < 8*s^2 ∧ c*q^2 ≤ m ∧ m < c*(q+1)^2 := by
  let M := (8*s^2)^2
  have hM : 0 < M := by unfold M; positivity
  have hmul : s*M = 64*s^5 := by unfold M; ring
  let c := m/M+1
  have hc : 0 < c := Nat.succ_pos _
  have hcs : c ≤ s := (Nat.div_lt_iff_lt_mul hM).mpr (by rwa [hmul])
  have hcm : m < c*M := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hM
  obtain ⟨q, hq, hq'⟩ := scaled_square m c hc
  refine ⟨c, q, hc, hcs, ?_, hq, hq'⟩
  by_contra! hge
  have : c*M ≤ c*q^2 := by unfold M; gcongr
  omega

private theorem offset_limit {c m q t s : ℕ}
    (hq : q < 8*s^2) (hm : c*q^2 ≤ m) (ht : c*t^2 + m < c*(q+1)^2) :
    t < 4*s := by
  by_contra! hge
  have hl : (4*s)^2 ≤ t^2 := by gcongr
  have hq' : (q+1)^2 ≤ t^2 + q^2 := by nlinarith
  have h := Nat.mul_le_mul_left c hq'
  rw [mul_add] at h
  omega

/-- An explicit instance of the near-square construction of Erdős and Sárközy.
A run of length at least 8s²+4s starts no earlier than 64s⁵. -/
theorem fifth_power_barrier {m r s : ℕ}
    (h : ∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ m+i)
    (hsize : 8*s^2 + 4*s ≤ r) : 64*s^5 ≤ m := by
  by_contra! hm
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  obtain ⟨c,q,hc,hcs,hq,hlo,hhi⟩ := choose_scale hs hm
  obtain ⟨t,htq,ht,hl,hu⟩ := adjust_square hc hhi
  have ht' := offset_limit hq hlo ht
  have hd : c*(2*t+1) ≤ r := by
    calc
      _ ≤ s*(8*s) := Nat.mul_le_mul hcs (by omega)
      _ = 8*s^2 := by ring
      _ ≤ _ := by omega
  exact no_triple h hl (hu.trans (Nat.add_le_add_left hd m))
    (by omega) (by omega) (by omega)

private theorem rounded_radius {r : ℕ} (hr : 2^20 ≤ r) :
    ∃ s : ℕ, 8*s^2+4*s ≤ r ∧ 10*r ≤ 81*s^2 := by
  let z := Nat.sqrt (r/8)
  have hlo : z*z ≤ r/8 := Nat.sqrt_le _
  have hhi : r/8 < (z+1)*(z+1) := Nat.lt_succ_sqrt _
  have hz : 322 ≤ z := by
    by_contra! h
    have hle := Nat.mul_le_mul (show z+1 ≤ 322 by omega) (show z+1 ≤ 322 by omega)
    omega
  let s := z-1
  have hs : 321 ≤ s := by unfold s; omega
  rw [show z = s+1 by unfold s; omega] at hlo hhi
  have hl : 8*((s+1)*(s+1)) ≤ r := by omega
  have hu : r < 8*((s+1+1)*(s+1+1)) := by omega
  exact ⟨s, by nlinarith only [hl,Nat.zero_le s],
    by nlinarith only [hu,hs,Nat.mul_le_mul_right s hs]⟩

/-- A uniform bound for the original run length, independent of any
distribution estimate. -/
theorem polynomial_bound {m r : ℕ}
    (h : ∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ m+i)
    (hr : 2^20 ≤ r) : r^5 ≤ 9*m^2 := by
  obtain ⟨s,hs,hs'⟩ := rounded_radius hr
  have h1 := Nat.pow_le_pow_left hs' 5
  have h2 := Nat.pow_le_pow_left (fifth_power_barrier h hs) 2
  nlinarith only [h1,h2,Nat.zero_le (s^10)]

/- Put x at the next multiple of t⁸ after m. For each 1 ≤ q ≤ t²,
a smooth number in (⌊x/q⌋, ⌊x/q⌋ + t⁶] would give a smooth member
of the original interval on multiplication by q. -/

private theorem next_multiple {m t : ℕ} (ht : 0 < t) (hm : t^20 ≤ m) :
    ∃ a : ℕ, t^12 ≤ a ∧ a*t^8 ≤ m ∧ m < (a+1)*t^8 ∧ (a+1)*t^8 ≤ m+t^8 := by
  refine ⟨m/t^8, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_,
    Nat.div_mul_le_self _ _, ?_, ?_⟩
  · rwa [← pow_add]
  · rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by positivity)
  · rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

private theorem next_band {a b : ℕ} (ha : (2^b)^12 ≤ a) :
    let t := (2 : ℕ)^b
    let D := Nat.log 2 (a*t^8)
    20*b ≤ D ∧ 2^D ≤ a*t^8 ∧ (a+1)*t^8 ≤ 2^(D+1) := by
  intro t D
  have hl : 2^(20*b) ≤ a*t^8 := by
    rw [mul_comm 20, pow_mul]
    exact (show t^20 = t^12*t^8 by ring).le.trans (Nat.mul_le_mul_right _ ha)
  have hd : 20*b ≤ D := Nat.le_log_of_pow_le (by decide) hl
  refine ⟨hd, Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) hl).ne', ?_⟩
  have h2 : 2^(D+1) = 2^(D+1-b*8)*t^8 := by
    unfold t
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hu : a*t^8 < 2^(D+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  rw [h2] at hu ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right hu)

private theorem empty_quotient {m r t x q : ℕ}
    (h : ∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ m+i)
    (hr : 2*t^8 ≤ r) (hm : m < x) (hx : x ≤ m+t^8)
    (hq : 1 ≤ q) (hqt : q ≤ t^2) :
    #{z ∈ Icc (x/q+1) (x/q+t^6) | ∀ p ∈ z.primeFactors, p ≤ 2*t^8} = 0 := by
  by_contra hn
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
  obtain ⟨hzl,hzu⟩ := mem_Icc.mp hz1
  have hl : m < q*z := (hm.trans (Nat.lt_mul_div_succ x hq)).trans_le
    (Nat.mul_le_mul_left q hzl)
  have hu : q*z ≤ m+r := by
    calc
      _ ≤ q*(x/q+t^6) := Nat.mul_le_mul_left _ hzu
      _ = q*(x/q)+q*t^6 := by rw [mul_add]
      _ ≤ x + t^2*t^6 := Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_right _ hqt)
      _ ≤ _ := by rw [← pow_add]; norm_num; omega
  obtain ⟨p,hp,hpr,hpd⟩ := h (q*z-m) ⟨by omega,by omega⟩
  rw [Nat.add_sub_of_le hl.le] at hpd
  rcases hp.dvd_mul.mp hpd with hd | hd
  · have hqt' : t^2 ≤ t^8 := Nat.pow_le_pow_right (by nlinarith) (by decide)
    have hle := Nat.le_of_dvd hq hd
    omega
  · exact (not_le_of_gt hpr) ((hz2 p (hp.mem_primeFactors hd ((Nat.succ_pos _).trans_le hzl).ne')).trans hr)

private theorem empty_sum {m r b x : ℕ}
    (h : ∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ m+i)
    (hr : 2*(2^b)^8 ≤ r) (hm : m < x) (hx : x ≤ m+(2^b)^8) :
    (∑ q ∈ Icc 1 ((2^b)^2),
      #{z ∈ Icc (x/q+1) (x/q+2^(6*b)) | ∀ p ∈ z.primeFactors, p ≤ 2*(2^b)^8}) = 0 := by
  rw [mul_comm 6, pow_mul]
  apply sum_eq_zero
  intro q hq
  exact empty_quotient h hr hm hx (mem_Icc.mp hq).1 (mem_Icc.mp hq).2

/- Global supply. Primes dividing a central binomial coefficient give
a set of size at least 2^s/(2s) below or at 2^s. Distinct k-element
subsets give distinct smooth products. -/

private theorem central_lower {m : ℕ} (hm : 0 < m) :
    2^m ≤ Nat.centralBinom m := by
  have h : 2*m ≤ 2^m := by
    obtain _ | n := m
    · omega
    · rw [pow_succ]
      have h2 := Nat.lt_two_pow_self (n := n)
      omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  calc
    _ = 4^m := by rw [← mul_pow]; rfl
    _ ≤ _ := (Nat.four_pow_le_two_mul_self_mul_centralBinom m hm).trans
      (Nat.mul_le_mul_right _ h)

private theorem central_prime_bound {p m : ℕ} (hm : 0 < m)
    (hp : p ∈ (Nat.centralBinom m).primeFactors) :
    p ≤ p^((Nat.centralBinom m).factorization p) ∧
      p^((Nat.centralBinom m).factorization p) ≤ 2*m := by
  obtain ⟨hpp,hd,hne⟩ := Nat.mem_primeFactors.mp hp
  constructor
  · simpa only [pow_one] using
      (Nat.pow_le_pow_right hpp.pos (show 1 ≤ (Nat.centralBinom m).factorization p from
        hpp.factorization_pos_of_dvd hne hd))
  · exact (Nat.pow_le_pow_right hpp.pos
      (Nat.factorization_choose_le_log (n := 2*m) (k := m))).trans
        (Nat.pow_log_le_self p (by positivity))

private theorem many_primes {s : ℕ} (hs : 1 ≤ s) :
    ∃ A : Finset ℕ, (∀ p ∈ A, Nat.Prime p ∧ p ≤ 2^s) ∧
      2^s ≤ 2*s*A.card := by
  let m := 2^(s-1)
  have hm : 0 < m := by unfold m; positivity
  have he : 2*m = 2^s := by
    unfold m
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hs]
  let N := Nat.centralBinom m
  let A := N.primeFactors
  refine ⟨A, fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩, ?_⟩
  · obtain ⟨h1,h2⟩ := central_prime_bound hm hp
    exact (h1.trans h2).trans_eq he
  · have h : 2^m ≤ 2^(s*A.card) := by
      calc
        _ ≤ N := central_lower hm
        _ = ∏ p ∈ A, p^(N.factorization p) :=
          (Nat.prod_factorization_pow_eq_self (Nat.centralBinom_pos m).ne').symm
        _ ≤ ∏ _p ∈ A, 2^s := prod_le_prod (fun _ _ => Nat.zero_le _)
          fun _ hp => (central_prime_bound hm hp).2.trans_eq he
        _ = _ := by rw [prod_const, pow_mul]
    have hms := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
    rw [← he, mul_assoc]
    exact Nat.mul_le_mul_left _ hms

private theorem count_products {k x y z : ℕ} {A : Finset ℕ}
    (ha : ∀ p ∈ A, Nat.Prime p ∧ p ≤ z) (hzy : z ≤ y) (hx : z^k ≤ x) :
    A.card.choose k ≤ #{n ∈ Icc 1 x | ∀ p ∈ n.primeFactors, p ≤ y} := by
  have hprime : ∀ S ∈ A.powersetCard k, ∀ p ∈ S, Nat.Prime p :=
    fun _ hs p hp => (ha p ((mem_powersetCard.mp hs).1 hp)).1
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun S => ∏ p ∈ S, p)
  · intro S hS
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨prod_pos (fun p hp => (hprime S hS p hp).pos), ?_⟩, ?_⟩
    · calc
        _ ≤ ∏ _p ∈ S, z := prod_le_prod (fun _ _ => Nat.zero_le _)
              fun p hp => (ha p (hsub hp)).2
        _ ≤ x := by rw [prod_const, hcard]; exact hx
    · rw [Nat.primeFactors_prod (hprime S hS)]
      exact fun p hp => (ha p (hsub hp)).2.trans hzy
  · intro S hS T hT h
    have he := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_prod (hprime S hS), Nat.primeFactors_prod (hprime T hT)] at he

private theorem lower_choose {n k : ℕ} (hkn : 2*k ≤ n) :
    n^k ≤ (2*k)^k * n.choose k := by
  calc
    _ ≤ (2*(n+1-k))^k := Nat.pow_le_pow_left (by omega) k
    _ = 2^k*(n+1-k)^k := mul_pow _ _ _
    _ ≤ 2^k * n.descFactorial k := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = 2^k * (k.factorial * n.choose k) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^k * (k^k * n.choose k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow k))
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem product_bound {s k D x y t : ℕ}
    (hk : 0 < k) (hks : k ≤ s) (hbudget : 16*s*k ≤ 2^(k-1))
    (ht : 2^((k-1)*k) ≤ t) (hy : 2^s ≤ y) (hlo : s*k ≤ D) (hhi : D < (s+1)*k)
    (hx : 2^D ≤ x) (hx' : x ≤ 2^(D+2)) :
    x ≤ t * #{n ∈ Icc 1 x | ∀ p ∈ n.primeFactors, p ≤ y} := by
  obtain ⟨A,ha,hn⟩ := many_primes (s := s) (hk.trans_le hks)
  have hxk : (2^s)^k ≤ x := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hlo).trans hx
  have hsub := count_products ha hy hxk
  have hs := hk.trans_le hks
  have hkn : 2*k ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
    have hbig := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ((Nat.sub_le k 1).trans hks)).trans hn
    exact (show 2*s*(2*k) ≤ 16*s*k by nlinarith).trans (hbudget.trans hbig)
  calc
    _ ≤ 2^(D+2) := hx'
    _ ≤ 2^((2+s)*k) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ = (4 * 2^s)^k := by rw [pow_mul, pow_add]; rfl
    _ ≤ (8*s*A.card)^k := Nat.pow_le_pow_left (by linarith) _
    _ = (8*s)^k * A.card^k := mul_pow _ _ _
    _ ≤ (8*s)^k * ((2*k)^k * A.card.choose k) :=
      Nat.mul_le_mul_left _ (lower_choose hkn)
    _ = (16*s*k)^k * A.card.choose k := by
      rw [← mul_assoc, ← mul_pow, show 8*s*(2*k) = 16*s*k by ring]
    _ ≤ (2^(k-1))^k * A.card.choose k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbudget k)
    _ ≤ _ := Nat.mul_le_mul (by rwa [← pow_mul]) hsub

/- Choose k = ⌊√b⌋ and s = ⌊D/k⌋. Each of the k prime factors
costs at most k−1 bits in the counting bound. This leaves at least k
bits for the factor 4D+1 needed when summing the errors. -/

private theorem cube_budget (k : ℕ) (hk : 64 ≤ k) : 1024*k^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h : (k+1)^3 ≤ 2*k^3 := by
      nlinarith [Nat.mul_le_mul_right (k^2) hk, Nat.mul_le_mul_right k hk]
    rw [pow_succ 2]
    linarith

private theorem exponent_budget {b k D : ℕ} (hb : 9 ≤ b) (hk : 64 ≤ k)
    (hb' : b ≤ 4*k^2) (hd : D^5 < (8*b+9)^6) : D ≤ 8*b*k := by
  have h0 : 9^6*b ≤ 8^5*k^5 := by
    have h3 : 64^3 ≤ k^3 := Nat.pow_le_pow_left hk _
    nlinarith only [Nat.mul_le_mul_right (k^2) h3, hb', Nat.zero_le (k^2)]
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    _ ≤ (8*b+9)^6 := hd.le
    _ ≤ (9*b)^6 := Nat.pow_le_pow_left (by omega) _
    _ = 9^6*b*b^5 := by ring
    _ ≤ 8^5*k^5*b^5 := Nat.mul_le_mul_right _ h0
    _ = _ := by ring

private theorem fit_parameters {b D : ℕ} (hb : 4096 ≤ b)
    (hlo : 18*b ≤ D) (hhi : D^5 < (8*b+9)^6) :
    ∃ k s : ℕ, 0 < k ∧ 4*D+1 ≤ 2^k ∧ k*k ≤ b ∧ k ≤ s ∧ s ≤ 8*b ∧
      16*s*k ≤ 2^(k-1) ∧ s*k ≤ D ∧ D < (s+1)*k := by
  let k := Nat.sqrt b
  have h1 : k*k ≤ b := Nat.sqrt_le _
  have h2 : b < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hk : 64 ≤ k := by
    by_contra! h
    have hz := Nat.mul_le_mul (show k+1 ≤ 64 by omega) (show k+1 ≤ 64 by omega)
    omega
  have hk' : 0 < k := by omega
  have hb' : b ≤ 4*k^2 := by nlinarith
  have hd := exponent_budget (by omega) hk hb' hhi
  have hc : 32*(8*b)*k ≤ 2^k := by
    apply le_trans _ (cube_budget k hk)
    nlinarith only [Nat.mul_le_mul_right k hb']
  have h4 : 4*D+1 ≤ 2^k := by nlinarith [Nat.mul_pos (show 0 < b by omega) hk']
  let s := D/k
  have hs : s ≤ 8*b := by
    have hdiv : D/k ≤ 8*b*k/k := Nat.div_le_div_right hd
    rwa [Nat.mul_div_cancel _ hk'] at hdiv
  refine ⟨k,s,hk',h4,h1,(Nat.le_div_iff_mul_le hk').mpr (by omega),hs,?_,?_,?_⟩
  · have h2 : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hk']
    rw [h2] at hc
    nlinarith only [hc, Nat.mul_le_mul_right k hs]
  · exact Nat.div_mul_le_self _ _
  · rw [mul_comm]; exact Nat.lt_mul_div_succ _ hk'

/-- A global density bound obtained by counting squarefree products, with the
    loss from the incomplete final block absorbed into the smoothness scale. -/
theorem prefix_density {b D x : ℕ} (hb : 4096 ≤ b)
    (hlo : 18*b ≤ D) (hhi : D^5 < (8*b+9)^6)
    (hx : 2^D ≤ x) (hx' : x ≤ 2^(D+2)) :
    (4*D+1)*x ≤ 2^b * #{n ∈ Icc 1 x | ∀ p ∈ n.primeFactors, p ≤ 2*(2^b)^8} := by
  obtain ⟨k,s,hk,h4,hkb,hks,hs,hcost,hsd,hds⟩ := fit_parameters hb hlo hhi
  have hy : 2^s ≤ 2*(2^b)^8 := by
    rw [← pow_mul, mul_comm b]
    exact (Nat.pow_le_pow_right (by decide) hs).trans (by omega)
  have hp := product_bound hk hks hcost le_rfl hy hsd hds hx hx'
  have he : (4*D+1) * 2^((k-1)*k) ≤ 2^b := by
    apply (Nat.mul_le_mul_right _ h4).trans
    rw [← pow_add, show k+(k-1)*k = k*k by
      rw [Nat.sub_mul, one_mul]; have := Nat.mul_le_mul_right k hk; omega]
    exact Nat.pow_le_pow_right (by decide) hkb
  exact (Nat.mul_le_mul_left _ hp).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he)

private theorem density_in_band {b D x : ℕ} (hb : 4096 ≤ b)
    (hlo : 20*b ≤ D) (hhi : D^5 < (8*b+9)^6)
    (hx : 2^(D-2*b) ≤ x) (hx' : x ≤ 2^(D+1)) :
    (2*D+1)*x ≤ 2^b * #{n ∈ Icc 1 x | ∀ p ∈ n.primeFactors, p ≤ 2*(2^b)^8} := by
  let e := min D (Nat.log 2 x)
  have he : D-2*b ≤ e := le_min (by omega) (Nat.le_log_of_pow_le (by decide) hx)
  have he' : e ≤ D := min_le_left _ _
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  apply le_trans (Nat.mul_le_mul_right x (show 2*D+1 ≤ 4*e+1 by omega))
  refine prefix_density (D := e) hb (by omega)
    ((Nat.pow_le_pow_left he' 5).trans_lt hhi) ?_ ?_
  · exact (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans
      (Nat.pow_log_le_self _ xp.ne')
  · by_cases h : D ≤ Nat.log 2 x
    · rw [show e = D from min_eq_left h]
      exact hx'.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show e = Nat.log 2 x from min_eq_right (by omega)]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))

/- Turn a comparison with prefix density into a lower bound for the
sum over q. Every quotient stays in the band covered above. -/

private theorem quotient_band {x q b D : ℕ} (hd : 20*b ≤ D)
    (hx : 2^D ≤ x) (hx' : x ≤ 2^(D+1)) (hq : q ∈ Icc 1 ((2^b)^2)) :
    2^(D-2*b) ≤ x/q ∧ x/q ≤ 2^(D+1) := by
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  refine ⟨(Nat.le_div_iff_mul_le hq1).mpr ?_, (Nat.div_le_self x q).trans hx'⟩
  calc
    _ ≤ 2^(D-2*b)*(2^b)^2 := Nat.mul_le_mul_left _ hq2
    _ = 2^D := by rw [← pow_mul, ← pow_add, mul_comm b, Nat.sub_add_cancel (by omega)]
    _ ≤ _ := hx

private theorem compare_density {x P C L t W : ℕ} (hx : 0 < x)
    (hp : W*x ≤ t*P) (hc : L*P ≤ 2*x*C) : W*L ≤ 2*t*C := by
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    _ = L*(W*x) := by ring
    _ ≤ L*(t*P) := Nat.mul_le_mul_left _ hp
    _ = t*(L*P) := by ring
    _ ≤ t*(2*x*C) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

private theorem sum_density {C : ℕ → ℕ} {t L : ℕ} (ht : 0 < t)
    (h : ∀ q ∈ Icc 1 (t^2), L ≤ 2*t*C q) :
    t*L ≤ 2*(∑ q ∈ Icc 1 (t^2), C q) := by
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = ∑ _q ∈ Icc 1 (t^2), L := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      ring
    _ ≤ ∑ q ∈ Icc 1 (t^2), 2*t*C q := sum_le_sum h
    _ = _ := by rw [← mul_sum]; ring

private theorem density_to_sum {x b D L : ℕ} (hb : 4096 ≤ b)
    (hlo : 20*b ≤ D) (hhi : D^5 < (8*b+9)^6)
    (hx : 2^D ≤ x) (hx' : x ≤ 2^(D+1))
    (hden : ∀ z ∈ Icc (2^(D-2*b)) (2^(D+1)),
      L * #{n ∈ Icc 1 z | ∀ p ∈ n.primeFactors, p ≤ 2*(2^b)^8} ≤
      2*z * #{n ∈ Icc (z+1) (z+L) | ∀ p ∈ n.primeFactors, p ≤ 2*(2^b)^8}) :
    2^b * ((2*D+1)*L) ≤ 2 * (∑ q ∈ Icc 1 ((2^b)^2),
      #{n ∈ Icc (x/q+1) (x/q+L) | ∀ p ∈ n.primeFactors, p ≤ 2*(2^b)^8}) := by
  apply sum_density (by positivity)
  intro q hq
  obtain ⟨hl,hu⟩ := quotient_band hlo hx hx' hq
  exact compare_density (lt_of_lt_of_le (by positivity) hl)
    (density_in_band hb hlo hhi hl hu) (hden _ (mem_Icc.mpr ⟨hl,hu⟩))

/- Starting with zero at scale 6b, an additive allowance of t·2^k
at each doubling gives a total at most d·t·2^d at scale d.
The lower bound from the long intervals exceeds this. -/

private theorem telescope {F : ℕ → ℕ} {j d t : ℕ} (hjd : j ≤ d) (hz : F j = 0)
    (h : ∀ k : ℕ, j ≤ k → k < d → F (k+1) ≤ 2*F k + t*2^k) :
    F d ≤ d*t*2^d := by
  have hu : ∀ k : ℕ, j ≤ k → k ≤ d → F k ≤ k*t*2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [hz]; exact Nat.zero_le _
    | succ k hk ih =>
      intro hkd
      apply (h k hk hkd).trans
      rw [pow_succ]
      nlinarith only [ih (by omega), Nat.zero_le (t*2^k)]
  exact hu d hjd le_rfl

private theorem doubling_conflict {F : ℕ → ℕ} {b D : ℕ} (hd : 20*b ≤ D)
    (hl : 2^b * ((2*D+1)*2^((3*D+4)/5)) ≤ 2*F ((3*D+4)/5)) (hz : F (6*b) = 0)
    (hdbl : ∀ k : ℕ, 6*b ≤ k → k < (3*D+4)/5 → F (k+1) ≤ 2*F k + 2^b*2^k) : False := by
  let d := (3*D+4)/5
  have hu := telescope (by unfold d; omega : 6*b ≤ d) hz hdbl
  have hlt : 2*d < 2*D+1 := by unfold d; omega
  have hlt' := Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2^b * 2^d)
  change 2^b*((2*D+1)*2^d) ≤ 2*F d at hl
  nlinarith only [hl,hu,hlt']

/- Integer parameters for the real logarithmic inequality. -/

private theorem select_level {r : ℕ} (hr : 2 ≤ r) :
    ∃ b : ℕ, 2*(2^b)^8 ≤ r ∧ r < 2^(8*b+9) := by
  let b := (Nat.log 2 r - 1)/8
  have hlog : 1 ≤ Nat.log 2 r :=
    Nat.le_log_of_pow_le (by decide) (by simpa using hr)
  refine ⟨b, ?_, ?_⟩
  · calc
      _ = 2^(1+b*8) := by rw [pow_add, pow_mul, pow_one]
      _ ≤ 2^(Nat.log 2 r) := Nat.pow_le_pow_right (by decide) (by unfold b; omega)
      _ ≤ r := Nat.pow_log_le_self _ (by omega)
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold b; omega))

private theorem log_compare (n r K L : ℕ) (hr : r < 2^K) (hn : 2^L ≤ n) (hkl : K^6 ≤ L^5) :
    Real.log (r:ℝ) ≤ Real.rpow (Real.log (n:ℝ)) ((1:ℝ)/2 + (1:ℝ)/(3:ℕ)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpow : Real.log ((2:ℝ)^L) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  rw [Real.log_pow] at hpow
  have hlo : 0 ≤ Real.log (n:ℝ) := (by positivity : (0:ℝ) ≤ (L:ℝ) * Real.log 2).trans hpow
  have hlt : Real.log (r:ℝ) ≤ (K:ℝ) * Real.log 2 := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.cast_zero, Real.log_zero]; positivity
    have h := Real.log_le_log (by positivity : 0 < (r:ℝ))
      (by exact_mod_cast hr.le : (r:ℝ) ≤ (2:ℝ)^K)
    rw [Real.log_pow] at h
    exact h
  apply hlt.trans
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (Real.rpow_nonneg hlo _)
  rw [← Real.rpow_mul_natCast hlo]
  norm_num
  have hkl' : (K:ℝ)^6 ≤ (L:ℝ)^5 := by exact_mod_cast hkl
  calc
    _ = (K:ℝ)^6 * (Real.log 2)^6 := by ring
    _ ≤ (L:ℝ)^5 * (Real.log 2)^6 := mul_le_mul_of_nonneg_right hkl' (by positivity)
    _ = ((L:ℝ) * Real.log 2)^5 * Real.log 2 := by ring
    _ ≤ ((L:ℝ) * Real.log 2)^5 := mul_le_of_le_one_right (by positivity) h₂
    _ ≤ _ := by gcongr

private theorem fixed_cap (N n r : ℕ)
    (hr : r < 2^(8*N+9)) (hn : 2^((8*N+9)^2) ≤ n) :
    Real.log (r:ℝ) ≤ Real.rpow (Real.log (n:ℝ)) ((1:ℝ)/2 + (1:ℝ)/(3:ℕ)) := by
  apply log_compare _ _ _ _ hr hn
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

/- At every quotient start z the long interval has length L between
z^(4/7) and z, and log₂ y is at least the three-quarter power of
the integer log₂ z. -/

private theorem smoothness_exponents {b D : ℕ} (hb : 4096 ≤ b)
    (hlo : 20*b ≤ D) (hhi : D^5 < (8*b+9)^6) : (D+1)^3 ≤ (8*b)^4 := by
  have hc : 2^15*9^18 ≤ 8^20*b^2 := by
    apply le_trans (b := 8^20*4096^2) (by decide)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    _ = (D+1)^15 := by rw [← pow_mul]
    _ ≤ (2*D)^15 := Nat.pow_le_pow_left (by omega) _
    _ = 2^15*(D^5)^3 := by rw [mul_pow, ← pow_mul]
    _ ≤ 2^15*((9*b)^6)^3 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (hhi.le.trans (Nat.pow_le_pow_left (by omega) _)) _)
    _ = 2^15*9^18*b^18 := by ring
    _ ≤ 8^20*b^2*b^18 := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

private theorem standard_range {b D z : ℕ} (hb : 4096 ≤ b)
    (hlo : 20*b ≤ D) (hhi : D^5 < (8*b+9)^6)
    (hz : z ∈ Icc (2^(D-2*b)) (2^(D+1))) :
    let y := 2*(2^b)^8
    let L := 2^((3*D+4)/5)
    b ≤ z ∧ y ≤ z ∧ (Nat.log 2 z)^3 ≤ (Nat.log 2 y)^4 ∧ z^4 ≤ L^7 ∧ L ≤ z := by
  intro y L
  obtain ⟨hz₀,hz₁⟩ := mem_Icc.mp hz
  have hzpos : 0 < z := lt_of_lt_of_le (by positivity) hz₀
  have hy : y = 2^(8*b+1) := by
    unfold y
    rw [pow_succ 2 (8*b), mul_comm 8, pow_mul, mul_comm]
  have hzlog : Nat.log 2 z ≤ D+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self _ hzpos.ne').trans hz₁)
  have hylog : 8*b ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by decide)
    (by rw [hy]; exact Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hz₀),
    ?_, ?_, ?_, (Nat.pow_le_pow_right (by decide) (by omega)).trans hz₀⟩
  · rw [hy]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hz₀
  · exact (Nat.pow_le_pow_left hzlog _).trans
      ((smoothness_exponents hb hlo hhi).trans (Nat.pow_le_pow_left hylog _))
  · apply (Nat.pow_le_pow_left hz₁ 4).trans
    unfold L
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/- Progress on the short-interval estimate independent of the reduction.
Summing over translations cancels the interiors of the two halves.
The required estimate at a prescribed start is still open. -/

private theorem shifted_bound (f : ℕ → ℕ) (M u h : ℕ) (hf : ∀ n, f n ≤ h) :
    (∑ s ∈ range M, f (s+u)) ≤ (∑ s ∈ range M, f s) + u*h := by
  have he : (∑ s ∈ range (u+M), f s) = (∑ s ∈ range (M+u), f s) := by rw [add_comm]
  rw [sum_range_add, sum_range_add (n := M)] at he
  have hb : (∑ s ∈ range u, f (M+s)) ≤ u*h := by
    apply le_trans (sum_le_sum (s := range u) (g := fun _ => h) (fun _ _ => hf _))
    rw [sum_const, card_range, smul_eq_mul]
  simp_rw [add_comm (b := u)]
  omega

private theorem split_window (P : ℕ → Prop) [DecidablePred P] (x h q : ℕ) (hq : 0 < q) :
    #{n ∈ Icc (x/q+1) (x/q+2*h) | P n} =
    #{n ∈ Icc (x/q+1) (x/q+h) | P n} +
    #{n ∈ Icc ((x+q*h)/q+1) ((x+q*h)/q+h) | P n} := by
  rw [Nat.add_mul_div_left _ _ hq]
  let A := (Icc (x/q+1) (x/q+h)).filter P
  let B := (Icc (x/q+h+1) (x/q+h+h)).filter P
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro n hn hn'
    have hl := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hu := (mem_Icc.mp (mem_filter.mp hn').1).1
    omega
  have hu : (Icc (x/q+1) (x/q+2*h)).filter P = A ∪ B := by
    ext n
    simp only [A,B,mem_filter,mem_Icc,mem_union]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      by_cases he : n ≤ x/q+h
      · exact Or.inl ⟨⟨hl,he⟩,hp⟩
      · exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
    · rintro (⟨⟨hl,hu⟩,hp⟩|⟨⟨hl,hu⟩,hp⟩) <;> exact ⟨⟨by omega,by omega⟩,hp⟩
  rw [hu, card_union_of_disjoint hdis]

private theorem one_average (P : ℕ → Prop) [DecidablePred P] (x h M q : ℕ) (hq : 0 < q) :
    let C := fun s j => #{n ∈ Icc ((x+s)/q+1) ((x+s)/q+j) | P n}
    (∑ s ∈ range M, C s (2*h)) ≤ 2*(∑ s ∈ range M, C s h)+q*h*h := by
  intro C
  have hmax (s : ℕ) : C s h ≤ h := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  have hsplit (s : ℕ) : C s (2*h) = C s h + C (s+q*h) h := by
    unfold C
    rw [split_window P (x+s) h q hq, add_assoc x s (q*h)]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  have hb : (∑ s ∈ range M, C (s+q*h) h) ≤ (∑ s ∈ range M, C s h)+q*h*h :=
    shifted_bound (fun s => C s h) M (q*h) h hmax
  omega

/-- The one-sided doubling estimate holds when averaged over t³h
consecutive starts, even for an arbitrary predicate. -/
theorem mean_doubling (P : ℕ → Prop) [DecidablePred P] (t x h : ℕ) :
    let F := fun s j => ∑ q ∈ Icc 1 (t^2),
      #{n ∈ Icc ((x+s)/q+1) ((x+s)/q+j) | P n}
    let M := t^3*h
    (∑ s ∈ range M, F s (2*h)) ≤ 2*(∑ s ∈ range M, F s h)+M*(t*h) := by
  intro F M
  let C := fun q s j : ℕ => #{n ∈ Icc ((x+s)/q+1) ((x+s)/q+j) | P n}
  have hb (q : ℕ) (hq : q ∈ Icc 1 (t^2)) :
      (∑ s ∈ range M, C q s (2*h)) ≤ 2*(∑ s ∈ range M, C q s h)+t^2*h*h := by
    obtain ⟨hq₀,hq₁⟩ := mem_Icc.mp hq
    exact (one_average P x h M q hq₀).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right h (Nat.mul_le_mul_right h hq₁)) _)
  have hc := sum_le_sum hb
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      smul_eq_mul, sum_comm, sum_comm (s := Icc 1 (t^2))] at hc
  rw [show M*(t*h) = t^2*(t^2*h*h) by unfold M; ring]
  exact hc

/-- A one-sided integer consequence of the short-interval asymptotic in
K. Younis, arXiv:2409.05761, Theorem 1.1. The length exponent 4/7 is
above 17/30, and the log exponent 3/4 is above 2/3. This remains an input. -/
def H1 : Prop :=
  ∀ᶠ z : ℕ in atTop, ∀ y L : ℕ, y ≤ z → (Nat.log 2 z)^3 ≤ (Nat.log 2 y)^4 →
    z^4 ≤ L^7 → L ≤ z →
    L * #{n ∈ Icc 1 z | ∀ p ∈ n.primeFactors, p ≤ y} ≤
    2*z * #{n ∈ Icc (z+1) (z+L) | ∀ p ∈ n.primeFactors, p ≤ y}

/-- Bound the excess of the second half over the first, summed over multipliers.
There are t² terms, and the allowed excess is t times the length of a half.
No separate bound on any one term is assumed. -/
def H2 : Prop :=
  ∀ᶠ b : ℕ in atTop,
    let t := (2 : ℕ)^b
    ∀ a : ℕ, t^12 ≤ a →
      let D := Nat.log 2 (a*t^8)
      D^5 < (8*b+9)^6 →
      let x := (a+1)*t^8
      let F := fun k : ℕ => ∑ q ∈ Icc 1 (t^2),
        #{n ∈ Icc (x/q+1) (x/q+2^k) | ∀ p ∈ n.primeFactors, p ≤ 2*t^8}
      ∀ k : ℕ, 6*b ≤ k → k < (3*D+4)/5 → F (k+1) ≤ 2*F k + t*2^k

theorem main : H1 → H2 → OMA.R_Erdos962_erdos_962_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h1.and h2)
  let N := B+4096
  filter_upwards [eventually_ge_atTop (2^((8*N+9)^2) : ℕ)] with n hn
  intro r hr
  obtain ⟨m, hmn, h⟩ := hr
  by_cases hsmall : r < 2^(8*N+9)
  · exact fixed_cap N n r hsmall hn
  have hr20 : 2^20 ≤ r :=
    (Nat.pow_le_pow_right (by decide) (by unfold N; omega)).trans (not_lt.mp hsmall)
  obtain ⟨b,hlo,hhi⟩ := select_level (show 2 ≤ r by omega)
  have hb : N ≤ b := by
    by_contra! ht
    exact hsmall (hhi.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  let t := (2:ℕ)^b
  have ht : 0 < t := by unfold t; positivity
  have hm : t^20 ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    change 2*t^8 ≤ r at hlo
    nlinarith only [polynomial_bound h hr20, Nat.pow_le_pow_left hlo 5, Nat.zero_le (t^40)]
  obtain ⟨a,ha,ha₀,ha₁,ha₂⟩ := next_multiple ht hm
  let D := Nat.log 2 (a*t^8)
  obtain ⟨hd,hd₀,hd₁⟩ := next_band (b := b) ha
  by_cases hbig : (8*b+9)^6 ≤ D^5
  · exact log_compare n r _ _ hhi (hd₀.trans (ha₀.trans hmn)) hbig
  have hb' : 4096 ≤ b := by unfold N at hb; omega
  have hsmallD : D^5 < (8*b+9)^6 := not_le.mp hbig
  have hbb : B ≤ b := by unfold N at hb; omega
  have hv := (hB b hbb).2
  have hx : 2^D ≤ (a+1)*t^8 := hd₀.trans (ha₀.trans ha₁.le)
  have hsum := density_to_sum (L := 2^((3*D+4)/5)) hb' hd hsmallD hx hd₁
    (fun z hz => by
      obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := standard_range hb' hd hsmallD hz
      exact (hB z (hbb.trans h₀)).1 _ _ h₁ h₂ h₃ h₄)
  have hzero := empty_sum h hlo ha₁ ha₂
  let x := (a+1)*t^8
  let F := fun k : ℕ => ∑ q ∈ Icc 1 (t^2),
    #{n ∈ Icc (x/q+1) (x/q+2^k) | ∀ p ∈ n.primeFactors, p ≤ 2*t^8}
  exact (doubling_conflict (F := F) hd hsum hzero (hv a ha hsmallD)).elim

end OMA.R_Erdos962_erdos_962_R1_H2_R1_H1_R1
