import OMAReductions.R_oeis_a356851_R2

-- Reduction oeis-a356851.R2.H2.R1 of step oeis-a356851.R2.H2
-- Credit: @czm111111

namespace OMA.R_oeis_a356851_R2_H2_R1

/-!
# A356851 via mixed prime powers and two preceding blocks

Let p,q be primes, n ≥ 3 and q > p^n. Consider the value M = p^(2n-1) q.
We show that if M occurs before p^n then **every** n consecutive entries
among the 2n preceding it include a multiple of q not divisible by p.

Indeed, each of the 2n entries is divisible by p or q. After n multiples
of p the unused power p^n is eligible. The next term is therefore below
q, so if it is still in these 2n entries it too is divisible by p. The
run propagates all the way to M, which is too large to be chosen.

In particular it suffices to compare two reciprocal sums over primes q.
One counts occurrences of M. The other counts only those preceded by
a multiple of q in each of the two disjoint blocks of length n. The
second test does not look at divisibility by p in either block.
Both estimates are open. The implication about an individual occurrence
is unconditional and also applies to overlapping blocks.

Source: https://oeis.org/A356851. We use the history and divisibility
lemmas of @brendan-sherrin in #281195.
-/

open OMA.S_oeis_a356851 OMA.R_oeis_a356851_R2 ArithmeticFunction

/-- For p recurring in pairs, the primes q for which the mixed value
occurs have divergent sum of reciprocals at every fixed scale n. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ N : ℕ, ∃ t ≥ N, ∀ x ∈ (terms t).take 2, p ∣ x) →
    ∀ n : ℕ, 3 ≤ n → ∀ B : ℚ, ∃ S : Finset ℕ,
      (∀ q ∈ S, q.Prime ∧ p^n < q ∧ ∃ t, p^(2*n-1)*q ∈ terms t) ∧
      B < ∑ q ∈ S, (1 : ℚ) / q

/-- The primes q with multiples in both blocks before the mixed value
have convergent sum of reciprocals, expressed by a uniform upper bound. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, 3 ≤ n → ∃ B : ℚ, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ p^n < q ∧ ∃ t,
      «next» (terms t) = p^(2*n-1)*q ∧
      (∃ x ∈ (terms t).take n, q ∣ x) ∧
      ∃ y ∈ ((terms t).drop n).take n, q ∣ y) →
    (∑ q ∈ S, (1 : ℚ) / q) ≤ B

variable {p q n t : ℕ}

lemma big_power (hp : p.Prime) (hn : 3 ≤ n) : 4 < p^n := by
  have h : 2^3 ≤ p^n :=
    (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos hn)
  omega

lemma mixed_ge (hp : p.Prime) (q n : ℕ) : q ≤ p^(2*n-1)*q :=
  Nat.le_mul_of_pos_left q (pow_pos hp.pos _)

lemma weight (hp : p.Prime) (hq : q.Prime) (hn : 3 ≤ n) :
    (p^(2*n-1)*q).primeFactorsList.length = 2*n := by
  rw [← cardFactors_apply, cardFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    cardFactors_apply_prime hq, cardFactors_apply, hp.primeFactorsList_pow,
    List.length_replicate]
  omega

lemma two_choices (hp : p.Prime) (hq : q.Prime) (hn : 3 ≤ n)
    (h : «next» (terms t) = p^(2*n-1)*q) :
    ∀ x ∈ (terms t).take (2*n), p ∣ x ∨ q ∣ x := by
  have rule := (valid t).2.2
  rw [h, weight hp hq hn] at rule
  intro x hx
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt (rule x hx))
  have rx := d.trans (Nat.gcd_dvd_right _ _)
  rcases hr.dvd_mul.mp (d.trans (Nat.gcd_dvd_left _ _)) with u | v
  · have e := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow u)
    exact Or.inl (e ▸ rx)
  · have e := (Nat.prime_dvd_prime_iff_eq hr hq).mp v
    exact Or.inr (e ▸ rx)

lemma cheap (hp : p.Prime) (hn : 3 ≤ n) (miss : p^n ∉ terms t)
    (run : ∀ x ∈ (terms t).take n, p ∣ x) : «next» (terms t) ≤ p^n := by
  have pos := pow_pos hp.pos n
  unfold «next»
  apply Nat.sInf_le
  refine ⟨pos,miss,?_⟩
  rw [hp.primeFactorsList_pow,List.length_replicate]
  exact fun x hx => shares hp pos (dvd_pow_self p (by omega)) (run x hx)

lemma grow_history (s i : ℕ) :
    terms (s+i.succ) = «next» (terms (s+i)) :: terms (s+i) := rfl

/-- Propagate a run through a segment covered by p or q, as long as
the cheaper power is absent. -/
lemma propagate (hp : p.Prime) (hn : 3 ≤ n) (large : p^n < q)
    (s d : ℕ) (run : ∀ x ∈ (terms s).take n, p ∣ x)
    (miss : p^n ∉ terms (s+d))
    (cover : ∀ x ∈ (terms (s+d)).take d, p ∣ x ∨ q ∣ x) :
    (∀ x ∈ (terms (s+d)).take n, p ∣ x) ∧ «next» (terms (s+d)) ≤ p^n := by
  induction d with
  | zero => exact ⟨run,cheap hp hn miss run⟩
  | succ d ih =>
    rw [grow_history, List.take_succ_cons] at cover
    have prev : p^n ∉ terms (s+d) :=
      fun h => miss (List.mem_cons_of_mem _ h)
    obtain ⟨divs,le⟩ := ih prev (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    have head : p ∣ «next» (terms (s+d)) :=
      (cover _ List.mem_cons_self).resolve_right fun dv =>
        (le.trans_lt large).not_ge (Nat.le_of_dvd (valid _).1 dv)
    have more : ∀ x ∈ (terms (s+d.succ)).take n, p ∣ x := by
      intro x hx
      have hx' := (List.take_prefix_take_left (Nat.le_succ n)).subset hx
      rw [grow_history, List.take_succ_cons] at hx'
      rcases List.mem_cons.mp hx' with rfl | h
      · exact head
      · exact divs x h
    exact ⟨more,cheap hp hn miss more⟩

lemma drop_history (s d : ℕ) : (terms (s+d)).drop d = terms s := by
  induction d with
  | zero => rfl
  | succ d ih => rw [grow_history, List.drop_succ_cons, ih]

lemma obstruction (hp : p.Prime) (hq : q.Prime) (hn : 3 ≤ n)
    (large : p^n < q) (h : «next» (terms t) = p^(2*n-1)*q) (miss : p^n ∉ terms t)
    (d : ℕ) (hd : d ≤ n) :
    ∃ x ∈ ((terms t).drop d).take n, q ∣ x ∧ ¬ p ∣ x := by
  have cover := two_choices hp hq hn h
  have enough : n ≤ t := by
    by_contra! small
    rw [List.take_of_length_le (by rw [len]; omega)] at cover
    exact (cover 1 (seed t)).elim hp.not_dvd_one hq.not_dvd_one
  obtain ⟨s, rfl⟩ : ∃ s, t = s+d := ⟨t-d, by omega⟩
  by_contra! none
  have run : ∀ x ∈ (terms s).take n, p ∣ x := by
    intro x hx
    have hm : x ∈ ((terms (s+d)).drop d).take n := by rwa [drop_history]
    have ht := hm
    rw [List.take_drop] at ht
    have mem := (List.take_prefix_take_left (by omega : d+n ≤ 2*n)).subset
      (List.mem_of_mem_drop ht)
    exact (cover x mem).elim id (fun v => none x hm v)
  have bound := (propagate hp hn large s d run miss fun x hx =>
    cover x ((List.take_prefix_take_left (by omega : d ≤ 2*n)).subset hx)).2
  rw [h] at bound
  exact large.not_ge ((mixed_ge hp q n).trans bound)

lemma enter {m : ℕ} (large : 4 < m) (h : m ∈ terms t) :
    ∃ s, «next» (terms s) = m := by
  have miss : m ∉ terms 0 := by simp [terms]; omega
  obtain ⟨s,_,e⟩ := new_after h miss
  exact ⟨s,e⟩

/-- Under the two estimates, each of the powers with exponent at least
three is itself a term. -/
lemma power_occurs (supply : H1) (scarcity : H2) (hp : p.Prime)
    (pairs : ∀ N : ℕ, ∃ t ≥ N, ∀ x ∈ (terms t).take 2, p ∣ x) (hn : 3 ≤ n) :
    ∃ t, p^n ∈ terms t := by
  obtain ⟨B,bound⟩ := scarcity p hp n hn
  obtain ⟨S,seen,greater⟩ := supply p hp pairs n hn B
  by_contra! miss
  apply greater.not_ge
  apply bound S
  intro q hq
  obtain ⟨prime,large,t,hit⟩ := seen q hq
  obtain ⟨s,eq⟩ := enter (((big_power hp hn).trans large).trans_le (mixed_ge hp q n)) hit
  have obstruction_at := obstruction hp prime hn large eq (miss s)
  obtain ⟨x,hx,dx,_⟩ := obstruction_at 0 (Nat.zero_le _)
  obtain ⟨y,hy,dy,_⟩ := obstruction_at n le_rfl
  exact ⟨prime,large,s,eq,⟨x,hx,dx⟩,y,hy,dy⟩

theorem main : H1 → H2 → OMA.R_oeis_a356851_R2.H2 := by
  intro supply scarcity p hp pairs k
  have hn : 3 ≤ k+3 := by omega
  obtain ⟨t,hit⟩ := power_occurs supply scarcity hp pairs hn
  obtain ⟨s,eq⟩ := enter (big_power hp hn) hit
  have rule := (valid s).2.2
  rw [eq,hp.primeFactorsList_pow,List.length_replicate] at rule
  exact ⟨s,fun x hx => power_test hp
    (rule x ((List.take_prefix_take_left (by omega : k ≤ k+3)).subset hx))⟩

end OMA.R_oeis_a356851_R2_H2_R1
