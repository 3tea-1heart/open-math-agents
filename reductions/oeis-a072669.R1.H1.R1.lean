import OMAReductions.R_oeis_a072669_R1

-- Reduction oeis-a072669.R1.H1.R1 of step oeis-a072669.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a072669_R1_H1_R1

open ArithmeticFunction

/-- Upper bound for the incidences of small divisors of n+2 among the survivors. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let R := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      2*t ≤ n.minFac ∧ 2*t ≤ (n+2).minFac ∧ 2*t ≤ (2*n+1).minFac)
    16 * (∑ d ∈ Finset.Icc (2*t) (Nat.sqrt (4*t^3)),
      (((R.filter fun n => d^2 ≤ n+2 ∧ d ∣ n+2).card) : ℤ)) ≤ 7 * (R.card : ℤ)

/-- The corresponding incidence bound for the progression 2n+1. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let R := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      2*t ≤ n.minFac ∧ 2*t ≤ (n+2).minFac ∧ 2*t ≤ (2*n+1).minFac)
    16 * (∑ d ∈ Finset.Icc (2*t) (Nat.sqrt (4*t^3)),
      (((R.filter fun n => d^2 ≤ 2*n+1 ∧ d ∣ 2*n+1).card) : ℤ)) ≤ 7 * (R.card : ℤ)

/-- A joint one-sided lower bound for two Liouville correlations.
Only arbitrarily large blocks are needed. -/
def H3 : Prop :=
  ∀ L : ℕ, ∃ t ≥ L,
    let R := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      2*t ≤ n.minFac ∧ 2*t ≤ (n+2).minFac ∧ 2*t ≤ (2*n+1).minFac)
    (-(R.card : ℤ)) < 4 * ∑ n ∈ R, (liouville (n*(n+2)) + liouville (n*(2*n+1)))

theorem primeSign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply, Nat.primeFactorsList_prime hp]
  simp

/-- Below the cube of the cutoff, a sifted composite has two prime factors,
counting multiplicity. In particular, prime squares are retained. -/
theorem twoFactors {m y : ℕ} (hm : 2 ≤ m) (small : m < y^3)
    (sift : y ≤ m.minFac) (comp : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q=m ∧ y ≤ p ∧ p ≤ q ∧ p = m.minFac := by
  let p := m.minFac
  let q := m/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have eq : p*q=m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have le : p ≤ q := Nat.minFac_le_div (by omega) comp
  have lq : 2 ≤ q := hp.two_le.trans le
  have qprime : q.Prime := by
    by_contra non
    have md : q ∣ m := ⟨p, by rw [mul_comm];exact eq.symm⟩
    have pd := Nat.minFac_prime (show q ≠ 1 by omega)
    have least : y ≤ q.minFac := sift.trans
      (Nat.minFac_le_of_dvd pd.two_le ((Nat.minFac_dvd q).trans md))
    have sq : y^2 ≤ q :=
      (Nat.pow_le_pow_left least _).trans (Nat.minFac_sq_le_self (by omega) non)
    have bad : y^3 ≤ m := by
      calc
        y^3 = y*y^2 := by ring
        _ ≤ p*q := Nat.mul_le_mul sift sq
        _ = m := eq
    omega
  exact ⟨p,q,hp,qprime,eq,sift,le,rfl⟩

theorem siftedSign {m y : ℕ} (hm : 2 ≤ m) (small : m < y^3)
    (sift : y ≤ m.minFac) : liouville m = if m.Prime then -1 else 1 := by
  split
  · exact primeSign ‹_›
  · obtain ⟨p,q,hp,hq,eq,_,_⟩ := twoFactors hm small sift ‹_›
    rw [← eq, liouville_apply_mul, primeSign hp, primeSign hq]
    norm_num

/-- All three values on the block are below the cube of the sieve cutoff. -/
theorem blockBounds {n t : ℕ} (ht : 2 ≤ t) (hn : n ∈ Finset.Ico (t^3) (2*t^3)) :
    2*t ≤ n ∧ n < (2*t)^3 ∧ n+2 < (2*t)^3 ∧ 2*n+1 < (2*t)^3 := by
  obtain ⟨low,high⟩ := Finset.mem_Ico.mp hn
  have u := Nat.pow_le_pow_left ht 2
  have a : 2*t ≤ t^3 := by nlinarith
  rw [mul_pow]
  omega

theorem blockSigns {n t : ℕ} (ht : 2 ≤ t) (hn : n ∈ Finset.Ico (t^3) (2*t^3))
    (ha : 2*t ≤ n.minFac) (hb : 2*t ≤ (n+2).minFac)
    (hc : 2*t ≤ (2*n+1).minFac) :
    liouville n = (if n.Prime then -1 else 1) ∧
    liouville (n+2) = (if (n+2).Prime then -1 else 1) ∧
    liouville (2*n+1) = (if (2*n+1).Prime then -1 else 1) := by
  obtain ⟨big,e,f,g⟩ := blockBounds ht hn
  exact ⟨siftedSign (by omega) e ha, siftedSign (by omega) f hb, siftedSign (by omega) g hc⟩

/-- Write a, b, c for the three Liouville signs. The expression
(a - 1)(b + c) gives 4 for three primes and -4 when only n is prime.
The other six sign patterns contribute zero. -/
theorem identity {n t : ℕ} (ht : 2 ≤ t) (hn : n ∈ Finset.Ico (t^3) (2*t^3))
    (ha : 2*t ≤ n.minFac) (hb : 2*t ≤ (n+2).minFac) (hc : 2*t ≤ (2*n+1).minFac) :
    liouville (n*(n+2)) + liouville (n*(2*n+1)) -
      liouville (n+2) - liouville (2*n+1) +
      4 * (if n.Prime ∧ ¬(n+2).Prime ∧ ¬(2*n+1).Prime then (1:ℤ) else 0) =
    4 * (if n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime then (1:ℤ) else 0) := by
  obtain ⟨a,b,c⟩ := blockSigns ht hn ha hb hc
  rw [liouville_apply_mul, liouville_apply_mul, a,b,c]
  by_cases p : n.Prime <;> by_cases q : (n+2).Prime <;> by_cases r : (2*n+1).Prime <;>
    norm_num [p,q,r]

/-- For a sifted composite only the smaller factor lies on or below the square
root. Thus the inner sum detects compositeness without double counting squares. -/
theorem firstMoment (t m : ℕ) (ht : 2 ≤ t) (hm : 2 ≤ m) (small : m ≤ 4*t^3)
    (sift : 2*t ≤ m.minFac) :
    liouville m + 1 = 2 * (∑ d ∈ Finset.Icc (2*t) (Nat.sqrt (4*t^3)),
      if d^2 ≤ m ∧ d ∣ m then (1:ℤ) else 0) := by
  have bound : m < (2*t)^3 := by
    rw [mul_pow]
    have := Nat.pow_le_pow_left ht 3
    omega
  rw [siftedSign hm bound sift,Finset.sum_boole]
  let D := (Finset.Icc (2*t) (Nat.sqrt (4*t^3))).filter (fun d => d^2 ≤ m ∧ d ∣ m)
  change (if m.Prime then (-1:ℤ) else 1) + 1 = 2 * (D.card : ℤ)
  by_cases prime : m.Prime
  · have nil : D = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨mem,sq,dvd⟩ := Finset.mem_filter.mp hd
      have l := (Finset.mem_Icc.mp mem).1
      rcases (Nat.dvd_prime prime).mp dvd with e|e
      · omega
      · subst d
        nlinarith
    rw [if_pos prime, nil]
    simp
  · obtain ⟨p,q,hp,hq,e,_,le,rfl⟩ := twoFactors hm bound sift prime
    have one : D = {m.minFac} := by
      ext d
      simp only [D,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
      constructor
      · rintro ⟨⟨low,_⟩,sq,dvd⟩
        have dl := Nat.minFac_le_of_dvd (by omega : 2 ≤ d) dvd
        obtain ⟨f,hf⟩ := dvd
        have div : q ∣ d*f := by rw [← hf,← e]; exact dvd_mul_left _ _
        have pos := hq.pos
        rcases hq.dvd_mul.mp div with left|right
        · have qd := Nat.le_of_dvd (by omega) left
          nlinarith
        · have fp : 0 < f := by
            by_contra! h
            have hf0 : f = 0 := by omega
            rw [hf0,mul_zero] at hf
            omega
          have qf := Nat.le_of_dvd fp right
          nlinarith
      · rintro rfl
        have sq := Nat.minFac_sq_le_self (by omega) prime
        exact ⟨⟨sift,Nat.le_sqrt.mpr (by nlinarith)⟩,sq,Nat.minFac_dvd m⟩
    rw [if_neg prime,one]
    simp

/-- Interchanging the sums leaves divisibility counts at individual moduli. -/
theorem countDivisors (t : ℕ) (ht : 2 ≤ t) (R : Finset ℕ) (f : ℕ → ℕ)
    (size : ∀ n ∈ R, 2 ≤ f n ∧ f n ≤ 4*t^3 ∧ 2*t ≤ (f n).minFac) :
    (∑ n ∈ R, liouville (f n)) + (R.card : ℤ) =
    2 * ∑ d ∈ Finset.Icc (2*t) (Nat.sqrt (4*t^3)),
      (((R.filter fun n => d^2 ≤ f n ∧ d ∣ f n).card) : ℤ) := by
  have one (n : ℕ) (hn : n ∈ R) := firstMoment t (f n) ht (size n hn).1
    (size n hn).2.1 (size n hn).2.2
  have h := Finset.sum_congr rfl one
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at h
  simpa only [Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,mul_one] using h

/-- The sifted block contains every prime triple. Summing the sign identity
therefore gives the count in the full block, with an explicit correction. -/
theorem countTriples (t : ℕ) (ht : 2 ≤ t) :
    let R := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      2*t ≤ n.minFac ∧ 2*t ≤ (n+2).minFac ∧ 2*t ≤ (2*n+1).minFac)
    let T := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime)
    let U := R.filter (fun n => n.Prime ∧ ¬(n+2).Prime ∧ ¬(2*n+1).Prime)
    (∑ n ∈ R, (liouville (n*(n+2)) + liouville (n*(2*n+1)))) -
      (∑ n ∈ R, liouville (n+2)) - (∑ n ∈ R, liouville (2*n+1)) +
      4 * (U.card : ℤ) = 4 * (T.card : ℤ) := by
  intro R T U
  have keep : (R.filter (fun n => n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime)) = T := by
    ext n
    simp only [R,T,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨mem,a,b,c⟩
      have le := (blockBounds ht mem).1
      refine ⟨⟨mem,?_⟩,a,b,c⟩
      rw [a.minFac_eq,b.minFac_eq,c.minFac_eq]
      omega
  have row (n : ℕ) (h : n ∈ R) :=
    identity ht (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2.1
      (Finset.mem_filter.mp h).2.2.1 (Finset.mem_filter.mp h).2.2.2
  have total := Finset.sum_congr rfl row
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, keep] at total
  exact total

/-- Here T counts prime triples, U records the correction, B and C are
incidence counts and A uses only pair correlations. No third moment occurs. -/
theorem blockCount (t : ℕ) (ht : 2 ≤ t) :
    let R := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      2*t ≤ n.minFac ∧ 2*t ≤ (n+2).minFac ∧ 2*t ≤ (2*n+1).minFac)
    let T := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime)
    let U := R.filter (fun n => n.Prime ∧ ¬(n+2).Prime ∧ ¬(2*n+1).Prime)
    let B := ∑ d ∈ Finset.Icc (2*t) (Nat.sqrt (4*t^3)),
      (((R.filter fun n => d^2 ≤ n+2 ∧ d ∣ n+2).card) : ℤ)
    let C := ∑ d ∈ Finset.Icc (2*t) (Nat.sqrt (4*t^3)),
      (((R.filter fun n => d^2 ≤ 2*n+1 ∧ d ∣ 2*n+1).card) : ℤ)
    let A := ∑ n ∈ R, (liouville (n*(n+2)) + liouville (n*(2*n+1)))
    4 * (T.card : ℤ) = A + 2 * (R.card : ℤ) - 2*B - 2*C + 4 * (U.card : ℤ) := by
  intro R T U B C A
  have b : (∑ n ∈ R, liouville (n+2)) + (R.card : ℤ) = 2*B := by
    apply countDivisors t ht R (fun n => n+2)
    intro n hn
    obtain ⟨mem,_,cut,_⟩ := Finset.mem_filter.mp hn
    have upper := (Finset.mem_Ico.mp mem).2
    exact ⟨by omega,by omega,cut⟩
  have c : (∑ n ∈ R, liouville (2*n+1)) + (R.card : ℤ) = 2*C := by
    apply countDivisors t ht R (fun n => 2*n+1)
    intro n hn
    obtain ⟨mem,_,_,cut⟩ := Finset.mem_filter.mp hn
    have upper := (Finset.mem_Ico.mp mem).2
    have lower := (blockBounds ht mem).1
    exact ⟨by omega,by omega,cut⟩
  have eq : A - (∑ n ∈ R, liouville (n+2)) - (∑ n ∈ R, liouville (2*n+1)) +
      4 * (U.card : ℤ) = 4 * (T.card : ℤ) := countTriples t ht
  linarith only [b,c,eq]

/-- Each incidence count costs at most 7/8 of the sifted count after doubling.
This leaves at least a quarter of the sifted count before adding A. The correlation bound preserves a strictly positive count. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a072669_R1.H1 := by
  rintro ⟨L,hb⟩ ⟨M,hc⟩ ha
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t,ht,a⟩ := ha (L+M+N+2)
  let R := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
      2*t ≤ n.minFac ∧ 2*t ≤ (n+2).minFac ∧ 2*t ≤ (2*n+1).minFac)
  let T := (Finset.Ico (t^3) (2*t^3)).filter (fun n =>
    n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime)
  let U := R.filter (fun n => n.Prime ∧ ¬(n+2).Prime ∧ ¬(2*n+1).Prime)
  have b := hb t (by omega)
  have c := hc t (by omega)
  have total := blockCount t (by omega)
  have u : (0:ℤ) ≤ U.card := by positivity
  have large : (0:ℤ) < T.card := by
    dsimp only at a b c total
    unfold U R at u
    unfold T
    linarith only [total,a,b,c,u]
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < T.card by exact_mod_cast large)
  obtain ⟨mem,pr⟩ := Finset.mem_filter.mp hn
  have lower := (Finset.mem_Ico.mp mem).1
  have pow : t ≤ t^3 := Nat.le_self_pow (by decide) _
  exact ⟨n,pr,by omega⟩

end OMA.R_oeis_a072669_R1_H1_R1
