import OMAReductions.R_oeis_a000720_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A000720
-- Credit: @PythonProgrammer77

-- Count the survivors of trial division by all primes through b.
private def tally (b a n : ℕ) :=
  Nat.count (fun i => Nat.gcd (a+i) b.factorial = 1) n

private lemma tally_add (b a n m : ℕ) :
    tally b a (n+m) = tally b a n + tally b (a+n) m := by
  unfold tally
  rw [Nat.count_add]
  simp only [Nat.add_assoc]

private lemma upper (a b n : ℕ) (ha : b < a) :
    Nat.primeCounting (a+n) ≤ Nat.primeCounting a + tally b (a+1) n := by
  change Nat.count Nat.Prime (a+n+1) ≤ Nat.count Nat.Prime (a+1) + _
  rw [show a+n+1 = a+1+n by omega, Nat.count_add]
  apply Nat.add_le_add_left
  apply Nat.count_mono_left
  intro j _ hp
  exact hp.coprime_iff_not_dvd.mpr (fun hd => (by omega : ¬ a+1+j ≤ b) (hp.dvd_factorial.mp hd))

-- Below 57² any composite above 56 has a prime divisor at most 56.
private lemma small_prime (n : ℕ) (hl : 56 < n) (hu : n ≤ 3162)
    (hg : Nat.gcd n (Nat.factorial 56) = 1) : n.Prime := by
  by_contra h
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) h
  have hle : n.minFac ≤ 56 := by
    by_contra! hc
    have := Nat.pow_le_pow_left (by omega : 57 ≤ n.minFac) 2
    omega
  have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hle)
  rw [hg] at hdiv
  exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one hdiv

private lemma lower : tally 56 57 3106 ≤ Nat.primeCounting 3162 := by
  have ha : tally 56 57 3106 ≤ Nat.count (fun j => Nat.Prime (57+j)) 3106 := by
    apply Nat.count_mono_left
    intro j hj hg
    exact small_prime _ (by omega) (by omega) hg
  have hb := Nat.count_add Nat.Prime 57 3106
  rw [show 57 + 3106 = 3163 by rfl] at hb
  change _ ≤ Nat.count Nat.Prime 3163
  rw [hb]
  exact ha.trans (Nat.le_add_left _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowLLL : tally 56 57 388 = 70 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowLLR : tally 56 445 388 = 59 := by decide +kernel

private lemma lowLL : tally 56 57 776 = 129 := by
  have h := tally_add 56 57 388 388
  rw [show 388 + 388 = 776 from rfl, show 57 + 388 = 445 from rfl,
    lowLLL, lowLLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowLRL : tally 56 833 388 = 54 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowLRR : tally 56 1221 389 = 55 := by decide +kernel

private lemma lowLR : tally 56 833 777 = 109 := by
  have h := tally_add 56 833 388 389
  rw [show 388 + 389 = 777 from rfl, show 833 + 388 = 1221 from rfl,
    lowLRL, lowLRR] at h
  exact h

private lemma lowL : tally 56 57 1553 = 238 := by
  have h := tally_add 56 57 776 777
  rw [show 776 + 777 = 1553 from rfl, show 57 + 776 = 833 from rfl,
    lowLL, lowLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowRLL : tally 56 1610 388 = 48 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowRLR : tally 56 1998 388 = 52 := by decide +kernel

private lemma lowRL : tally 56 1610 776 = 100 := by
  have h := tally_add 56 1610 388 388
  rw [show 388 + 388 = 776 from rfl, show 1610 + 388 = 1998 from rfl,
    lowRLL, lowRLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowRRL : tally 56 2386 388 = 49 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma lowRRR : tally 56 2774 389 = 43 := by decide +kernel

private lemma lowRR : tally 56 2386 777 = 92 := by
  have h := tally_add 56 2386 388 389
  rw [show 388 + 389 = 777 from rfl, show 2386 + 388 = 2774 from rfl,
    lowRRL, lowRRR] at h
  exact h

private lemma lowR : tally 56 1610 1553 = 192 := by
  have h := tally_add 56 1610 776 777
  rw [show 776 + 777 = 1553 from rfl, show 1610 + 776 = 2386 from rfl,
    lowRL, lowRR] at h
  exact h

private lemma low : tally 56 57 3106 = 430 := by
  have h := tally_add 56 57 1553 1553
  rw [show 1553 + 1553 = 3106 from rfl, show 57 + 1553 = 1610 from rfl,
    lowL, lowR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLLLL : tally 500 9998245 307 = 31 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLLLR : tally 500 9998552 307 = 30 := by decide +kernel

private lemma highLLL : tally 500 9998245 614 = 61 := by
  have h := tally_add 500 9998245 307 307
  rw [show 307 + 307 = 614 from rfl, show 9998245 + 307 = 9998552 from rfl,
    highLLLL, highLLLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLLRL : tally 500 9998859 307 = 24 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLLRR : tally 500 9999166 308 = 31 := by decide +kernel

private lemma highLLR : tally 500 9998859 615 = 55 := by
  have h := tally_add 500 9998859 307 308
  rw [show 307 + 308 = 615 from rfl, show 9998859 + 307 = 9999166 from rfl,
    highLLRL, highLLRR] at h
  exact h

private lemma highLL : tally 500 9998245 1229 = 116 := by
  have h := tally_add 500 9998245 614 615
  rw [show 614 + 615 = 1229 from rfl, show 9998245 + 614 = 9998859 from rfl,
    highLLL, highLLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLRLL : tally 500 9999474 307 = 23 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLRLR : tally 500 9999781 308 = 21 := by decide +kernel

private lemma highLRL : tally 500 9999474 615 = 44 := by
  have h := tally_add 500 9999474 307 308
  rw [show 307 + 308 = 615 from rfl, show 9999474 + 307 = 9999781 from rfl,
    highLRLL, highLRLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLRRL : tally 500 10000089 307 = 29 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highLRRR : tally 500 10000396 308 = 24 := by decide +kernel

private lemma highLRR : tally 500 10000089 615 = 53 := by
  have h := tally_add 500 10000089 307 308
  rw [show 307 + 308 = 615 from rfl, show 10000089 + 307 = 10000396 from rfl,
    highLRRL, highLRRR] at h
  exact h

private lemma highLR : tally 500 9999474 1230 = 97 := by
  have h := tally_add 500 9999474 615 615
  rw [show 615 + 615 = 1230 from rfl, show 9999474 + 615 = 10000089 from rfl,
    highLRL, highLRR] at h
  exact h

private lemma highL : tally 500 9998245 2459 = 213 := by
  have h := tally_add 500 9998245 1229 1230
  rw [show 1229 + 1230 = 2459 from rfl, show 9998245 + 1229 = 9999474 from rfl,
    highLL, highLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRLLL : tally 500 10000704 307 = 34 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRLLR : tally 500 10001011 307 = 22 := by decide +kernel

private lemma highRLL : tally 500 10000704 614 = 56 := by
  have h := tally_add 500 10000704 307 307
  rw [show 307 + 307 = 614 from rfl, show 10000704 + 307 = 10001011 from rfl,
    highRLLL, highRLLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRLRL : tally 500 10001318 307 = 28 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRLRR : tally 500 10001625 308 = 26 := by decide +kernel

private lemma highRLR : tally 500 10001318 615 = 54 := by
  have h := tally_add 500 10001318 307 308
  rw [show 307 + 308 = 615 from rfl, show 10001318 + 307 = 10001625 from rfl,
    highRLRL, highRLRR] at h
  exact h

private lemma highRL : tally 500 10000704 1229 = 110 := by
  have h := tally_add 500 10000704 614 615
  rw [show 614 + 615 = 1229 from rfl, show 10000704 + 614 = 10001318 from rfl,
    highRLL, highRLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRRLL : tally 500 10001933 307 = 26 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRRLR : tally 500 10002240 308 = 27 := by decide +kernel

private lemma highRRL : tally 500 10001933 615 = 53 := by
  have h := tally_add 500 10001933 307 308
  rw [show 307 + 308 = 615 from rfl, show 10001933 + 307 = 10002240 from rfl,
    highRRLL, highRRLR] at h
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRRRL : tally 500 10002548 307 = 27 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma highRRRR : tally 500 10002855 308 = 27 := by decide +kernel

private lemma highRRR : tally 500 10002548 615 = 54 := by
  have h := tally_add 500 10002548 307 308
  rw [show 307 + 308 = 615 from rfl, show 10002548 + 307 = 10002855 from rfl,
    highRRRL, highRRRR] at h
  exact h

private lemma highRR : tally 500 10001933 1230 = 107 := by
  have h := tally_add 500 10001933 615 615
  rw [show 615 + 615 = 1230 from rfl, show 10001933 + 615 = 10002548 from rfl,
    highRRL, highRRR] at h
  exact h

private lemma highR : tally 500 10000704 2459 = 217 := by
  have h := tally_add 500 10000704 1229 1230
  rw [show 1229 + 1230 = 2459 from rfl, show 10000704 + 1229 = 10001933 from rfl,
    highRL, highRR] at h
  exact h

private lemma high : tally 500 9998245 4918 = 430 := by
  have h := tally_add 500 9998245 2459 2459
  rw [show 2459 + 2459 = 4918 from rfl, show 9998245 + 2459 = 10000704 from rfl,
    highL, highR] at h
  exact h

-- Include the first feasible width x=3162 and the entire initial y range
-- through ten million. The parity of y and primality of x+y are unnecessary.
private lemma initial_bound (x y : ℕ) (hu : x ≤ 300 ∨ y ≤ 10000000)
    (hl : 3158 < x) (he : x % 2 = 0) (hsq : x^2 < y) (hp : Nat.Prime (x+1)) :
    Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy : y ≤ 10000000 := by omega
  have hx : x ≤ 3162 := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : 3163 ≤ x) 2
    omega
  have heq : x = 3162 := by
    by_contra! h
    have h' : x+1 = 3161 := by omega
    rw [h'] at hp
    have hdiv := hp.eq_one_or_self_of_dvd 29 ⟨109,rfl⟩
    omega
  subst x
  have h1 := Nat.monotone_primeCounting (by omega : 3162 + y ≤ 10003162)
  have h2 := Nat.monotone_primeCounting (by omega : 9998244 ≤ y)
  have h3 := upper 9998244 500 4918 (by decide)
  rw [show 9998244 + 4918 = 10003162 by rfl, show 9998244 + 1 = 9998245 by rfl,
    high] at h3
  have h4 := lower
  rw [low] at h4
  omega


theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H3_R1.H1 := by
  intro x y hu hl he hsq _ _ hp
  exact initial_bound x y (Or.inl hu) hl he hsq hp
