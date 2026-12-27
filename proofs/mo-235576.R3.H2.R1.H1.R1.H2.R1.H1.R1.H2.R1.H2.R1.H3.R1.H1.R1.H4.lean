import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Five prime factors in the cofactor, least prime 53 or 59.

* Original question, part 1: https://mathoverflow.net/questions/235576
  (formalized by @mgv27, R3 by @bigdegenenergy).
* The cofactor equation and congruence conditions come from the reductions,
  with the final split by @jacobtop-tcg:
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean
* The partial factorization model, rational bounds and tree verifier are
  adapted from @bigdegenenergy's six-prime odd-perfect-number certificate
  https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-516513.R2.H1.R3.H1.R1.H4.R1.H2.lean .

The ratio σ(n)/n for n = m² is strictly below 27/26. To justify using
27/26 for upper tests too, we prove that replacing even one local factor
by its infinite geometric sum puts the product strictly above 27/26.
Indeed if p^e exactly divides n, then p^(e+1) < 27 n by slack_bound.
Every exponent is even and positive, with lower bound four in two
specified congruence cases. Local geometric sums must also avoid
3 and primes failing the given Euler test. We use Lucas certificates for
large primes in these tests. We bound the final prime from above and
test the lower product at the largest possible odd value. For the last
two primes this lets us discard intervals by a checked sweep, branching
only on the exceptions. A bit sieve removes small prime multiples.
For two especially large ranges a small integral deficit puts the last
two primes on one of a few hyperbolas. Certified decompositions of the
corresponding integers let us exclude all possible divisors in bulk.
All computations are verified in the kernel.
-/




namespace FivePrimeCofactor59

open Finset ArithmeticFunction


private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_nonneg (by linarith) (by linarith)

private theorem primeRatio_mono {p a b : ℕ} (hp : 2 ≤ p) (h : a ≤ b) :
    primeRatio p a ≤ primeRatio p b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have lePow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) h
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr lePow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private theorem primeRatio_lt_limit {p e : ℕ} (hp : 2 ≤ p) : primeRatio p e < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio primeLimit
  exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by linarith)

private theorem primeLimit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem sigma_primeRatio {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have geo := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at geo
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  linear_combination geo

private theorem one_le_primeRatio {p e : ℕ} (hp : 2 ≤ p) : 1 ≤ primeRatio p e := by
  exact (show primeRatio p 0 = 1 by
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    simp [primeRatio, div_self (show (p : ℚ) - 1 ≠ 0 by linarith)]) ▸
    primeRatio_mono hp (Nat.zero_le e)

private theorem stepRatio {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 1 = 1 + ((p : ℚ)⁻¹) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  ring

private def C : ℚ := 27/26

/- Lucas primality certificates. -/
private def binaryPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := binaryPow a p k (n/2)
    (y*y*(if n%2 = 0 then 1 else a))%p

private theorem binaryPow_val {a p k n : ℕ} (lt : n < 2^k) :
    ((binaryPow a p k n : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero => simp at lt; simp [binaryPow, lt]
  | succ k ih =>
    rw [pow_succ] at lt
    rw [binaryPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih (by omega), ← pow_add]
    split
    · rw [Nat.cast_one, mul_one]
      congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

private theorem binaryPow_test {a p k n : ℕ} (lt : n < 2^k) :
    (a : ZMod p)^n = 1 ↔ binaryPow a p k n % p = 1 % p := by
  rw [← binaryPow_val lt, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  rfl

private theorem primeMember {q : ℕ} {s : List {n : ℕ // n.Prime}}
    (hq : q.Prime) (dvd : q ∣ (s.map Subtype.val).prod) : q ∈ s.map Subtype.val := by
  induction s with
  | nil => exact (hq.not_dvd_one (by simpa using dvd)).elim
  | cons p s ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at dvd
    rcases dvd with h | h
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime p.2).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih h))

private theorem certify {p : ℕ} (a k : ℕ) (s : List {n : ℕ // n.Prime})
    (ok : (decide (p-1 < 2^k ∧ (s.map Subtype.val).prod = p-1 ∧ binaryPow a p k (p-1) % p = 1 % p)
      && (s.map Subtype.val).all (fun q => binaryPow a p k ((p-1)/q) % p != 1 % p)) = true) :
    Nat.Prime p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨lt, prod, pow⟩, all⟩ := ok
  refine lucas_primality p (a : ZMod p) ((binaryPow_test lt).mpr pow) ?_
  intro q hq dvd
  rw [ne_eq, binaryPow_test ((Nat.div_le_self (p-1) q).trans_lt lt)]
  exact all q (primeMember hq (by rw [prod]; exact dvd))

private theorem pr3 : Nat.Prime 3 := by norm_num
private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr19 : Nat.Prime 19 := by norm_num
private theorem pr29 : Nat.Prime 29 := by norm_num
private theorem pr31 : Nat.Prime 31 := by norm_num
private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr43 : Nat.Prime 43 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr79 : Nat.Prime 79 := by norm_num
private theorem pr101 : Nat.Prime 101 := by norm_num
private theorem pr103 : Nat.Prime 103 := by norm_num
private theorem pr127 : Nat.Prime 127 := by norm_num
private theorem pr139 : Nat.Prime 139 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr163 : Nat.Prime 163 := by norm_num
private theorem pr199 : Nat.Prime 199 := by norm_num
private theorem pr211 : Nat.Prime 211 := by norm_num
private theorem pr271 : Nat.Prime 271 := by norm_num
private theorem pr281 : Nat.Prime 281 := by norm_num
private theorem pr379 : Nat.Prime 379 := by norm_num
private theorem pr439 : Nat.Prime 439 := by norm_num
private theorem pr449 : Nat.Prime 449 := by norm_num
private theorem pr487 : Nat.Prime 487 := by norm_num
private theorem pr523 : Nat.Prime 523 := by norm_num
private theorem pr547 : Nat.Prime 547 := by norm_num
private theorem pr571 : Nat.Prime 571 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr727 : Nat.Prime 727 := by norm_num
private theorem pr751 : Nat.Prime 751 := by norm_num
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr811 : Nat.Prime 811 := by norm_num
private theorem pr881 : Nat.Prime 881 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr1087 : Nat.Prime 1087 := by norm_num
private theorem pr1459 : Nat.Prime 1459 := by norm_num
private theorem pr1483 : Nat.Prime 1483 := by norm_num
private theorem pr1627 : Nat.Prime 1627 := by norm_num
private theorem pr1699 : Nat.Prime 1699 := by norm_num
private theorem pr2083 : Nat.Prime 2083 := by norm_num
private theorem pr3691 : Nat.Prime 3691 := by norm_num
private theorem pr3847 : Nat.Prime 3847 := by norm_num
private theorem pr3931 : Nat.Prime 3931 := by norm_num
private theorem pr4051 : Nat.Prime 4051 := by norm_num
private theorem pr5023 : Nat.Prime 5023 := by norm_num
private theorem pr5503 : Nat.Prime 5503 := by norm_num
private theorem pr6079 : Nat.Prime 6079 := by norm_num
private theorem pr7219 : Nat.Prime 7219 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr8933 : Nat.Prime 8933 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr12583 : Nat.Prime 12583 := by norm_num
private theorem pr12967 : Nat.Prime 12967 := by norm_num
private theorem pr14071 : Nat.Prime 14071 := by norm_num
private theorem pr26839 : Nat.Prime 26839 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr48907 : Nat.Prime 48907 := by norm_num
private theorem pr56911 : Nat.Prime 56911 := by norm_num
private theorem pr62047 : Nat.Prime 62047 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr103231 : Nat.Prime 103231 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨31,pr31⟩,⟨37,pr37⟩] (by decide +kernel)
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr125539 : Nat.Prime 125539 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr142591 : Nat.Prime 142591 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr1669 : Nat.Prime 1669 := by norm_num
private theorem pr150211 : Nat.Prime 150211 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨1669,pr1669⟩] (by decide +kernel)
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr479 : Nat.Prime 479 := by norm_num
private theorem pr158071 : Nat.Prime 158071 := certify 6 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨479,pr479⟩] (by decide +kernel)
private theorem pr1069 : Nat.Prime 1069 := by norm_num
private theorem pr352771 : Nat.Prime 352771 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨1069,pr1069⟩] (by decide +kernel)
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr739 : Nat.Prime 739 := by norm_num
private theorem pr376891 : Nat.Prime 376891 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨739,pr739⟩] (by decide +kernel)
private theorem pr359 : Nat.Prime 359 := by norm_num
private theorem pr398491 : Nat.Prime 398491 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨37,pr37⟩,⟨359,pr359⟩] (by decide +kernel)
private theorem pr113 : Nat.Prime 113 := by norm_num
private theorem pr677 : Nat.Prime 677 := by norm_num
private theorem pr459007 : Nat.Prime 459007 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨113,pr113⟩,⟨677,pr677⟩] (by decide +kernel)
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr701 : Nat.Prime 701 := by norm_num
private theorem pr492103 : Nat.Prime 492103 := certify 23 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨701,pr701⟩] (by decide +kernel)
private theorem pr263 : Nat.Prime 263 := by norm_num
private theorem pr569659 : Nat.Prime 569659 := certify 2 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨19,pr19⟩,⟨263,pr263⟩] (by decide +kernel)
private theorem pr579883 : Nat.Prime 579883 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨127,pr127⟩,⟨761,pr761⟩] (by decide +kernel)
private theorem pr773 : Nat.Prime 773 := by norm_num
private theorem pr598303 : Nat.Prime 598303 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨773,pr773⟩] (by decide +kernel)
private theorem pr857 : Nat.Prime 857 := by norm_num
private theorem pr735307 : Nat.Prime 735307 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨857,pr857⟩] (by decide +kernel)
private theorem pr1097 : Nat.Prime 1097 := by norm_num
private theorem pr1204507 : Nat.Prime 1204507 := certify 5 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨61,pr61⟩,⟨1097,pr1097⟩] (by decide +kernel)
private theorem pr197 : Nat.Prime 197 := by norm_num
private theorem pr1181 : Nat.Prime 1181 := by norm_num
private theorem pr1395943 : Nat.Prime 1395943 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨197,pr197⟩,⟨1181,pr1181⟩] (by decide +kernel)
private theorem pr1193 : Nat.Prime 1193 := by norm_num
private theorem pr1424443 : Nat.Prime 1424443 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨199,pr199⟩,⟨1193,pr1193⟩] (by decide +kernel)
private theorem pr1217 : Nat.Prime 1217 := by norm_num
private theorem pr1482307 : Nat.Prime 1482307 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨29,pr29⟩,⟨1217,pr1217⟩] (by decide +kernel)
private theorem pr229 : Nat.Prime 229 := by norm_num
private theorem pr1373 : Nat.Prime 1373 := by norm_num
private theorem pr1886503 : Nat.Prime 1886503 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨229,pr229⟩,⟨1373,pr1373⟩] (by decide +kernel)
private theorem pr1709 : Nat.Prime 1709 := by norm_num
private theorem pr2922391 : Nat.Prime 2922391 := certify 17 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨1709,pr1709⟩] (by decide +kernel)
private theorem pr3877 : Nat.Prime 3877 := by norm_num
private theorem pr4629139 : Nat.Prime 4629139 := certify 2 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨199,pr199⟩,⟨3877,pr3877⟩] (by decide +kernel)
private theorem pr223 : Nat.Prime 223 := by norm_num
private theorem pr5813611 : Nat.Prime 5813611 := certify 2 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨79,pr79⟩,⟨223,pr223⟩] (by decide +kernel)
private theorem pr227 : Nat.Prime 227 := by norm_num
private theorem pr4423 : Nat.Prime 4423 := by norm_num
private theorem pr6024127 : Nat.Prime 6024127 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨227,pr227⟩,⟨4423,pr4423⟩] (by decide +kernel)
private theorem pr2729 : Nat.Prime 2729 := by norm_num
private theorem pr7450171 : Nat.Prime 7450171 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨2729,pr2729⟩] (by decide +kernel)
private theorem pr2789 : Nat.Prime 2789 := by norm_num
private theorem pr7781311 : Nat.Prime 7781311 := certify 21 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨31,pr31⟩,⟨2789,pr2789⟩] (by decide +kernel)
private theorem pr2969 : Nat.Prime 2969 := by norm_num
private theorem pr8817931 : Nat.Prime 8817931 := certify 13 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨2969,pr2969⟩] (by decide +kernel)
private theorem pr3041 : Nat.Prime 3041 := by norm_num
private theorem pr9250723 : Nat.Prime 9250723 := certify 11 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨3041,pr3041⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr179 : Nat.Prime 179 := by norm_num
private theorem pr3221 : Nat.Prime 3221 := by norm_num
private theorem pr10378063 : Nat.Prime 10378063 := certify 11 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨179,pr179⟩,⟨3221,pr3221⟩] (by decide +kernel)
private theorem pr3989 : Nat.Prime 3989 := by norm_num
private theorem pr15916111 : Nat.Prime 15916111 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨3989,pr3989⟩] (by decide +kernel)
private theorem pr4217 : Nat.Prime 4217 := by norm_num
private theorem pr17787307 : Nat.Prime 17787307 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨37,pr37⟩,⟨4217,pr4217⟩] (by decide +kernel)
private theorem pr67271 : Nat.Prime 67271 := by norm_num
private theorem pr22199431 : Nat.Prime 22199431 := certify 7 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨67271,pr67271⟩] (by decide +kernel)
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr28792661 : Nat.Prime 28792661 := certify 2 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨37,pr37⟩,⟨41,pr41⟩,⟨73,pr73⟩] (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 := by norm_num
private theorem pr39449441 : Nat.Prime 39449441 := certify 7 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨79,pr79⟩,⟨3121,pr3121⟩] (by decide +kernel)
private theorem pr71 : Nat.Prime 71 := by norm_num
private theorem pr6389 : Nat.Prime 6389 := by norm_num
private theorem pr40825711 : Nat.Prime 40825711 := certify 11 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨71,pr71⟩,⟨6389,pr6389⟩] (by decide +kernel)
private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr6761 : Nat.Prime 6761 := by norm_num
private theorem pr45717883 : Nat.Prime 45717883 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨23,pr23⟩,⟨6761,pr6761⟩] (by decide +kernel)
private theorem pr8093 : Nat.Prime 8093 := by norm_num
private theorem pr65504743 : Nat.Prime 65504743 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨71,pr71⟩,⟨8093,pr8093⟩] (by decide +kernel)
private theorem pr8237 : Nat.Prime 8237 := by norm_num
private theorem pr67856407 : Nat.Prime 67856407 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨1373,pr1373⟩,⟨8237,pr8237⟩] (by decide +kernel)
private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr8741 : Nat.Prime 8741 := by norm_num
private theorem pr76413823 : Nat.Prime 76413823 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨31,pr31⟩,⟨47,pr47⟩,⟨8741,pr8741⟩] (by decide +kernel)
private theorem pr8753 : Nat.Prime 8753 := by norm_num
private theorem pr76623763 : Nat.Prime 76623763 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨1459,pr1459⟩,⟨8753,pr8753⟩] (by decide +kernel)
private theorem pr89 : Nat.Prime 89 := by norm_num
private theorem pr769 : Nat.Prime 769 := by norm_num
private theorem pr136883 : Nat.Prime 136883 := certify 2 18 [⟨2,pr2⟩,⟨89,pr89⟩,⟨769,pr769⟩] (by decide +kernel)
private theorem pr4927789 : Nat.Prime 4927789 := certify 2 23 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨136883,pr136883⟩] (by decide +kernel)
private theorem pr147833671 : Nat.Prime 147833671 := certify 12 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨4927789,pr4927789⟩] (by decide +kernel)
private theorem pr1013 : Nat.Prime 1013 := by norm_num
private theorem pr160479461 : Nat.Prime 160479461 := certify 2 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨89,pr89⟩,⟨89,pr89⟩,⟨1013,pr1013⟩] (by decide +kernel)
private theorem pr1195723 : Nat.Prime 1195723 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr251101831 : Nat.Prime 251101831 := certify 6 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨1195723,pr1195723⟩] (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := by norm_num
private theorem pr262209281 : Nat.Prime 262209281 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨127,pr127⟩,⟨1613,pr1613⟩] (by decide +kernel)
private theorem pr743 : Nat.Prime 743 := by norm_num
private theorem pr126311 : Nat.Prime 126311 := certify 23 17 [⟨2,pr2⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨743,pr743⟩] (by decide +kernel)
private theorem pr875335231 : Nat.Prime 875335231 := certify 7 30 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨126311,pr126311⟩] (by decide +kernel)
private theorem pr467 : Nat.Prime 467 := by norm_num
private theorem pr43052731 : Nat.Prime 43052731 := certify 2 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨439,pr439⟩,⟨467,pr467⟩] (by decide +kernel)
private theorem pr1205476469 : Nat.Prime 1205476469 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨43052731,pr43052731⟩] (by decide +kernel)
private theorem pr277 : Nat.Prime 277 := by norm_num
private theorem pr7673 : Nat.Prime 7673 := by norm_num
private theorem pr5908670381 : Nat.Prime 5908670381 := certify 2 33 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨139,pr139⟩,⟨277,pr277⟩,⟨7673,pr7673⟩] (by decide +kernel)
private theorem pr52379047267 : Nat.Prime 52379047267 := certify 2 36 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨31,pr31⟩,⟨61,pr61⟩,⟨97,pr97⟩,⟨523,pr523⟩] (by decide +kernel)
private theorem pr1801 : Nat.Prime 1801 := by norm_num
private theorem pr153436090543 : Nat.Prime 153436090543 := certify 3 38 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨37,pr37⟩,⟨73,pr73⟩,⟨751,pr751⟩,⟨1801,pr1801⟩] (by decide +kernel)
private theorem pr373 : Nat.Prime 373 := by norm_num
private theorem pr502628805631 : Nat.Prime 502628805631 := certify 3 39 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨89,pr89⟩,⟨373,pr373⟩,⟨8011,pr8011⟩] (by decide +kernel)
private theorem pr53 : Nat.Prime 53 := by norm_num
private theorem pr131 : Nat.Prime 131 := by norm_num
private theorem pr2011 : Nat.Prime 2011 := by norm_num
private theorem pr3851 : Nat.Prime 3851 := by norm_num
private theorem pr5581 : Nat.Prime 5581 := by norm_num
private theorem pr178250690949465223 : Nat.Prime 178250690949465223 := certify 5 58 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨53,pr53⟩,⟨131,pr131⟩,⟨2011,pr2011⟩,⟨3851,pr3851⟩,⟨5581,pr5581⟩] (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

set_option maxHeartbeats 2000000 in
private def banned : List {q : ℕ // Forbidden q} :=
  [⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨211, forbid 8 pr211 (by decide +kernel)⟩,
   ⟨459007, forbid 19 pr459007 (by decide +kernel)⟩,
   ⟨492103, forbid 19 pr492103 (by decide +kernel)⟩,
   ⟨12967, forbid 14 pr12967 (by decide +kernel)⟩,
   ⟨103231, forbid 17 pr103231 (by decide +kernel)⟩,
   ⟨487, forbid 9 pr487 (by decide +kernel)⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨579883, forbid 20 pr579883 (by decide +kernel)⟩,
   ⟨598303, forbid 20 pr598303 (by decide +kernel)⟩,
   ⟨9250723, forbid 24 pr9250723 (by decide +kernel)⟩,
   ⟨4051, forbid 12 pr4051 (by decide +kernel)⟩,
   ⟨735307, forbid 20 pr735307 (by decide +kernel)⟩,
   ⟨352771, forbid 19 pr352771 (by decide +kernel)⟩,
   ⟨5503, forbid 13 pr5503 (by decide +kernel)⟩,
   ⟨811, forbid 10 pr811 (by decide +kernel)⟩,
   ⟨5023, forbid 13 pr5023 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨103, forbid 7 pr103 (by decide +kernel)⟩,
   ⟨14071, forbid 14 pr14071 (by decide +kernel)⟩,
   ⟨439, forbid 9 pr439 (by decide +kernel)⟩,
   ⟨139, forbid 8 pr139 (by decide +kernel)⟩,
   ⟨1204507, forbid 21 pr1204507 (by decide +kernel)⟩,
   ⟨1395943, forbid 21 pr1395943 (by decide +kernel)⟩,
   ⟨1424443, forbid 21 pr1424443 (by decide +kernel)⟩,
   ⟨1699, forbid 11 pr1699 (by decide +kernel)⟩,
   ⟨1482307, forbid 21 pr1482307 (by decide +kernel)⟩,
   ⟨125539, forbid 17 pr125539 (by decide +kernel)⟩,
   ⟨127, forbid 7 pr127 (by decide +kernel)⟩,
   ⟨142591, forbid 18 pr142591 (by decide +kernel)⟩,
   ⟨1886503, forbid 21 pr1886503 (by decide +kernel)⟩,
   ⟨158071, forbid 18 pr158071 (by decide +kernel)⟩,
   ⟨199, forbid 8 pr199 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨6079, forbid 13 pr6079 (by decide +kernel)⟩,
   ⟨26839, forbid 15 pr26839 (by decide +kernel)⟩,
   ⟨12583, forbid 14 pr12583 (by decide +kernel)⟩,
   ⟨2922391, forbid 22 pr2922391 (by decide +kernel)⟩,
   ⟨29, forbid 5 pr29 (by decide +kernel)⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨5813611, forbid 23 pr5813611 (by decide +kernel)⟩,
   ⟨6024127, forbid 23 pr6024127 (by decide +kernel)⟩,
   ⟨17787307, forbid 25 pr17787307 (by decide +kernel)⟩,
   ⟨67, forbid 7 pr67 (by decide +kernel)⟩,
   ⟨7450171, forbid 23 pr7450171 (by decide +kernel)⟩,
   ⟨41, forbid 6 pr41 (by decide +kernel)⟩,
   ⟨3691, forbid 12 pr3691 (by decide +kernel)⟩,
   ⟨271, forbid 9 pr271 (by decide +kernel)⟩,
   ⟨15916111, forbid 24 pr15916111 (by decide +kernel)⟩,
   ⟨379, forbid 9 pr379 (by decide +kernel)⟩,
   ⟨571, forbid 10 pr571 (by decide +kernel)⟩,
   ⟨398491, forbid 19 pr398491 (by decide +kernel)⟩,
   ⟨163, forbid 8 pr163 (by decide +kernel)⟩,
   ⟨1483, forbid 11 pr1483 (by decide +kernel)⟩,
   ⟨150211, forbid 18 pr150211 (by decide +kernel)⟩,
   ⟨52379047267, forbid 36 pr52379047267 (by decide +kernel)⟩,
   ⟨881, forbid 10 pr881 (by decide +kernel)⟩,
   ⟨3, Or.inl rfl⟩,
   ⟨449, forbid 9 pr449 (by decide +kernel)⟩,
   ⟨3847, forbid 12 pr3847 (by decide +kernel)⟩,
   ⟨547, forbid 10 pr547 (by decide +kernel)⟩,
   ⟨3931, forbid 12 pr3931 (by decide +kernel)⟩,
   ⟨160479461, forbid 28 pr160479461 (by decide +kernel)⟩,
   ⟨178250690949465223, forbid 58 pr178250690949465223 (by decide +kernel)⟩,
   ⟨1627, forbid 11 pr1627 (by decide +kernel)⟩,
   ⟨65504743, forbid 26 pr65504743 (by decide +kernel)⟩,
   ⟨67856407, forbid 27 pr67856407 (by decide +kernel)⟩,
   ⟨40825711, forbid 26 pr40825711 (by decide +kernel)⟩,
   ⟨523, forbid 10 pr523 (by decide +kernel)⟩,
   ⟨751, forbid 10 pr751 (by decide +kernel)⟩,
   ⟨147833671, forbid 28 pr147833671 (by decide +kernel)⟩,
   ⟨761, forbid 10 pr761 (by decide +kernel)⟩,
   ⟨5908670381, forbid 33 pr5908670381 (by decide +kernel)⟩,
   ⟨727, forbid 10 pr727 (by decide +kernel)⟩,
   ⟨76413823, forbid 27 pr76413823 (by decide +kernel)⟩,
   ⟨76623763, forbid 27 pr76623763 (by decide +kernel)⟩,
   ⟨86143, forbid 17 pr86143 (by decide +kernel)⟩,
   ⟨875335231, forbid 30 pr875335231 (by decide +kernel)⟩,
   ⟨376891, forbid 19 pr376891 (by decide +kernel)⟩,
   ⟨2083, forbid 12 pr2083 (by decide +kernel)⟩,
   ⟨251101831, forbid 28 pr251101831 (by decide +kernel)⟩,
   ⟨1087, forbid 11 pr1087 (by decide +kernel)⟩,
   ⟨151, forbid 8 pr151 (by decide +kernel)⟩,
   ⟨62047, forbid 16 pr62047 (by decide +kernel)⟩,
   ⟨28792661, forbid 25 pr28792661 (by decide +kernel)⟩,
   ⟨45717883, forbid 26 pr45717883 (by decide +kernel)⟩,
   ⟨30103, forbid 15 pr30103 (by decide +kernel)⟩,
   ⟨39449441, forbid 26 pr39449441 (by decide +kernel)⟩,
   ⟨8011, forbid 13 pr8011 (by decide +kernel)⟩,
   ⟨691, forbid 10 pr691 (by decide +kernel)⟩,
   ⟨101, forbid 7 pr101 (by decide +kernel)⟩,
   ⟨502628805631, forbid 39 pr502628805631 (by decide +kernel)⟩,
   ⟨8933, forbid 14 pr8933 (by decide +kernel)⟩,
   ⟨10303, forbid 14 pr10303 (by decide +kernel)⟩,
   ⟨991, forbid 10 pr991 (by decide +kernel)⟩,
   ⟨10332211, forbid 24 pr10332211 (by decide +kernel)⟩,
   ⟨262209281, forbid 28 pr262209281 (by decide +kernel)⟩,
   ⟨4629139, forbid 23 pr4629139 (by decide +kernel)⟩,
   ⟨7219, forbid 13 pr7219 (by decide +kernel)⟩,
   ⟨56911, forbid 16 pr56911 (by decide +kernel)⟩,
   ⟨22199431, forbid 25 pr22199431 (by decide +kernel)⟩,
   ⟨10378063, forbid 24 pr10378063 (by decide +kernel)⟩,
   ⟨153436090543, forbid 38 pr153436090543 (by decide +kernel)⟩,
   ⟨281, forbid 9 pr281 (by decide +kernel)⟩,
   ⟨569659, forbid 20 pr569659 (by decide +kernel)⟩,
   ⟨8817931, forbid 24 pr8817931 (by decide +kernel)⟩,
   ⟨48907, forbid 16 pr48907 (by decide +kernel)⟩,
   ⟨1459, forbid 11 pr1459 (by decide +kernel)⟩,
   ⟨7781311, forbid 23 pr7781311 (by decide +kernel)⟩,
   ⟨1205476469, forbid 31 pr1205476469 (by decide +kernel)⟩]

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

private def ValidExp (p e : ℕ) : Prop :=
  Even e ∧ ∀ q, Forbidden q → ¬ q ∣ geom p e

private def firstExp (p : ℕ) : ℕ := if p%3 = 1 ∨ p%7 = 2 ∨ p%7 = 4 then 4 else 2

private theorem nextExp_le {p e a : ℕ} (valid : ValidExp p a)
    (checked : e % 2 = 0) (lb : e ≤ a) (ne : a ≠ e) : e + 2 ≤ a := by
  have ha := Nat.even_iff.mp valid.1
  omega

private structure Row where
  prime : ℕ
  exp : ℕ
  fixed : Bool
  deriving DecidableEq

private def Row.lower (r : Row) : ℚ := primeRatio r.prime r.exp

private def Row.upper (r : Row) : ℚ :=
  if r.fixed then r.lower else primeLimit r.prime

private def Row.Fits (f : ℕ → ℕ) (r : Row) : Prop :=
  2 ≤ r.prime ∧ r.exp ≤ f r.prime ∧ (r.fixed = true → f r.prime = r.exp) ∧
    ValidExp r.prime (f r.prime)

private def knownRatio (f : ℕ → ℕ) (rs : List Row) : ℚ :=
  (rs.map (fun r => primeRatio r.prime (f r.prime))).prod

private def tailRatio (f : ℕ → ℕ) (ps : List ℕ) : ℚ :=
  (ps.map (fun p => primeRatio p (f p))).prod

private def lower (rs : List Row) : ℚ := (rs.map Row.lower).prod

private def upper (rs : List Row) : ℚ := (rs.map Row.upper).prod

private def tailUpper (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => primeLimit p * tailUpper (p+2) k

private def GoodPrime (f : ℕ → ℕ) (skip lo p : ℕ) : Prop :=
  p.Prime ∧ p % 2 = 1 ∧ p ≠ skip ∧ lo ≤ p ∧ firstExp p ≤ f p ∧ ValidExp p (f p)

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e+1), p^i := by
  unfold geom
  split
  next h =>
    rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (show 0 < p-1 by omega)]
  next => rfl

private def Slack (f : ℕ → ℕ) (ps : List ℕ) (y : ℚ) : Prop :=
  ∀ p ∈ ps, C * primeRatio p (f p) < y * primeLimit p

private structure Model (skip : ℕ) (f : ℕ → ℕ) (rs : List Row) (lo : ℕ) (ps : List ℕ) : Prop where
  rows : ∀ r ∈ rs, r.Fits f
  remain : ∀ p ∈ ps, GoodPrime f skip lo p
  sorted : ps.Pairwise (· < ·)
  length : rs.length + ps.length = 5
  value : knownRatio f rs * tailRatio f ps < C
  support : Slack f (rs.map Row.prime ++ ps) (knownRatio f rs * tailRatio f ps)

private def Closed (skip : ℕ) (rs : List Row) (lo : ℕ) : Prop :=
  ∀ f ps, Model skip f rs lo ps → False

private theorem lower_le {f : ℕ → ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.Fits f) : lower rs ≤ knownRatio f rs := by
  induction rs with
  | nil => simp [lower, knownRatio]
  | cons r rs ih =>
    obtain ⟨hp, he, _, _⟩ := h r (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    change r.lower * lower rs ≤ primeRatio r.prime (f r.prime) * knownRatio f rs
    have hprod : 0 ≤ knownRatio f rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (h s (by simp [hs])).1
    calc
      r.lower * lower rs ≤ r.lower * knownRatio f rs :=
        mul_le_mul_of_nonneg_left hr (primeRatio_nonneg hp)
      _ ≤ _ := mul_le_mul_of_nonneg_right (primeRatio_mono hp he) hprod

private theorem known_le_upper {f : ℕ → ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.Fits f) : knownRatio f rs ≤ upper rs := by
  induction rs with
  | nil => simp [upper, knownRatio]
  | cons r rs ih =>
    obtain ⟨hp, _, he, _⟩ := h r (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    change primeRatio r.prime (f r.prime) * knownRatio f rs ≤ r.upper * upper rs
    have hb : primeRatio r.prime (f r.prime) ≤ r.upper := by
      cases hf : r.fixed
      · simpa [Row.upper, hf] using (primeRatio_lt_limit (e := f r.prime) hp).le
      · simp [Row.upper, Row.lower, hf, he hf]
    have hprod : 0 ≤ knownRatio f rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (h s (by simp [hs])).1
    calc
      _ ≤ r.upper * knownRatio f rs := mul_le_mul_of_nonneg_right hb hprod
      _ ≤ _ := mul_le_mul_of_nonneg_left hr ((primeRatio_nonneg hp).trans hb)

private theorem tail_ge_one {f : ℕ → ℕ} {skip lo : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, GoodPrime f skip lo p) : 1 ≤ tailRatio f ps := by
  unfold tailRatio
  apply List.one_le_prod
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact one_le_primeRatio (h p hp).1.two_le

private theorem tail_ge_factor {f : ℕ → ℕ} {skip lo q : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, GoodPrime f skip lo p) (hq : q ∈ ps) :
    primeRatio q (f q) ≤ tailRatio f ps := by
  induction ps with
  | nil => simp at hq
  | cons r rs ih =>
    have valid : ∀ p ∈ rs, GoodPrime f skip lo p := fun p hp => h p (by simp [hp])
    have r1 := one_le_primeRatio (e := f r) (h r (by simp)).1.two_le
    change primeRatio q (f q) ≤ primeRatio r (f r) * tailRatio f rs
    rcases List.mem_cons.mp hq with rfl | hm
    · simpa using mul_le_mul_of_nonneg_left (tail_ge_one valid) ((by decide : (0:ℚ) ≤ 1).trans r1)
    · calc
        _ ≤ tailRatio f rs := ih valid hm
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_right r1
            ((by decide : (0:ℚ) ≤ 1).trans (tail_ge_one valid))

private theorem tail_le_upper {f : ℕ → ℕ} {skip lo : ℕ} {ps : List ℕ}
    (hlo : 2 ≤ lo) (odd : lo % 2 = 1) (sorted : ps.Pairwise (· < ·))
    (h : ∀ p ∈ ps, GoodPrime f skip lo p) : tailRatio f ps ≤ tailUpper lo ps.length := by
  induction ps generalizing lo with
  | nil => simp [tailRatio, tailUpper]
  | cons p ps ih =>
    obtain ⟨hp, ho, _, hle, _, _⟩ := h p (by simp)
    obtain ⟨before, hs⟩ := List.pairwise_cons.mp sorted
    have hb : ∀ q ∈ ps, GoodPrime f skip (lo+2) q := by
      intro q hq
      obtain ⟨prime, qo, ne13, _, exp, ev⟩ := h q (by simp [hq])
      have := before q hq
      exact ⟨prime, qo, ne13, by omega, exp, ev⟩
    have hr := ih (lo := lo+2) (by omega) (by omega) hs hb
    have hfirst : primeRatio p (f p) ≤ primeLimit lo :=
      (primeRatio_lt_limit hp.two_le).le.trans (primeLimit_antitone hlo hle)
    change primeRatio p (f p) * tailRatio f ps ≤ primeLimit lo * tailUpper (lo+2) ps.length
    calc
      _ ≤ primeLimit lo * tailRatio f ps :=
        mul_le_mul_of_nonneg_right hfirst ((by decide : (0 : ℚ) ≤ 1).trans (tail_ge_one hb))
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (primeLimit_nonneg hlo)

private theorem close_over {rs : List Row} {skip lo : ℕ} (h : C < lower rs) : Closed skip rs lo := by
  intro f ps m
  have h1 := lower_le m.rows
  have h2 := tail_ge_one m.remain
  have h3 : knownRatio f rs ≤ knownRatio f rs * tailRatio f ps := by
    simpa using mul_le_mul_of_nonneg_left h2 (show 0 ≤ knownRatio f rs by linarith [show 0 < C by norm_num [C]])
  linarith [m.value]

private theorem knownNN {f : ℕ → ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.Fits f) : 0 ≤ knownRatio f rs := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  exact primeRatio_nonneg (h r hr).1

private theorem withFirst {f : ℕ → ℕ} {rs : List Row} {lo skip p : ℕ} {ps : List ℕ}
    (m : Model skip f rs lo (p :: ps)) : C < upper rs * (primeLimit p * tailRatio f ps) := by
  have hp := (m.remain p (by simp)).1.two_le
  have pp : 0 < primeRatio p (f p) := lt_of_lt_of_le (by norm_num) (one_le_primeRatio hp)
  have tail := tail_ge_one (ps := ps) (fun q hq => m.remain q (by simp [hq]))
  have sup := m.support p (by simp)
  change C * primeRatio p (f p) <
    knownRatio f rs * (primeRatio p (f p) * tailRatio f ps) * primeLimit p at sup
  have h : C < knownRatio f rs * (primeLimit p * tailRatio f ps) := by
    apply (mul_lt_mul_iff_of_pos_right pp).mp
    apply lt_of_lt_of_eq sup
    ring
  exact h.trans_le (mul_le_mul_of_nonneg_right (known_le_upper m.rows)
    (mul_nonneg (primeLimit_nonneg hp) (by linarith)))

private theorem withRow {f : ℕ → ℕ} {rs : List Row} {lo skip : ℕ}
    (m : Model skip f rs lo []) (r : Row) (mem : r ∈ rs) (free : r.fixed = false) :
    C < upper rs := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp mem
  have hp := (m.rows _ mem).1
  have pp : 0 < primeRatio r.prime (f r.prime) :=
    lt_of_lt_of_le (by norm_num) (one_le_primeRatio hp)
  have ha : ∀ s ∈ a, s.Fits f := fun s hs => m.rows s (by simp [hs])
  have hb : ∀ s ∈ b, s.Fits f := fun s hs => m.rows s (by simp [hs])
  have sup := m.support r.prime (by simp)
  have h : C < knownRatio f a * (primeLimit r.prime * knownRatio f b) := by
    apply (mul_lt_mul_iff_of_pos_right pp).mp
    apply lt_of_lt_of_eq sup
    simp [knownRatio, tailRatio]
    ring
  rw [show upper (a ++ r :: b) = upper a * (primeLimit r.prime * upper b) by
    simp [upper, Row.upper, free]]
  exact h.trans_le (mul_le_mul (known_le_upper ha)
    (mul_le_mul_of_nonneg_left (known_le_upper hb) (primeLimit_nonneg hp))
    (mul_nonneg (primeLimit_nonneg hp) (knownNN hb)) ((knownNN ha).trans (known_le_upper ha)))

private theorem close_under {rs : List Row} {skip lo : ℕ} (hl : 2 ≤ lo) (ho : lo % 2 = 1)
    (free : rs.length < 5 ∨ (rs.any (fun r => !r.fixed)) = true)
    (h : upper rs * tailUpper lo (5-rs.length) < C) : Closed skip rs lo := by
  intro f ps m
  have len : ps.length = 5-rs.length := by have := m.length; omega
  rw [← len] at h
  cases ps with
  | nil =>
    obtain ⟨r, mem, fixed⟩ := List.any_eq_true.mp (free.resolve_left (by
      have := m.length; simp at this; omega))
    exact (not_lt_of_ge (withRow m r mem (by simpa using fixed)).le) (by simpa [tailUpper] using h)
  | cons p ps =>
    obtain ⟨hp, po, _, hle, _, _⟩ := m.remain p (by simp)
    obtain ⟨before, sorted⟩ := List.pairwise_cons.mp m.sorted
    have hb : ∀ q ∈ ps, GoodPrime f skip (lo+2) q := by
      intro q hq
      obtain ⟨prime, qo, ne, _, exp, ev⟩ := m.remain q (by simp [hq])
      have := before q hq
      exact ⟨prime, qo, ne, by omega, exp, ev⟩
    have t := tail_le_upper (by omega) (by omega) sorted hb
    have lim := primeLimit_antitone hl hle
    have nn := (knownNN m.rows).trans (known_le_upper m.rows)
    have rhs := mul_le_mul_of_nonneg_left (mul_le_mul lim t
      (le_trans (by norm_num) (tail_ge_one hb)) (primeLimit_nonneg hl)) nn
    exact (not_lt_of_ge ((withFirst m).le.trans rhs)) h

private theorem smallFactors {p t : ℕ} (hp : p.Prime)
    (s : List ℕ) (hs : s.all (fun q => decide (0 < q ∧ q ≤ t)) = true)
    (hl : t < p) : Nat.gcd p s.prod = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  induction s with
  | nil => simp
  | cons q s ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [List.prod_cons, Nat.coprime_mul_iff_right]
    exact ⟨hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_lt.mpr
      (Nat.le_of_dvd hs.1.1 h)) (hs.1.2.trans_lt hl)), ih hs.2⟩

private def small773 : ℕ := 373387134482414296689580968743789145632199739873135792017109301955066833414184750347749359165889747559209227754795175987068170961223057469131255253083501171134315797851768054563725721463203730201198862492513925279415573307755708009187186095107251933690715448474359740458476035290074305970416548978181202470542095499452322145
private theorem gcd773 {p : ℕ} (hp : p.Prime) (lt : 773 < p) : Nat.gcd p small773 = 1 := by
  let s : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773]
  rw [show small773 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small23 : ℕ := 111546435
private theorem gcd23 {p : ℕ} (hp : p.Prime) (lt : 23 < p) : Nat.gcd p small23 = 1 := by
  let s : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]
  rw [show small23 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def composite (p : ℕ) : Bool :=
  if 773 < p then Nat.gcd p small773 != 1
  else if 23 < p then Nat.gcd p small23 != 1
  else decide (p = 9 ∨ p = 15 ∨ p = 21)

private theorem composite_false {p : ℕ} (hp : p.Prime) : composite p = false := by
  unfold composite
  split
  next lt => simp [gcd773 hp lt]
  split
  next lt => simp [gcd23 hp lt]
  have h : ¬ (p = 9 ∨ p = 15 ∨ p = 21) := by
    rintro (rfl | rfl | rfl) <;> norm_num at hp
  simp [h]

private def small1567 : ℕ := 175811524750816335677905233628460082067864226434665915565901185418451894123366106653539811911901905108164427868633364030117162069069993266064018029900981415998336838009635698540990003174102994457552763883338254536823186961405493553578453442225324284850434804533708930061767940826566829840874100265743316913
private theorem gcd1567 {p : ℕ} (hp : p.Prime) (lt : 1567 < p) : Nat.gcd p small1567 = 1 := by
  let s : List ℕ := [787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1433, 1439, 1447, 1451, 1453, 1471, 1481, 1483, 1487, 1493, 1499, 1523, 1531, 1549, 1553, 1559, 1567]
  rw [show small1567 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small2801 : ℕ := 48414105285077413941300800672372980541331053675279268770575295210545049612896685981448990918670559432376125346881856494479196085586263025721482279027584216731020708906338669371996552299031821383098030740127055475355662194307328889244036568156433087121245354917161583881576160365532667608407442086657458937052920185418861362980561239
private theorem gcd2801 {p : ℕ} (hp : p.Prime) (lt : 2801 < p) : Nat.gcd p small2801 = 1 := by
  let s : List ℕ := [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1663, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1783, 1787, 1789, 1801, 1811, 1823, 1847, 1867, 1871, 1873, 1877, 1889, 1901, 1907, 1913, 1931, 1973, 1979, 1987, 1993, 1999, 2017, 2027, 2029, 2053, 2063, 2083, 2087, 2099, 2111, 2129, 2137, 2141, 2143, 2161, 2179, 2207, 2213, 2221, 2237, 2243, 2267, 2297, 2309, 2311, 2339, 2341, 2347, 2371, 2377, 2381, 2389, 2411, 2417, 2423, 2441, 2447, 2473, 2477, 2503, 2531, 2551, 2591, 2593, 2609, 2671, 2677, 2693, 2707, 2711, 2731, 2749, 2767, 2777, 2797, 2801]
  rw [show small2801 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small5039 : ℕ := 9260767689205714327650683827263249875350572060962294236398360615411416813479415671342896991851109951155525607401448802312005958521850842149066876443857870298712486283342800705791485052555016761311988698473728516052332123680361893539073533378162955624143757243155048857702663767633460135251825867075807863697790694364700445438967301712915078871025295137798011
private theorem gcd5039 {p : ℕ} (hp : p.Prime) (lt : 5039 < p) : Nat.gcd p small5039 = 1 := by
  let s : List ℕ := [2833, 2837, 2843, 2851, 2909, 2953, 2963, 2969, 2971, 2999, 3001, 3011, 3041, 3061, 3121, 3167, 3169, 3181, 3187, 3209, 3251, 3253, 3257, 3271, 3323, 3331, 3343, 3347, 3361, 3371, 3373, 3389, 3449, 3463, 3467, 3499, 3511, 3533, 3539, 3541, 3559, 3571, 3623, 3701, 3709, 3739, 3767, 3779, 3833, 3847, 3851, 3881, 3889, 3929, 3931, 3943, 3947, 4013, 4021, 4049, 4051, 4057, 4079, 4099, 4127, 4129, 4153, 4157, 4231, 4243, 4261, 4297, 4327, 4337, 4339, 4409, 4423, 4447, 4481, 4483, 4507, 4513, 4523, 4547, 4583, 4639, 4651, 4657, 4703, 4721, 4723, 4799, 4831, 4871, 4967, 4969, 4973, 5003, 5023, 5039]
  rw [show small5039 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small10903 : ℕ := 900722476847848095194919529691369277274036257869028759159585807413022819924392581971532616035719516364272021861927480371316410241499046762114679716026717087292892731940510248349915497040005143927741414526137736339714329167939568592827557888488205705717007942900723191016809639375711286379248854223374436115050436513026317254350814096651196598051964348054262365145503316251227122691529161
private theorem gcd10903 {p : ℕ} (hp : p.Prime) (lt : 10903 < p) : Nat.gcd p small10903 = 1 := by
  let s : List ℕ := [5119, 5167, 5171, 5209, 5233, 5281, 5303, 5323, 5393, 5413, 5417, 5449, 5479, 5501, 5503, 5581, 5641, 5647, 5749, 5779, 5791, 5857, 5867, 5881, 5903, 5923, 6007, 6073, 6079, 6101, 6173, 6203, 6263, 6353, 6427, 6449, 6491, 6547, 6581, 6661, 6689, 6793, 6833, 6869, 6911, 6959, 6997, 7019, 7207, 7211, 7333, 7369, 7507, 7643, 7681, 7753, 7879, 7901, 8101, 8167, 8171, 8287, 8369, 8387, 8447, 8599, 8707, 8803, 8807, 8819, 8887, 9013, 9137, 9239, 9241, 9281, 9371, 9397, 9403, 9463, 9623, 9749, 9811, 9829, 9839, 9857, 9871, 9973, 10159, 10193, 10271, 10343, 10427, 10499, 10513, 10597, 10733, 10739, 10889, 10903]
  rw [show small10903 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small51439 : ℕ := 629657804650930911155730357555167155834734220330222895379598278778400081026722749072958108858143683985743141390704151212885455114317270230863184326021516262183601065999224065610109004738219054872081127547396520673330677376962912640729099333910541312485798375383679182628077554870198254805457702210922235609761741389834848162975076991137204235118365548770587457402140932507453815689647769041602299686136130034034302317375544602496191667
private theorem gcd51439 {p : ℕ} (hp : p.Prime) (lt : 51439 < p) : Nat.gcd p small51439 = 1 := by
  let s : List ℕ := [11057, 11113, 11239, 11299, 11321, 11353, 11411, 11887, 12379, 12409, 12611, 12781, 12889, 13249, 13463, 13577, 13633, 13729, 13873, 13883, 14293, 14447, 14629, 14699, 14843, 14951, 15187, 15299, 15439, 15569, 16319, 16333, 16381, 16691, 16927, 16993, 17209, 17293, 18121, 18443, 18517, 19073, 19183, 19471, 19541, 19751, 19793, 20051, 20393, 20551, 21179, 21319, 21881, 22783, 23473, 23539, 23629, 23719, 24337, 24919, 25849, 27259, 27883, 28559, 28661, 29251, 29717, 29833, 29983, 30029, 30161, 30313, 31147, 31333, 31337, 31849, 32327, 33037, 33911, 35053, 36919, 37139, 37549, 38261, 38921, 39317, 39373, 40709, 41113, 42923, 43223, 43399, 43457, 47041, 47119, 48733, 49339, 49477, 50551, 51439]
  rw [show small51439 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small174467 : ℕ := 287826582519398221082744352194583196038661835682621714676386296926467415325862867349599177815923465615260427860624955491589888625093669
private theorem gcd174467 {p : ℕ} (hp : p.Prime) (lt : 174467 < p) : Nat.gcd p small174467 = 1 := by
  let s : List ℕ := [51473, 52253, 53899, 57793, 61297, 63647, 68227, 69661, 70621, 79633, 82373, 85061, 87281, 90599, 94049, 109063, 109201, 110503, 136601, 137029, 147289, 149503, 150959, 156733, 166619, 169457, 174467]
  rw [show small174467 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 174467 && (
    Nat.gcd p small1567 != 1 ||
    Nat.gcd p small2801 != 1 ||
    Nat.gcd p small5039 != 1 ||
    Nat.gcd p small10903 != 1 ||
    Nat.gcd p small51439 != 1 ||
    Nat.gcd p small174467 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 174467
  · simp [oddComposite, composite_false hp, gcd1567 hp (by omega), gcd2801 hp (by omega), gcd5039 hp (by omega), gcd10903 hp (by omega), gcd51439 hp (by omega), gcd174467 hp (by omega)]
  · simp [oddComposite, composite_false hp, h]

private def checkOddGap (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => oddComposite (a+2*k) && checkOddGap a k

private def firstOdd (a : ℕ) := a + (if a % 2 = 0 then 1 else 0)
private def afterGap (a len : ℕ) := firstOdd a + 2*len

private theorem gap_sound {a q len : ℕ} (verified : checkOddGap (firstOdd a) len = true)
    (lo : a ≤ q) (hi : q < afterGap a len) (hp : q.Prime) (odd : q % 2 = 1) : False := by
  have ho : firstOdd a % 2 = 1 := by unfold firstOdd; split <;> omega
  have le : firstOdd a ≤ q := by unfold firstOdd; split <;> omega
  unfold afterGap at hi
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkOddGap, Bool.and_eq_true] at verified
    by_cases h : q = firstOdd a + 2*k
    · rw [← h, oddComposite_false hp] at verified
      simp at verified
    · exact ih verified.2 (by omega)

private theorem split_exp {rs ts : List Row} {skip p e lo : ℕ}
    (he : e % 2 = 0)
    (same : Closed skip (rs ++ ⟨p,e,true⟩ :: ts) lo)
    (higher : Closed skip (rs ++ ⟨p,e+2,false⟩ :: ts) lo) :
    Closed skip (rs ++ ⟨p,e,false⟩ :: ts) lo := by
  intro f ps m
  have hr := m.rows ⟨p,e,false⟩ (by simp)
  obtain ⟨hp, hle, _, hev⟩ := hr
  have hf := hev
  rcases eq_or_ne (f p) e with eq | ne
  · apply same f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, hle, fun _ => eq, hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value
    · simpa [knownRatio, tailRatio, mul_assoc] using m.support
  · apply higher f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, nextExp_le hf he hle ne, by simp, hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value
    · simpa [knownRatio, tailRatio, mul_assoc] using m.support

private theorem split_prime {rs : List Row} {skip lo len : ℕ}
    (hg : checkOddGap (firstOdd (lo+1)) len = true)
    (hit : Closed skip (rs ++ [⟨lo,firstExp lo,false⟩]) (afterGap (lo+1) len))
    (miss : Closed skip rs (afterGap (lo+1) len)) : Closed skip rs lo := by
  intro f ps m
  by_cases found : lo ∈ ps
  · cases ps with
    | nil => simp at found
    | cons p ps =>
      obtain ⟨before, ordered⟩ := List.pairwise_cons.mp m.sorted
      have pl : lo ≤ p := (m.remain p (by simp)).2.2.2.1
      have pe : p = lo := by
        rcases List.mem_cons.mp found with eq | other
        · exact eq.symm
        · have := before lo other
          omega
      subst p
      obtain ⟨hp, _, _, _, he, even⟩ := m.remain lo (by simp)
      apply hit f ps
      refine ⟨?_, ?_, ordered, ?_, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hm | rfl
        · exact m.rows _ hm
        · exact ⟨hp.two_le, he, by simp, even⟩
      · intro q hq
        obtain ⟨qp, qo, qne, _, exp, ev⟩ := m.remain q (by simp [hq])
        have lt := before q hq
        exact ⟨qp, qo, qne, by
          by_contra! h
          exact gap_sound hg (by omega) h qp qo, exp, ev⟩
      · have hlen := m.length
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · simpa [knownRatio, tailRatio, mul_assoc] using m.value
      · simpa [knownRatio, tailRatio, List.append_assoc, mul_assoc] using m.support
  · apply miss f ps
    refine ⟨m.rows, ?_, m.sorted, m.length, m.value, m.support⟩
    intro q hq
    obtain ⟨qp, qo, qne, lower, exp, ev⟩ := m.remain q hq
    have ne : q ≠ lo := fun eq => found (eq ▸ hq)
    exact ⟨qp, qo, qne, by
      by_contra! h
      exact gap_sound hg (by omega) h qp qo, exp, ev⟩

private theorem raise_floor {rs : List Row} {skip lo cutoff len : ℕ}
    (hc : 2 ≤ cutoff)
    (hb : C < lower rs * (1 + (((cutoff-1 : ℕ) : ℚ)⁻¹)))
    (hg : checkOddGap (firstOdd cutoff) len = true) (later : Closed skip rs (afterGap cutoff len)) : Closed skip rs lo := by
  intro f ps m
  apply later f ps
  refine ⟨m.rows, ?_, m.sorted, m.length, m.value, m.support⟩
  intro q hq
  obtain ⟨hp, ho, hne, hlow, he, hev⟩ := m.remain q hq
  have lb : cutoff ≤ q := by
    by_contra! qlt
    have qle : (q : ℚ) ≤ ((cutoff-1 : ℕ) : ℚ) := by
      exact_mod_cast (show q ≤ cutoff-1 by omega)
    have qp : (0 : ℚ) < q := by exact_mod_cast hp.pos
    have qexp : primeRatio q 1 ≤ primeRatio q (f q) := primeRatio_mono hp.two_le (by unfold firstExp at he; split at he <;> omega)
    have hInv := (inv_le_inv₀ (lt_of_lt_of_le qp qle) qp).mpr qle
    have hRatio : 1 + (((cutoff-1 : ℕ) : ℚ)⁻¹) ≤ primeRatio q (f q) := by
      rw [stepRatio hp.two_le] at qexp
      linarith
    have hLower := lower_le m.rows
    have hn : 0 ≤ lower rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (m.rows r hr).1
    have hsingle := tail_ge_factor m.remain hq
    have hm := mul_le_mul hLower (hRatio.trans hsingle) (by positivity) (hn.trans hLower)
    have hv := m.value
    linarith
  exact ⟨hp, ho, hne, by
    by_contra! h
    exact gap_sound hg lb h hp ho, he, hev⟩


private structure Fraction where
  num : ℕ
  den : ℕ

private def Fraction.val (a : Fraction) : ℚ := (a.num : ℚ) / a.den

private def Fraction.mul (a b : Fraction) : Fraction :=
  ⟨a.num * b.num, a.den * b.den⟩

private theorem Fraction.val_mul (a b : Fraction) :
    (a.mul b).val = a.val * b.val := by
  simp [Fraction.val, Fraction.mul, Nat.cast_mul, div_mul_div_comm]

private theorem Fraction.less {a : Fraction} (hd : 0 < a.den)
    (h : 26*a.num < 27*a.den) : a.val < C := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  unfold Fraction.val C
  apply (div_lt_div_iff₀ hd' (by norm_num : (0 : ℚ) < 26)).mpr
  rw [mul_comm (a.num : ℚ)]
  exact_mod_cast h

private theorem Fraction.more {a : Fraction} (hd : 0 < a.den)
    (h : 27*a.den < 26*a.num) : C < a.val := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  unfold Fraction.val C
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 26) hd').mpr
  rw [mul_comm (a.num : ℚ)]
  exact_mod_cast h

private def exactFrac (p e : ℕ) : Fraction :=
  ⟨p^(e+1)-1, p^e*(p-1)⟩

private def limitFrac (p : ℕ) : Fraction := ⟨p,p-1⟩

private theorem exactFrac_pos {p : ℕ} (h : 2 ≤ p) (e : ℕ) : 0 < (exactFrac p e).den := by
  change 0 < p^e*(p-1)
  exact Nat.mul_pos (pow_pos (by omega) e) (by omega)

private theorem exactFrac_val {p : ℕ} (h : 2 ≤ p) (e : ℕ) :
    (exactFrac p e).val = primeRatio p e := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  have hpow : 1 ≤ p^(e+1) := Nat.one_le_pow _ _ (by omega)
  unfold Fraction.val exactFrac primeRatio
  push_cast [Nat.cast_sub hpow, Nat.cast_sub (show 1 ≤ p by omega)]
  rw [pow_succ]
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ)-1 ≠ 0 by linarith]

private theorem limitFrac_pos {p : ℕ} (h : 2 ≤ p) : 0 < (limitFrac p).den := by
  change 0 < p-1
  omega

private theorem limitFrac_val {p : ℕ} (h : 2 ≤ p) :
    (limitFrac p).val = primeLimit p := by
  unfold Fraction.val limitFrac primeLimit
  rw [Nat.cast_sub (show 1 ≤ p by omega)]
  rfl

private def boundsFrac (hi : Bool) : List Row → Fraction
  | [] => ⟨1,1⟩
  | r :: rs =>
    (if hi && !r.fixed then limitFrac r.prime else exactFrac r.prime r.exp).mul (boundsFrac hi rs)

private theorem boundsFrac_sound {f : ℕ → ℕ} {rs : List Row}
    (fits : ∀ r ∈ rs, r.Fits f) (hi : Bool) :
    0 < (boundsFrac hi rs).den ∧ (boundsFrac hi rs).val = (if hi then upper rs else lower rs) := by
  induction rs with
  | nil => simp [boundsFrac, Fraction.val, upper, lower]
  | cons r rs ih =>
    have hp := (fits r (by simp)).1
    obtain ⟨pos, val⟩ := ih (fun s hs => fits s (by simp [hs]))
    rw [boundsFrac]
    refine ⟨?_, ?_⟩
    · apply Nat.mul_pos _ pos
      split <;> first | exact exactFrac_pos hp _ | exact limitFrac_pos hp
    · rw [Fraction.val_mul, val]
      cases hi <;> cases hr : r.fixed <;>
        simp [hr, upper, lower, Row.upper, Row.lower, exactFrac_val hp, limitFrac_val hp]

private def tailFrac (p : ℕ) : ℕ → Fraction
  | 0 => ⟨1,1⟩
  | k+1 => (limitFrac p).mul (tailFrac (p+2) k)

private theorem tailFrac_sound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 < (tailFrac p k).den ∧ (tailFrac p k).val = tailUpper p k := by
  induction k generalizing p with
  | zero => simp [tailFrac, Fraction.val, tailUpper]
  | succ k ih =>
    obtain ⟨pos, val⟩ := ih (p := p+2) (by omega)
    rw [tailFrac, tailUpper]
    exact ⟨Nat.mul_pos (limitFrac_pos hp) pos, by rw [Fraction.val_mul, limitFrac_val hp, val]⟩

/- Test the largest possible odd last prime. -/
private def narrow (lo l m v : ℕ) : Bool :=
  Nat.blt v lo || Nat.blt (Nat.mul (Nat.mul (Nat.mul 27 m) v) v)
      (Nat.mul (Nat.mul 26 l) (Nat.add (Nat.add (Nat.mul v v) v) 1))

private def restTest (lo l m : ℕ) : ℕ → ℕ → Bool
  | 0, v => narrow lo l m v
  | k+1, v => narrow lo l m v || composite v && restTest lo l m k (Nat.sub v 2)

private theorem restTest_sound {lo l m k v q : ℕ} (hq : q.Prime) (odd : q%2 = 1) (lb : lo ≤ q)
    (le : q ≤ v) (ov : v%2 = 1) (ok : restTest lo l m k v = true) :
    ∃ a : ℕ, q ≤ a ∧ 27*m*a*a < 26*l*(a*a+a+1) := by
  have done (v : ℕ) (le : q ≤ v) (n : narrow lo l m v = true) :
      ∃ a : ℕ, q ≤ a ∧ 27*m*a*a < 26*l*(a*a+a+1) := by
    simp only [narrow, Bool.or_eq_true, Nat.blt_eq] at n
    exact ⟨v,le,n.resolve_left (not_lt.mpr (lb.trans le))⟩
  induction k generalizing v with
  | zero => exact done v le ok
  | succ k ih =>
    simp only [restTest, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with h | ⟨c, t⟩
    · exact done v le h
    have ne : q ≠ v := by intro e; subst v; simp [composite_false hq] at c
    exact ih (v := v-2) (by omega) (by omega) t

private def oneImpossible (l m h b lo : ℕ) : Bool :=
  let d := Nat.sub (Nat.mul 27 b) (Nat.mul 26 h)
  let u := Nat.div (Nat.sub (Nat.mul 27 b) 1) d
  let v := Nat.sub u (Nat.mod (Nat.add u 1) 2)
  Nat.blt (Nat.mul 26 h) (Nat.mul 27 b) &&
    (narrow lo l m v || composite v && restTest lo l m 2 (Nat.sub v 2))

private def twoImpossible (l m h b p : ℕ) : Bool :=
  let f := exactFrac p (firstExp p)
  oneImpossible (l*f.num) (m*f.den) (h*p) (b*(p-1)) (p+2) || oddComposite p

private theorem twoFrac {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 2 = ((p : ℚ)*p+p+1)/(p*p) := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ)-1 ≠ 0 by linarith]
  ring

private theorem shortBound {q a : ℕ} (hq : 2 ≤ q) (hqa : q ≤ a)
    (e : ℕ) (he : e = 1 ∨ e = 2) : primeRatio a e ≤ primeRatio q e := by
  have qa : (q : ℚ) ≤ a := by exact_mod_cast hqa
  have qp : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have ap := qp.trans_le qa
  have ix := (inv_le_inv₀ ap qp).mpr qa
  rcases he with rfl | rfl
  · rw [stepRatio (hq.trans hqa), stepRatio hq]
    exact add_le_add_right ix _
  · have id (p : ℕ) (hp : 2 ≤ p) : primeRatio p 2 =
        1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹)^2 := by
      rw [twoFrac hp]
      have ph : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      field_simp
    rw [id _ (hq.trans hqa), id _ hq]
    gcongr

set_option maxHeartbeats 900000 in
private theorem oneImpossible_sound {l m h b q lo : ℕ}
    (mp' : 0 < m) (bp' : 0 < b) (hq : q.Prime) (odd : q%2 = 1) (lb : lo ≤ q)
    (low : (l : ℚ)/m * primeRatio q 2 < C) (hi : C < (h : ℚ)/b * primeLimit q)
    (check : oneImpossible l m h b lo = true) : False := by
  have hq' := hq.two_le
  have qp : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have qp' : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have bp : (0 : ℚ) < b := by exact_mod_cast bp'
  have mp : (0 : ℚ) < m := by exact_mod_cast mp'
  let d := 27*b-26*h
  let u := (27*b-1)/d
  let v := u - (u+1)%2
  have test : 26*h < 27*b ∧ restTest lo l m 3 v = true := by
    rw [restTest]
    simp only [oneImpossible, Bool.and_eq_true, Nat.blt_eq] at check
    exact check
  obtain ⟨hd, hv⟩ := test
  have dp : 0 < d := by unfold d; omega
  rw [C, primeLimit, div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (by positivity),
    mul_comm ((h : ℚ)*q), ← mul_assoc, ← mul_assoc] at hi
  have aux : 27*b*(q-1) < 26*h*q := by
    have qs : 1 ≤ q := by omega
    exact_mod_cast (show 27*(b : ℚ)*((q-1 : ℕ) : ℚ) < 26*h*q by
      rw [Nat.cast_sub qs, Nat.cast_one]; exact hi)
  have maxq : q ≤ u := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [mul_comm, show d = 27*b-26*h from rfl, Nat.sub_mul]
    rw [Nat.mul_sub, Nat.mul_one] at aux
    omega
  have le₀ : q ≤ v := by unfold v; omega
  have ov : v%2 = 1 := by unfold v at *; omega
  obtain ⟨v, le, bad⟩ := restTest_sound hq odd lb le₀ ov hv
  have vp : (0 : ℚ) < v := qp.trans_le (by exact_mod_cast le)
  have hl := (mul_le_mul_of_nonneg_left (shortBound hq' le 2 (.inr rfl))
    (by positivity : (0 : ℚ) ≤ l/m)).trans_lt low
  rw [twoFrac (hq'.trans le), div_mul_div_comm, C,
    div_lt_div_iff₀ (by positivity) (by norm_num), mul_comm _ (26 : ℚ)] at hl
  have aux2 : 26*l*(v*v+v+1) < 27*m*v*v := by simp only [mul_assoc]; exact_mod_cast hl
  omega

private theorem twoImpossible_sound {l m h b p q : ℕ}
    (mp : 0 < m) (bp : 0 < b) (hp : p.Prime) (hq : q.Prime) (odd : q%2 = 1) (lt : p+2 ≤ q)
    (low : (l : ℚ)/m * primeRatio p (firstExp p) * primeRatio q 2 < C)
    (hi : C < (h : ℚ)/b * primeLimit p * primeLimit q)
    (check : twoImpossible l m h b p = true) : False := by
  simp only [twoImpossible, oddComposite_false hp, Bool.or_false] at check
  have pp := hp.pos
  have pp' := hp.two_le
  refine oneImpossible_sound (Nat.mul_pos mp (exactFrac_pos pp' _))
    (Nat.mul_pos bp (by omega)) hq odd lt ?_ ?_ check
  · rw [← exactFrac_val pp' (firstExp p)] at low
    unfold Fraction.val at low
    rw [div_mul_div_comm] at low
    push_cast
    exact low
  · rw [primeLimit, div_mul_div_comm] at hi
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    exact hi

private def block (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, p => g p
  | k+1, p => block g k p && block g k (p+2*2^k)

private theorem block_sound {g : ℕ → Bool} {k a p : ℕ} (v : block g k a = true)
    (h : a ≤ p) (hp : p < a+2*2^k) (ho : p%2 = a%2) : g p = true := by
  induction k generalizing a with
  | zero => rw [show p = a by norm_num at hp; omega]; exact v
  | succ k ih =>
    simp only [block, Bool.and_eq_true] at v
    rw [pow_succ] at hp
    by_cases lt : p < a+2*2^k
    · exact ih v.1 h lt ho
    · exact ih v.2 (by omega) (by omega) (by omega)

private def blocks (g : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, n => n == 0
  | k+1, p, n =>
    if 2^k ≤ n then block g k p && blocks g k (p+2*2^k) (n-2^k)
    else blocks g k p n

private theorem blocks_sound {g : ℕ → Bool} {k n a p : ℕ} (v : blocks g k a n = true)
    (h : a ≤ p) (hp : p < a+2*n) (ho : p%2 = a%2) : g p = true := by
  induction k generalizing a n with
  | zero => simp [blocks] at v; omega
  | succ k ih =>
    simp only [blocks] at v
    split at v
    · simp only [Bool.and_eq_true] at v
      by_cases lt : p < a+2*2^k
      · exact block_sound v.1 h lt ho
      · exact ih v.2 (by omega) (by omega) (by omega)
    · exact ih v h hp ho

private def pattern (r n : ℕ) : ℕ := (2^(r*n)-1)/(2^r-1)
private def hits (a r n : ℕ) : ℕ :=
  let j := ((r - a%r)*((r+1)/2))%r
  pattern r (n/r+1) <<< j

private def masks (a n : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => hits a r n ||| masks a n rs

private def params : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773]
private def survivors (a n : ℕ) : ℕ :=
  let modulus := 2^n
  (modulus-1) ^^^ (masks a n params % modulus)

private def offset (v : ℕ) : ℕ :=
  let t := Nat.xor v (Nat.sub v 1)
  Nat.mod (Nat.shiftRight 81998987324411344319103367722012297622977566714103587380584555770098667949338227663494664712825842628075899158169804800
    (Nat.mul (Nat.mod t 67) 6)) 64
private def eachBit (g : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => Nat.beq v 0
  | k+1, a, v =>
    Nat.beq v 0 ||
    (let j := offset v
     g (Nat.add a (Nat.mul 2 j)) &&
       eachBit g k a (Nat.xor v (Nat.shiftLeft 1 j)))

private def window (g : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, v => eachBit g 64 a v
  | k+1, a, v =>
    let d := Nat.shiftLeft 64 k
    window g k a (Nat.mod v (Nat.shiftLeft 1 d)) &&
      window g k (Nat.add a (Nat.mul 2 d)) (Nat.shiftRight v d)

private def span (n : ℕ) : ℕ :=
  if n ≤ 64 then 0 else if n ≤ 128 then 1 else if n ≤ 256 then 2 else if n ≤ 512 then 3
  else if n ≤ 1024 then 4 else if n ≤ 2048 then 5 else if n ≤ 4096 then 6 else 7

private def fast (g : ℕ → Bool) (a n : ℕ) : Bool :=
  decide (n ≤ 8192 ∧ 773 < a) && window g (span n) a (survivors a n)
private theorem pattern_val {r : ℕ} (hr : 1 < r) (n : ℕ) :
    pattern r n = ∑ i ∈ range n, (2^r)^i := by
  have hp : (1 : ℕ) < 2^r := Nat.one_lt_two_pow (by omega)
  unfold pattern
  rw [pow_mul, ← geom_sum_mul_of_one_le hp.le, Nat.mul_div_cancel _ (by omega)]

private theorem pattern_sound {r n i : ℕ} (hr : 1 < r)
    (ok : (pattern r n).testBit i = true) : r ∣ i := by
  induction n generalizing i with
  | zero => simp [pattern] at ok
  | succ k ih =>
    have step : pattern r (k+1) = 2^r * pattern r k + 1 := by
      rw [pattern_val hr, pattern_val hr, Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ']
    have hp : (1 : ℕ) < 2^r := Nat.one_lt_two_pow (by omega)
    rw [step, Nat.testBit_two_pow_mul_add _ hp] at ok
    split at ok
    · by_cases h : i = 0
      · simp [h]
      · have := Nat.testBit_lt_two_pow (x := 1) (i := i) (Nat.one_lt_two_pow h)
        simp [this] at ok
    next h =>
      rw [← Nat.sub_add_cancel (show r ≤ i by omega)]
      exact dvd_add (ih ok) (dvd_refl r)

private theorem hits_sound {a r n i : ℕ} (hr : 1 < r) (odd : r%2 = 1)
    (ok : (hits a r n).testBit i = true) : r ∣ a + 2*i := by
  let j := ((r-a%r)*((r+1)/2))%r
  change (pattern r _ <<< j).testBit i = true at ok
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ok
  have d := pattern_sound hr ok.2
  have b : r ∣ a + 2*j := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, show 2*j%r =
        (2*((r-a%r)*((r+1)/2)))%r by unfold j; rw [Nat.mul_mod_mod]]
    rw [show 2*((r-a%r)*((r+1)/2)) = (r-a%r)*(1+r) by
      rw [mul_left_comm, show 2*((r+1)/2) = 1+r by omega]]
    have hm := Nat.mod_lt a (show r > 0 by omega)
    rw [mul_add, mul_one, Nat.add_mul_mod_self_right, Nat.add_mod_mod,
      Nat.add_sub_of_le hm.le, Nat.mod_self]
  rw [show a + 2*i = a + 2*j + 2*(i-j) by have := ok.1; omega]
  exact dvd_add b (dvd_mul_of_dvd_right d _)

private theorem masks_sound {a n i : ℕ} {rs : List ℕ} (prime : Nat.Prime (a+2*i))
    (good : rs.all (fun r => decide (1 < r ∧ r%2 = 1 ∧ r ≤ 773)) = true)
    (big : 773 < a) : (masks a n rs).testBit i = false := by
  induction rs with
  | nil => simp [masks]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at good
    rw [masks, Nat.testBit_or, ih good.2, Bool.or_false]
    by_contra! h
    have dv := hits_sound good.1.1 good.1.2.1 (show (hits a r n).testBit i = true by simpa using h)
    rcases (Nat.dvd_prime prime).mp dv with h | h <;> omega

private theorem shiftAsMul (a b : ℕ) : Nat.shiftLeft a b = a * 2^b := Nat.shiftLeft_eq a b

private theorem eachBit_sound {a i k v : ℕ} {g : ℕ → Bool}
    (pass : eachBit g k a v = true) (on : v.testBit i = true) : g (a+2*i) = true := by
  induction k generalizing v with
  | zero => simp [eachBit, Nat.beq_eq] at pass; simp [pass] at on
  | succ k ih =>
    simp only [eachBit, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, shiftAsMul, one_mul] at pass
    rcases pass with hv | ⟨good, next⟩
    · simp [hv] at on
    by_cases eq : i = offset v
    · subst i; exact good
    apply ih next
    change (v ^^^ 2^(offset v)).testBit i = true
    simp [Nat.testBit_xor, on, Ne.symm eq]

private theorem window_sound {a i k v : ℕ} {g : ℕ → Bool}
    (pass : window g k a v = true) (on : v.testBit i = true) : g (a+2*i) = true := by
  induction k generalizing a i v with
  | zero => exact eachBit_sound pass on
  | succ k ih =>
    simp only [window, Bool.and_eq_true, shiftAsMul, one_mul] at pass
    change window g k a (v % 2^(64*2^k)) = true ∧
      window g k (a+2*(64*2^k)) (v >>> (64*2^k)) = true at pass
    let d := 64*2^k
    by_cases lt : i < d
    · exact ih pass.1 (by simp [on, show i < 64*2^k from lt])
    rw [show a+2*i = a+2*d+2*(i-d) by omega]
    exact ih pass.2 (by rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (show d ≤ i by omega)]; exact on)

private theorem fast_sound {a n p : ℕ} {g : ℕ → Bool} (pass : fast g a n = true)
    (prime : p.Prime) (h : a ≤ p) (hi : p < a+2*n) (odd : p%2 = a%2) :
    g p = true := by
  simp only [fast, Bool.and_eq_true, decide_eq_true_eq] at pass
  let i := (p-a)/2
  have pi : p = a+2*i := by unfold i; omega
  have lt : i < n := by omega
  rw [pi] at prime ⊢
  have nm : (masks a n params).testBit i = false :=
    masks_sound prime (by decide +kernel) pass.1.2
  apply window_sound pass.2
  simp [survivors, lt, nm]

/- A fixed sieve avoids repeated work on short intervals below 16385.
   For every odd r used here strike out 3r, 5r, ... . -/
private def cover : List ℕ → ℕ
  | [] => 0
  | r :: rs =>
      (pattern r (8192/r+1) <<< ((3*r-1)/2)) ||| cover rs

private theorem cover_sound {i : ℕ} {rs : List ℕ} (hp : Nat.Prime (1+2*i))
    (good : rs.all (fun r => decide (1 < r ∧ r%2 = 1)) = true) :
    (cover rs).testBit i = false := by
  induction rs with
  | nil => simp [cover]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at good
    rw [cover, Nat.testBit_or, ih good.2, Bool.or_false]
    by_contra! h
    rw [Nat.testBit_shiftLeft] at h
    have hit : (decide (i ≥ (3*r-1)/2) && (pattern r (8192/r+1)).testBit (i-(3*r-1)/2)) = true := by simpa using h
    simp only [Bool.and_eq_true] at hit
    obtain ⟨le,bit⟩ := hit
    have lb := of_decide_eq_true le
    have d := pattern_sound good.1.1 bit
    have eq : 1+2*i = r*3+2*(i-(3*r-1)/2) := by omega
    have dv : r ∣ 1+2*i := by rw [eq]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right d _)
    rcases (Nat.dvd_prime hp).mp dv with h | h <;> omega

private def shortMask : ℕ := 277750963886142822178424017750633815255845771009041660501528902077499749507860618321785697921473922555513371967094720499512364860187230711481500615812060149352396868377800335721417374152141400316289945455030968365489420771499052668149869860562673749550489827637187523051544592614864423656485955913295981485887413906438225596054791896887523349978912043878118495628938715540642806137119093516891566265847058361459432331127010560753188048954105339465150545405476580251385923490459821572276164554048628699801540777984868764462037884201906331362819306481690484436600185784549364369486249095148089617414534077515776234247962380145126852459723354777967058943348562656608849736123586669070682138134420013755429409348358974509293221229861890282419374885931001253194523221797518488236734191685532031877165121839895612685177254934667166764228944065195573130684129368661558345121239182585898356150545715650403559277738057269714578758771335291154059764974641618416333966264082686396092203311560847704081773166642470954094860766235198978398476897873793780818664555321752069628115896962504499100226880870073123674845904958697328565603316880577724319399946311666408814462244509602636816354597086584147911465814094172921902314370818319565401283300376550379179460319139964436311361278843357066623878047463156631434965667090075166380457491168723426280108530808436044968475146234073312737359590459177666444088887457659529273499762252742346307779699538982877578078116228451662301615483139371056112281359468099205131420180802330126296968086030896122569493208732758392166249014512746880820637926671153187123470588050649920084536540919837468489965163639099417332491577022879584660960724890558050119075077733013608425681754599478926206195444689299550503707592295738835961742339145338708903120743054853339195362580984199970901284720155504442617286016807111349144684809799404081005921074931041936225302533987441355998488328658632932346884067437639015719366395775503869342090744107080635226537476357424725111058911708683332826583004415205970085147561794643839424506711476721051307588937138731797173288736196100849408987557821002391337859186183237936847785560422806582958856011686307750656128261235421356786192045057771780677584915694906694917616374801156194644291246721063891089275152431688085147044083382768787475014549927959953960732532116499992726029234585795683040840049403411310628678136340473473605071822410682437696800902421631226892643844650046598030262497933943614678169784426385689455

private theorem shortMask_ok : shortMask = (2^8192-1) ^^^ (cover params % 2^8192) := by
  decide +kernel

private def shortScan (g : ℕ → Bool) (a n : ℕ) : Bool :=
  window g (span n) a ((shortMask >>> (a/2)) % 2^n)

private theorem shortScan_sound {a n p : ℕ} {g : ℕ → Bool} (ok : shortScan g a n = true)
    (top : a+2*n ≤ 16385) (oa : a%2 = 1)
    (hp : p.Prime) (le : a ≤ p) (hi : p < a+2*n) (odd : p%2 = a%2) : g p = true := by
  let i := (p-a)/2
  have pi : p = a+2*i := by unfold i; omega
  have pk : p = 1+2*(i+a/2) := by omega
  have il : i < n := by omega
  have ml : i+a/2 < 8192 := by omega
  have h : Nat.Prime (1+2*(i+a/2)) := pk ▸ hp
  have c : (cover params).testBit (i+a/2) = false := cover_sound h (by decide +kernel)
  rw [pi]
  apply window_sound ok
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, shortMask_ok, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, il, ml, c, decide_true, Bool.true_and, Bool.xor_false, Nat.add_comm (a/2) i]

private def scan (g : ℕ → Bool) (k a n : ℕ) : Bool :=
  if a+2*n ≤ 16385 ∧ a%2 = 1 then shortScan g a n
  else if 773 < a ∧ 160 < n then fast g a n
  else blocks (fun p => composite p || g p) k a n

private theorem scan_sound {g : ℕ → Bool} {k n a p : ℕ} (v : scan g k a n = true)
    (prime : p.Prime) (h : a ≤ p) (hp : p < a+2*n) (ho : p%2 = a%2) : g p = true := by
  unfold scan at v
  split at v
  next e => exact shortScan_sound v e.1 e.2 prime h hp ho
  split at v
  · exact fast_sound v prime h hp ho
  · have hv := blocks_sound v h hp ho
    simpa only [composite_false prime, Bool.false_or] using hv




private theorem last_one {rs : List Row} {lo skip : ℕ} (len : rs.length = 4)
    (ok : oneImpossible (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den lo = true) : Closed skip rs lo := by
  intro f ps m
  have sz : ps.length = 1 := by have := m.length; omega
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp sz
  obtain ⟨hq, odd, _, lb, he, _⟩ := m.remain q (by simp)
  have ge : 2 ≤ f q := by unfold firstExp at he; split at he <;> omega
  obtain ⟨mp, ml⟩ := boundsFrac_sound m.rows false
  obtain ⟨bp, bh⟩ := boundsFrac_sound m.rows true
  refine oneImpossible_sound mp bp hq odd lb ?_ ?_ ok
  · change (boundsFrac false rs).val * primeRatio q 2 < C
    rw [ml]
    exact (mul_le_mul (lower_le m.rows) (primeRatio_mono hq.two_le ge)
      (primeRatio_nonneg hq.two_le) (knownNN m.rows)).trans_lt (by simpa [tailRatio] using m.value)
  · change C < (boundsFrac true rs).val * primeLimit q
    rw [bh]
    simpa [tailRatio] using withFirst m

/- A cheap sufficient condition in long sweeps. Put s = 26h, u = 27b,
   w = 26l, V = 27m and t = u(p-1)-sp. The positive deficit
   D = spq - u(p-1)(q-1) is congruent to sp modulo 2t. We can
   upper-bound D*t uniformly for the entire interval. -/
private def ceilingBound (s u w V a z : ℕ) : ℕ :=
  ((s*V-u*w)*a^3+2*u*w) * z*z*u / (V*a^3)

private def quick (s u W p : ℕ) : Bool :=
  let v := Nat.mul s p
  let t := Nat.sub (Nat.mul u (Nat.sub p 1)) v
  Nat.blt W (Nat.mul t (Nat.add 1 (Nat.mod (Nat.sub v 1) (Nat.mul 2 t))))

set_option maxHeartbeats 1300000 in
private theorem deficit_small {s u w V a p q D : ℕ} (up : 0 < u) (pp : 1 < p)
    (pq : p < q) (lb : a ≤ p) (deficit : D + u*(p-1)*(q-1) = s*p*q)
    (low : w*(p*p+p+1)*(q*q+q+1) < V*p*p*q*q) :
    D * (V*a^3) ≤ ((s*V-u*w)*a^3+2*u*w) * p*q := by
  have qp : 1 < q := by omega
  have id (x : ℕ) (hx : 1 < x) : (x*x+x+1)*(x-1)+1 = x^3 := by
    have eq : x-1+1 = x := by omega
    linear_combination (x*x+x+1)*eq
  have l := Nat.mul_lt_mul_of_pos_right low (show 0 < u*(p-1)*(q-1) by
    exact Nat.mul_pos (Nat.mul_pos up (by omega)) (by omega))
  have b : D*V*p^2*q^2 ≤ (s*V-u*w)*p^3*q^3 + u*w*(p^3+q^3) := by
    have lower : u*w*(p^3*q^3+1) =
        u*w*(p^3+q^3) + w*(p*p+p+1)*(q*q+q+1)*(u*(p-1)*(q-1)) := by
      rw [← id p pp, ← id q qp]
      ring
    have sub : s*V ≤ s*V-u*w+u*w := by omega
    have h := Nat.mul_le_mul_right (p^3*q^3) sub
    have fact := congrArg (fun x : ℕ => x * (V*p^2*q^2)) deficit
    linarith only [h, fact, l, lower, Nat.zero_le (u*w)]
  have c : (p^3+q^3)*a^3 ≤ 2*p^3*q^3 := by
    have h₁ := Nat.mul_le_mul_left (p^3) (Nat.pow_le_pow_left (lb.trans pq.le) 3)
    have h₂ := Nat.mul_le_mul_left (q^3) (Nat.pow_le_pow_left lb 3)
    linarith only [h₁,h₂]
  apply le_of_mul_le_mul_right _ (show 0 < p^2*q^2 by positivity)
  have b' := Nat.mul_le_mul_right (a^3) b
  have c' := Nat.mul_le_mul_left (u*w) c
  linarith only [b',c']

set_option maxHeartbeats 1200000 in
private theorem quick_sound_aux {s u w V a z p q : ℕ} (up : 0 < u) (vp : 0 < V)
    (pp : 1 < p) (pq : p < q) (odd : q%2 = 1) (ap : 0 < a) (lb : a ≤ p) (ub : p < z)
    (low : w*(p*p+p+1)*(q*q+q+1) < V*p*p*q*q)
    (hi : u*(p-1)*(q-1) < s*p*q)
    (ok : quick s u (ceilingBound s u w V a z) p = true) : False := by
  let t := u*(p-1)-s*p
  let D := s*p*q-u*(p-1)*(q-1)
  have small : ceilingBound s u w V a z < t * (1+(s*p-1)%(2*t)) :=
    by unfold quick at ok; simp only [Nat.blt_eq] at ok; exact ok
  have pos : s*p ≤ u*(p-1) := by
    by_contra! h
    have zt : t = 0 := Nat.sub_eq_zero_of_le h.le
    simp [zt] at small
  have dc : D + u*(p-1)*(q-1) = s*p*q := Nat.sub_add_cancel hi.le
  have residual : D + t*(q-1) = s*p := by
    have eq := Nat.sub_add_cancel pos
    change t + s*p = _ at eq
    rw [← eq] at dc
    have q1 : q-1+1 = q := by omega
    linarith only [dc, congrArg (fun x : ℕ => s*p*x) q1]
  have dp : 0 < D := Nat.sub_pos_of_lt hi
  have modBound : 1+(s*p-1)%(2*t) ≤ D := by
    have shift : s*p-1 = D-1+(2*t)*(q/2) := by
      have hr : q-1 = 2*(q/2) := by omega
      rw [hr, ← mul_assoc, mul_comm t 2] at residual
      omega
    rw [shift, Nat.add_mul_mod_self_left]
    have := Nat.mod_le (D-1) (2*t)
    omega
  have H := deficit_small up pp pq lb dc low
  have H' := Nat.mul_le_mul_left t H
  have mx : t*q ≤ u*z := by
    have e := Nat.sub_add_cancel pos
    change t+s*p = _ at e
    have f : t*(q-1)+t = t*q := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have g := Nat.mul_le_mul_left u (show p-1 ≤ z by omega)
    omega
  have h : t*D ≤ ceilingBound s u w V a z := by
    apply (Nat.le_div_iff_mul_le (show 0 < V*a^3 by positivity)).mpr
    let T := (s*V-u*w)*a^3+2*u*w
    have r := Nat.mul_le_mul_left T (Nat.mul_le_mul ub.le mx)
    unfold T at r
    linarith only [H',r]
  exact small.not_ge ((Nat.mul_le_mul_left t modBound).trans h)

private def fastTest (l m h b lo z : ℕ) (p : ℕ) : Bool :=
  let s := 26*h
  let u := 27*b
  quick s u (ceilingBound s u (26*l) (27*m) lo z) p || twoImpossible l m h b p

private theorem fastTest_sound {l m h b p q lo z : ℕ}
    (mp : 0 < m) (bp : 0 < b) (hp : p.Prime) (hq : q.Prime) (odd : q%2 = 1) (lt : p+2 ≤ q)
    (olo : lo%2 = 1) (lb : lo ≤ p) (ub : p < z)
    (low : (l : ℚ)/m * primeRatio p (firstExp p) * primeRatio q 2 < C)
    (hi : C < (h : ℚ)/b * primeLimit p * primeLimit q)
    (check : fastTest l m h b lo z p = true) : False := by
  simp only [fastTest, Bool.or_eq_true] at check
  rcases check with ck | ck
  · have low := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (primeRatio_mono hp.two_le
        (show 2 ≤ firstExp p by unfold firstExp; split <;> omega))
        (by positivity : (0:ℚ) ≤ l/m)) (primeRatio_nonneg hq.two_le)).trans_lt low
    have pp := hp.one_lt
    have qp := hq.one_lt
    have pos : (1 : ℚ) < p := by exact_mod_cast pp
    have pos' : (1 : ℚ) < q := by exact_mod_cast qp
    have B : (0 : ℚ) < b := by exact_mod_cast bp
    have M : (0 : ℚ) < m := by exact_mod_cast mp
    rw [twoFrac hp.two_le, twoFrac hq.two_le, div_mul_div_comm, div_mul_div_comm, C,
      div_lt_div_iff₀ (by positivity) (by norm_num)] at low
    rw [C, primeLimit, primeLimit, div_mul_div_comm, div_mul_div_comm,
      div_lt_div_iff₀ (by norm_num) (by positivity)] at hi
    refine quick_sound_aux (by positivity) (by positivity) pp (by omega) odd
      (by omega) lb ub ?_ ?_ ck
    · rw [mul_comm _ (26 : ℚ)] at low
      simp only [mul_assoc] at low
      simp only [mul_assoc]
      exact_mod_cast low
    · rw [mul_comm _ (26 : ℚ)] at hi
      have a : 27*(b : ℚ)*((p-1 : ℕ) : ℚ)*((q-1 : ℕ) : ℚ) < 26*h*p*q := by
        rw [Nat.cast_sub pp.le, Nat.cast_sub qp.le, Nat.cast_one]
        simpa only [mul_assoc] using hi
      exact_mod_cast a
  · exact twoImpossible_sound mp bp hp hq odd lt low hi ck

/- For two states the limiting ratio, divided by 27/26, is (u-1)/u
   with integral u. The last two primes must then satisfy
      (p-u)(q-u) = u(u-1)-D
   with D positive, odd and very small on most of the remaining interval.
   Check all splits of the right hand side by its certified prime factors. -/
private abbrev PrimeList := List {n : ℕ // n.Prime}

private def splits (g : ℕ → ℕ → Bool) (a b : ℕ) : PrimeList → Bool
  | [] => g a b
  | p :: ps => splits g (a*p.val) b ps && splits g a (b*p.val) ps

private theorem splits_sound {g : ℕ → ℕ → Bool} {a b x y : ℕ} {ps : PrimeList}
    (good : splits g a b ps = true) (h : x*y = (ps.map Subtype.val).prod) :
    g (a*x) (b*y) = true := by
  induction ps generalizing a b x y with
  | nil =>
    simp only [List.map_nil,List.prod_nil] at h
    have hx : x = 1 := Nat.eq_one_of_dvd_one ⟨y,h.symm⟩
    have hy : y = 1 := by simpa [hx] using h
    rw [hx,hy,mul_one,mul_one]
    exact good
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons] at h
    simp only [splits, Bool.and_eq_true] at good
    have dv : r.val ∣ x*y := by rw [h]; exact dvd_mul_right _ _
    rcases r.property.dvd_mul.mp dv with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · rw [mul_assoc] at h
      rw [← mul_assoc]
      exact ih good.1 (Nat.eq_of_mul_eq_mul_left r.property.pos h)
    · rw [mul_left_comm] at h
      rw [← mul_assoc b]
      exact ih good.2 (Nat.eq_of_mul_eq_mul_left r.property.pos h)

private def rejects (u cut : ℕ) (ps : PrimeList) : Bool :=
  splits (fun x y => decide (x < cut ∨ y < x) || composite (u+x) || composite (u+y)) 1 1 ps

private def casesOK (u cut d : ℕ) : List PrimeList → Bool
  | [] => true
  | ps :: rest =>
      decide ((ps.map Subtype.val).prod + d = u*(u-1)) &&
        rejects u cut ps && casesOK u cut (d+2) rest

private theorem casesOK_sound {u cut d D x y : ℕ} {fs : List PrimeList}
    (ok : casesOK u cut d fs = true) (lo : d ≤ D) (hi : D < d+2*fs.length)
    (od : D%2 = d%2) (eq : x*y+D = u*(u-1)) (cx : cut ≤ x) (xy : x ≤ y)
    (px : Nat.Prime (u+x)) (py : Nat.Prime (u+y)) : False := by
  induction fs generalizing d with
  | nil => simp at hi; omega
  | cons p ps ih =>
    simp only [casesOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [List.length_cons] at hi
    by_cases h : d = D
    · have e : x*y = (p.map Subtype.val).prod := by have := ok.1.1; omega
      simp only [rejects] at ok
      have t := splits_sound ok.1.2 e
      simp [composite_false px,composite_false py,not_lt.mpr cx,not_lt.mpr xy] at t
    · exact ih ok.2 (by omega) (by omega) (by omega)

private theorem pr59 : Nat.Prime 59 := by norm_num
private theorem pr107 : Nat.Prime 107 := by norm_num
private theorem pr109 : Nat.Prime 109 := by norm_num
private theorem pr157 : Nat.Prime 157 := by norm_num
private theorem pr181 : Nat.Prime 181 := by norm_num
private theorem pr241 : Nat.Prime 241 := by norm_num
private theorem pr313 : Nat.Prime 313 := by norm_num
private theorem pr367 : Nat.Prime 367 := by norm_num
private theorem pr397 : Nat.Prime 397 := by norm_num
private theorem pr401 : Nat.Prime 401 := by norm_num
private theorem pr433 : Nat.Prime 433 := by norm_num
private theorem pr499 : Nat.Prime 499 := by norm_num
private theorem pr821 : Nat.Prime 821 := by norm_num
private theorem pr877 : Nat.Prime 877 := by norm_num
private theorem pr911 : Nat.Prime 911 := by norm_num
private theorem pr929 : Nat.Prime 929 := by norm_num
private theorem pr1009 : Nat.Prime 1009 := by norm_num
private theorem pr1031 : Nat.Prime 1031 := by norm_num
private theorem pr1249 : Nat.Prime 1249 := by norm_num
private theorem pr1301 : Nat.Prime 1301 := by norm_num
private theorem pr1409 : Nat.Prime 1409 := by norm_num
private theorem pr1789 : Nat.Prime 1789 := by norm_num
private theorem pr1811 : Nat.Prime 1811 := by norm_num
private theorem pr1861 : Nat.Prime 1861 := by norm_num
private theorem pr2131 : Nat.Prime 2131 := by norm_num
private theorem pr2753 : Nat.Prime 2753 := by norm_num
private theorem pr3527 : Nat.Prime 3527 := by norm_num
private theorem pr3623 : Nat.Prime 3623 := by norm_num
private theorem pr4289 : Nat.Prime 4289 := by norm_num
private theorem pr5591 : Nat.Prime 5591 := by norm_num
private theorem pr7151 : Nat.Prime 7151 := by norm_num
private theorem pr9103 : Nat.Prime 9103 := by norm_num
private theorem pr9817 : Nat.Prime 9817 := by norm_num
private theorem pr13249 : Nat.Prime 13249 := by norm_num
private theorem pr14173 : Nat.Prime 14173 := by norm_num
private theorem pr20389 : Nat.Prime 20389 := by norm_num
private theorem pr33637 : Nat.Prime 33637 := by norm_num
private theorem pr40493 : Nat.Prime 40493 := by norm_num
private theorem pr68813 : Nat.Prime 68813 := by norm_num
private theorem pr81013 : Nat.Prime 81013 := by norm_num
private theorem pr85903 : Nat.Prime 85903 := by norm_num
private theorem pr8629 : Nat.Prime 8629 := by norm_num
private theorem pr103549 : Nat.Prime 103549 := certify 2 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨8629,pr8629⟩] (by decide +kernel)
private theorem pr28477 : Nat.Prime 28477 := by norm_num
private theorem pr113909 : Nat.Prime 113909 := certify 2 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨28477,pr28477⟩] (by decide +kernel)
private theorem pr1423 : Nat.Prime 1423 := by norm_num
private theorem pr116687 : Nat.Prime 116687 := certify 5 17 [⟨2,pr2⟩,⟨41,pr41⟩,⟨1423,pr1423⟩] (by decide +kernel)
private theorem pr133813 : Nat.Prime 133813 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨59,pr59⟩] (by decide +kernel)
private theorem pr173 : Nat.Prime 173 := by norm_num
private theorem pr239087 : Nat.Prime 239087 := certify 5 18 [⟨2,pr2⟩,⟨173,pr173⟩,⟨691,pr691⟩] (by decide +kernel)
private theorem pr2971 : Nat.Prime 2971 := by norm_num
private theorem pr243623 : Nat.Prime 243623 := certify 7 18 [⟨2,pr2⟩,⟨41,pr41⟩,⟨2971,pr2971⟩] (by decide +kernel)
private theorem pr2741 : Nat.Prime 2741 := by norm_num
private theorem pr334403 : Nat.Prime 334403 := certify 2 19 [⟨2,pr2⟩,⟨61,pr61⟩,⟨2741,pr2741⟩] (by decide +kernel)
private theorem pr361241 : Nat.Prime 361241 := certify 3 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨821,pr821⟩] (by decide +kernel)
private theorem pr563 : Nat.Prime 563 := by norm_num
private theorem pr480803 : Nat.Prime 480803 := certify 2 19 [⟨2,pr2⟩,⟨7,pr7⟩,⟨61,pr61⟩,⟨563,pr563⟩] (by decide +kernel)
private theorem pr4373 : Nat.Prime 4373 := by norm_num
private theorem pr638459 : Nat.Prime 638459 := certify 2 20 [⟨2,pr2⟩,⟨73,pr73⟩,⟨4373,pr4373⟩] (by decide +kernel)
private theorem pr941 : Nat.Prime 941 := by norm_num
private theorem pr705751 : Nat.Prime 705751 := certify 6 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨941,pr941⟩] (by decide +kernel)
private theorem pr26777 : Nat.Prime 26777 := by norm_num
private theorem pr963973 : Nat.Prime 963973 := certify 5 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨26777,pr26777⟩] (by decide +kernel)
private theorem pr314497 : Nat.Prime 314497 := certify 15 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩] (by decide +kernel)
private theorem pr1257989 : Nat.Prime 1257989 := certify 2 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨314497,pr314497⟩] (by decide +kernel)
private theorem pr3881 : Nat.Prime 3881 := by norm_num
private theorem pr124193 : Nat.Prime 124193 := certify 3 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3881,pr3881⟩] (by decide +kernel)
private theorem pr1490317 : Nat.Prime 1490317 := certify 5 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨124193,pr124193⟩] (by decide +kernel)
private theorem pr2909 : Nat.Prime 2909 := by norm_num
private theorem pr1553407 : Nat.Prime 1553407 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨89,pr89⟩,⟨2909,pr2909⟩] (by decide +kernel)
private theorem pr24917 : Nat.Prime 24917 := by norm_num
private theorem pr1843859 : Nat.Prime 1843859 := certify 2 21 [⟨2,pr2⟩,⟨37,pr37⟩,⟨24917,pr24917⟩] (by decide +kernel)
private theorem pr1887341 : Nat.Prime 1887341 := certify 2 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨17,pr17⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr2049419 : Nat.Prime 2049419 := certify 2 21 [⟨2,pr2⟩,⟨7,pr7⟩,⟨17,pr17⟩,⟨79,pr79⟩,⟨109,pr109⟩] (by decide +kernel)
private theorem pr2039 : Nat.Prime 2039 := by norm_num
private theorem pr2067547 : Nat.Prime 2067547 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨2039,pr2039⟩] (by decide +kernel)
private theorem pr2084609 : Nat.Prime 2084609 := certify 3 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨17,pr17⟩,⟨479,pr479⟩] (by decide +kernel)
private theorem pr8291 : Nat.Prime 8291 := by norm_num
private theorem pr2653121 : Nat.Prime 2653121 := certify 3 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨8291,pr8291⟩] (by decide +kernel)
private theorem pr66361 : Nat.Prime 66361 := by norm_num
private theorem pr3450773 : Nat.Prime 3450773 := certify 2 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨13,pr13⟩,⟨66361,pr66361⟩] (by decide +kernel)
private theorem pr569 : Nat.Prime 569 := by norm_num
private theorem pr11897791 : Nat.Prime 11897791 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨41,pr41⟩,⟨569,pr569⟩] (by decide +kernel)
private theorem pr1061 : Nat.Prime 1061 := by norm_num
private theorem pr12383993 : Nat.Prime 12383993 := certify 3 24 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨1061,pr1061⟩,⟨1459,pr1459⟩] (by decide +kernel)
private theorem pr643 : Nat.Prime 643 := by norm_num
private theorem pr14709269 : Nat.Prime 14709269 := certify 14 24 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨43,pr43⟩,⟨643,pr643⟩] (by decide +kernel)
private theorem pr16057 : Nat.Prime 16057 := by norm_num
private theorem pr22544029 : Nat.Prime 22544029 := certify 10 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨16057,pr16057⟩] (by decide +kernel)
private theorem pr17987 : Nat.Prime 17987 := by norm_num
private theorem pr24102581 : Nat.Prime 24102581 := certify 3 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨67,pr67⟩,⟨17987,pr17987⟩] (by decide +kernel)
private theorem pr98801 : Nat.Prime 98801 := by norm_num
private theorem pr6520867 : Nat.Prime 6520867 := certify 11 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨98801,pr98801⟩] (by decide +kernel)
private theorem pr26083469 : Nat.Prime 26083469 := certify 2 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨6520867,pr6520867⟩] (by decide +kernel)
private theorem pr2593 : Nat.Prime 2593 := by norm_num
private theorem pr42426667 : Nat.Prime 42426667 := certify 5 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨101,pr101⟩,⟨2593,pr2593⟩] (by decide +kernel)
private theorem pr101593663 : Nat.Prime 101593663 := certify 5 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨73,pr73⟩,⟨163,pr163⟩,⟨1423,pr1423⟩] (by decide +kernel)
private theorem pr30469 : Nat.Prime 30469 := by norm_num
private theorem pr1218761 : Nat.Prime 1218761 := certify 6 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨30469,pr30469⟩] (by decide +kernel)
private theorem pr156001409 : Nat.Prime 156001409 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨1218761,pr1218761⟩] (by decide +kernel)
private theorem pr5903 : Nat.Prime 5903 := by norm_num
private theorem pr189132121 : Nat.Prime 189132121 := certify 7 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨89,pr89⟩,⟨5903,pr5903⟩] (by decide +kernel)
private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr2347 : Nat.Prime 2347 := by norm_num
private theorem pr289901441 : Nat.Prime 289901441 := certify 3 29 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨193,pr193⟩,⟨2347,pr2347⟩] (by decide +kernel)
private theorem pr827 : Nat.Prime 827 := by norm_num
private theorem pr367189 : Nat.Prime 367189 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨37,pr37⟩,⟨827,pr827⟩] (by decide +kernel)
private theorem pr364985867 : Nat.Prime 364985867 := certify 2 29 [⟨2,pr2⟩,⟨7,pr7⟩,⟨71,pr71⟩,⟨367189,pr367189⟩] (by decide +kernel)
private theorem pr12049 : Nat.Prime 12049 := by norm_num
private theorem pr618451073 : Nat.Prime 618451073 := certify 3 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨401,pr401⟩,⟨12049,pr12049⟩] (by decide +kernel)
private theorem pr882624289 : Nat.Prime 882624289 := certify 17 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨71,pr71⟩,⟨1423,pr1423⟩] (by decide +kernel)
private theorem pr3559 : Nat.Prime 3559 := by norm_num
private theorem pr233 : Nat.Prime 233 := by norm_num
private theorem pr173819 : Nat.Prime 173819 := certify 2 18 [⟨2,pr2⟩,⟨233,pr233⟩,⟨373,pr373⟩] (by decide +kernel)
private theorem pr1237243643 : Nat.Prime 1237243643 := certify 2 31 [⟨2,pr2⟩,⟨3559,pr3559⟩,⟨173819,pr173819⟩] (by decide +kernel)
private theorem pr6577 : Nat.Prime 6577 := by norm_num
private theorem pr1274188519 : Nat.Prime 1274188519 := certify 6 31 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨47,pr47⟩,⟨229,pr229⟩,⟨6577,pr6577⟩] (by decide +kernel)
private theorem pr2251 : Nat.Prime 2251 := by norm_num
private theorem pr41579 : Nat.Prime 41579 := by norm_num
private theorem pr1871886581 : Nat.Prime 1871886581 := certify 3 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨2251,pr2251⟩,⟨41579,pr41579⟩] (by decide +kernel)
private theorem pr34171 : Nat.Prime 34171 := by norm_num
private theorem pr2050261 : Nat.Prime 2050261 := certify 2 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨34171,pr34171⟩] (by decide +kernel)
private theorem pr2173276661 : Nat.Prime 2173276661 := certify 3 32 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨53,pr53⟩,⟨2050261,pr2050261⟩] (by decide +kernel)
private theorem pr1021 : Nat.Prime 1021 := by norm_num
private theorem pr171529 : Nat.Prime 171529 := certify 11 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨1021,pr1021⟩] (by decide +kernel)
private theorem pr2674823227 : Nat.Prime 2674823227 := certify 5 32 [⟨2,pr2⟩,⟨3,pr3⟩,⟨23,pr23⟩,⟨113,pr113⟩,⟨171529,pr171529⟩] (by decide +kernel)
private theorem pr26339 : Nat.Prime 26339 := by norm_num
private theorem pr526781 : Nat.Prime 526781 := certify 3 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨26339,pr26339⟩] (by decide +kernel)
private theorem pr682708177 : Nat.Prime 682708177 := certify 5 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨526781,pr526781⟩] (by decide +kernel)
private theorem pr4096249063 : Nat.Prime 4096249063 := certify 3 32 [⟨2,pr2⟩,⟨3,pr3⟩,⟨682708177,pr682708177⟩] (by decide +kernel)
private theorem pr1051 : Nat.Prime 1051 := by norm_num
private theorem pr7062721 : Nat.Prime 7062721 := certify 11 23 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨1051,pr1051⟩] (by decide +kernel)
private theorem pr9958436611 : Nat.Prime 9958436611 := certify 7 34 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨47,pr47⟩,⟨7062721,pr7062721⟩] (by decide +kernel)
private theorem pr83 : Nat.Prime 83 := by norm_num
private theorem pr7687 : Nat.Prime 7687 := by norm_num
private theorem pr16588547 : Nat.Prime 16588547 := certify 2 24 [⟨2,pr2⟩,⟨13,pr13⟩,⟨83,pr83⟩,⟨7687,pr7687⟩] (by decide +kernel)
private theorem pr132708377 : Nat.Prime 132708377 := certify 3 27 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨16588547,pr16588547⟩] (by decide +kernel)
private theorem pr11147503669 : Nat.Prime 11147503669 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨132708377,pr132708377⟩] (by decide +kernel)
private theorem pr307 : Nat.Prime 307 := by norm_num
private theorem pr2305275281 : Nat.Prime 2305275281 := certify 3 32 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨23,pr23⟩,⟨53,pr53⟩,⟨307,pr307⟩] (by decide +kernel)
private theorem pr18442202249 : Nat.Prime 18442202249 := certify 3 35 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2305275281,pr2305275281⟩] (by decide +kernel)
private theorem pr1327 : Nat.Prime 1327 := by norm_num
private theorem pr124739 : Nat.Prime 124739 := certify 2 17 [⟨2,pr2⟩,⟨47,pr47⟩,⟨1327,pr1327⟩] (by decide +kernel)
private theorem pr18517754029 : Nat.Prime 18517754029 := certify 6 35 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨89,pr89⟩,⟨139,pr139⟩,⟨124739,pr124739⟩] (by decide +kernel)
private theorem pr1321 : Nat.Prime 1321 := by norm_num
private theorem pr1363273 : Nat.Prime 1363273 := certify 5 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨1321,pr1321⟩] (by decide +kernel)
private theorem pr19483897717 : Nat.Prime 19483897717 := certify 5 35 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨397,pr397⟩,⟨1363273,pr1363273⟩] (by decide +kernel)
private theorem pr1741 : Nat.Prime 1741 := by norm_num
private theorem pr10305936551 : Nat.Prime 10305936551 := certify 7 34 [⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨1301,pr1301⟩,⟨1741,pr1741⟩] (by decide +kernel)
private theorem pr20611873103 : Nat.Prime 20611873103 := certify 5 35 [⟨2,pr2⟩,⟨10305936551,pr10305936551⟩] (by decide +kernel)
private theorem pr6899 : Nat.Prime 6899 := by norm_num
private theorem pr5167 : Nat.Prime 5167 := by norm_num
private theorem pr186013 : Nat.Prime 186013 := certify 5 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5167,pr5167⟩] (by decide +kernel)
private theorem pr248960915279 : Nat.Prime 248960915279 := certify 13 38 [⟨2,pr2⟩,⟨97,pr97⟩,⟨6899,pr6899⟩,⟨186013,pr186013⟩] (by decide +kernel)
private theorem pr23887 : Nat.Prime 23887 := by norm_num
private theorem pr25028703053 : Nat.Prime 25028703053 := certify 2 35 [⟨2,pr2⟩,⟨2,pr2⟩,⟨41,pr41⟩,⟨23887,pr23887⟩,⟨6389,pr6389⟩] (by decide +kernel)
private theorem pr350401842743 : Nat.Prime 350401842743 := certify 5 39 [⟨2,pr2⟩,⟨7,pr7⟩,⟨25028703053,pr25028703053⟩] (by decide +kernel)
private theorem pr137 : Nat.Prime 137 := by norm_num
private theorem pr607 : Nat.Prime 607 := by norm_num
private theorem pr166319 : Nat.Prime 166319 := certify 23 18 [⟨2,pr2⟩,⟨137,pr137⟩,⟨607,pr607⟩] (by decide +kernel)
private theorem pr187111 : Nat.Prime 187111 := certify 7 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩] (by decide +kernel)
private theorem pr560162059363 : Nat.Prime 560162059363 := certify 3 40 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨166319,pr166319⟩,⟨187111,pr187111⟩] (by decide +kernel)
private theorem pr2240648237453 : Nat.Prime 2240648237453 := certify 2 42 [⟨2,pr2⟩,⟨2,pr2⟩,⟨560162059363,pr560162059363⟩] (by decide +kernel)
private theorem pr3457 : Nat.Prime 3457 := by norm_num
private theorem pr3761 : Nat.Prime 3761 := by norm_num
private theorem pr2240648237519 : Nat.Prime 2240648237519 := certify 19 42 [⟨2,pr2⟩,⟨199,pr199⟩,⟨433,pr433⟩,⟨3457,pr3457⟩,⟨3761,pr3761⟩] (by decide +kernel)
private def tab1496880 : List PrimeList :=
  [[⟨2240648237519,pr2240648237519⟩],
   [⟨3,pr3⟩,⟨17,pr17⟩,⟨68813,pr68813⟩,⟨638459,pr638459⟩],
   [⟨5,pr5⟩,⟨101,pr101⟩,⟨3527,pr3527⟩,⟨1257989,pr1257989⟩],
   [⟨7,pr7⟩,⟨877,pr877⟩,⟨364985867,pr364985867⟩],
   [⟨3,pr3⟩,⟨3,pr3⟩,⟨248960915279,pr248960915279⟩],
   [⟨11,pr11⟩,⟨11,pr11⟩,⟨18517754029,pr18517754029⟩],
   [⟨85903,pr85903⟩,⟨26083469,pr26083469⟩],
   [⟨3,pr3⟩,⟨5,pr5⟩,⟨81013,pr81013⟩,⟨1843859,pr1843859⟩],
   [⟨13,pr13⟩,⟨7151,pr7151⟩,⟨24102581,pr24102581⟩],
   [⟨23,pr23⟩,⟨37,pr37⟩,⟨179,pr179⟩,⟨14709269,pr14709269⟩],
   [⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨133813,pr133813⟩,⟨113909,pr113909⟩],
   [⟨1249,pr1249⟩,⟨1861,pr1861⟩,⟨963973,pr963973⟩],
   [⟨5,pr5⟩,⟨19,pr19⟩,⟨821,pr821⟩,⟨1409,pr1409⟩,⟨20389,pr20389⟩],
   [⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨31,pr31⟩,⟨1009,pr1009⟩,⟨2653121,pr2653121⟩],
   [⟨1031,pr1031⟩,⟨2173276661,pr2173276661⟩],
   [⟨59,pr59⟩,⟨131,pr131⟩,⟨289901441,pr289901441⟩],
   [⟨3,pr3⟩,⟨11,pr11⟩,⟨359,pr359⟩,⟨189132121,pr189132121⟩],
   [⟨5,pr5⟩,⟨7,pr7⟩,⟨47,pr47⟩,⟨5591,pr5591⟩,⟨243623,pr243623⟩],
   [⟨17,pr17⟩,⟨29,pr29⟩,⟨367,pr367⟩,⟨12383993,pr12383993⟩],
   [⟨3,pr3⟩,⟨361241,pr361241⟩,⟨2067547,pr2067547⟩],
   [⟨3623,pr3623⟩,⟨618451073,pr618451073⟩],
   [⟨13,pr13⟩,⟨89,pr89⟩,⟨929,pr929⟩,⟨2084609,pr2084609⟩],
   [⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨9958436611,pr9958436611⟩],
   [⟨1811,pr1811⟩,⟨1237243643,pr1237243643⟩],
   [⟨7,pr7⟩,⟨313,pr313⟩,⟨499,pr499⟩,⟨2049419,pr2049419⟩],
   [⟨3,pr3⟩,⟨67,pr67⟩,⟨11147503669,pr11147503669⟩],
   [⟨53,pr53⟩,⟨271,pr271⟩,⟨156001409,pr156001409⟩],
   [⟨5,pr5⟩,⟨11,pr11⟩,⟨401,pr401⟩,⟨101593663,pr101593663⟩],
   [⟨3,pr3⟩,⟨480803,pr480803⟩,⟨1553407,pr1553407⟩],
   [⟨547,pr547⟩,⟨4096249063,pr4096249063⟩],
   [⟨61,pr61⟩,⟨1301,pr1301⟩,⟨2131,pr2131⟩,⟨13249,pr13249⟩],
   [⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨1871886581,pr1871886581⟩],
   [⟨5,pr5⟩,⟨23,pr23⟩,⟨19483897717,pr19483897717⟩],
   [⟨2240648237453,pr2240648237453⟩]]

set_option maxHeartbeats 3000000 in
private theorem table1496880 : casesOK 1496880 224532 1 tab1496880 = true := by decide +kernel

private def tab591948 : List PrimeList :=
  [[⟨5,pr5⟩,⟨151,pr151⟩,⟨241,pr241⟩,⟨449,pr449⟩,⟨4289,pr4289⟩],
   [⟨3,pr3⟩,⟨2753,pr2753⟩,⟨42426667,pr42426667⟩],
   [⟨17,pr17⟩,⟨20611873103,pr20611873103⟩],
   [⟨7,pr7⟩,⟨691,pr691⟩,⟨1789,pr1789⟩,⟨40493,pr40493⟩],
   [⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨157,pr157⟩,⟨22544029,pr22544029⟩],
   [⟨5,pr5⟩,⟨109,pr109⟩,⟨911,pr911⟩,⟨705751,pr705751⟩],
   [⟨350401842743,pr350401842743⟩],
   [⟨3,pr3⟩,⟨9817,pr9817⟩,⟨11897791,pr11897791⟩],
   [⟨13,pr13⟩,⟨73,pr73⟩,⟨107,pr107⟩,⟨3450773,pr3450773⟩],
   [⟨131,pr131⟩,⟨2674823227,pr2674823227⟩],
   [⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨14173,pr14173⟩,⟨33637,pr33637⟩],
   [⟨397,pr397⟩,⟨882624289,pr882624289⟩],
   [⟨19,pr19⟩,⟨18442202249,pr18442202249⟩],
   [⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨197,pr197⟩,⟨197,pr197⟩,⟨334403,pr334403⟩],
   [⟨29,pr29⟩,⟨116687,pr116687⟩,⟨103549,pr103549⟩],
   [⟨5,pr5⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨1274188519,pr1274188519⟩],
   [⟨3,pr3⟩,⟨181,pr181⟩,⟨433,pr433⟩,⟨1490317,pr1490317⟩],
   [⟨7,pr7⟩,⟨23,pr23⟩,⟨9103,pr9103⟩,⟨239087,pr239087⟩],
   [⟨31,pr31⟩,⟨53,pr53⟩,⟨113,pr113⟩,⟨1887341,pr1887341⟩]]

set_option maxHeartbeats 3000000 in
private theorem table591948 : casesOK 591948 88792 1 tab591948 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem close_interval {u cut a z p q V w : ℕ} {fs : List PrimeList}
    (checked : casesOK u cut 1 fs = true) (hh : 2 ≤ u)
    (even : u % 2 = 0) (lowCut : u+cut ≤ a) (pos : 0 < cut) (vp : 0 < V)
    (bound : ceilingBound (u-1) u w V a z < cut * (1+2*fs.length))
    (prime : p.Prime) (next : q.Prime) (po : p%2 = 1) (qo : q%2 = 1)
    (pq : p < q) (lo : a ≤ p) (hi : p < z)
    (low : w*(p*p+p+1)*(q*q+q+1) < V*p*p*q*q)
    (high : u*(p-1)*(q-1) < (u-1)*p*q) : False := by
  let x := p-u
  let y := q-u
  let D := (u-1)*p*q-u*(p-1)*(q-1)
  have xp : u+x = p := by unfold x; omega
  have yq : u+y = q := by unfold y; omega
  have dx : cut ≤ x := by unfold x; omega
  have Dp : 0 < D := Nat.sub_pos_of_lt high
  have d : D + u*(p-1)*(q-1) = (u-1)*p*q := Nat.sub_add_cancel high.le
  have eq : x*y + D = u*(u-1) := by
    have uu : u-1+1 = u := by omega
    have pp : p-1+1 = p := by omega
    have qq : q-1+1 = q := by omega
    have sub : u*(p-1)*(q-1) + u*(p+q) = u*p*q+u := by
      linarith only [congrArg (fun v => u*v*(q-1)) pp, congrArg (fun v => u*p*v) qq,
        congrArg (fun v => u*v) qq]
    have d' : D + p*q + u = u*(p+q) := by
      linarith only [d,sub,congrArg (fun v => v*p*q) uu]
    rw [← xp, ← yq] at d'
    linarith only [d',congrArg (fun v => u*v) uu]
  have sm := deficit_small (by omega : 0 < u) prime.one_lt pq lo d low
  have t : x*q ≤ u*z := by
    rw [← yq, mul_add]
    have hz : x < z-u := by omega
    have h₁ := Nat.mul_le_mul_left u (show x + (u-1) ≤ z by omega)
    linarith only [eq,h₁,Dp]
  have h : x*D ≤ ceilingBound (u-1) u w V a z := by
    apply (Nat.le_div_iff_mul_le (show 0 < V*a^3 by exact Nat.mul_pos vp (pow_pos (by omega) 3))).mpr
    let T := ((u-1)*V-u*w)*a^3+2*u*w
    have r := Nat.mul_le_mul_left T (Nat.mul_le_mul hi.le t)
    unfold T at r
    linarith only [r,Nat.mul_le_mul_left x sm]
  have hiD : D < 1+2*fs.length := by
    by_contra! gt
    exact (h.trans_lt bound).not_ge (Nat.mul_le_mul dx gt)
  apply casesOK_sound checked (D := D) Dp hiD _ eq dx (by omega) (xp.symm ▸ prime) (yq.symm ▸ next)
  have ox : x%2 = 1 := by omega
  have oy : y%2 = 1 := by omega
  have tt := congrArg (fun z => z%2) eq
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod u,ox,oy,even] at tt
  omega

private def special (u cut l m h b lo z : ℕ) (fs : List PrimeList) : Bool :=
  decide (2 ≤ u ∧ u%2 = 0 ∧ 0 < cut ∧ u+cut ≤ lo ∧ 26*h*u = 27*b*(u-1) ∧
    ceilingBound (u-1) u (26*l) (27*m) lo z < cut * (1+2*fs.length))

private def mainScan (l m h b k lo n : ℕ) : Bool :=
  if n ≤ 8192 then scan (fastTest l m h b lo (lo+2*n)) k lo n
  else special 1496880 224532 l m h b lo (lo+2*n) tab1496880 ||
       special 591948 88792 l m h b lo (lo+2*n) tab591948

private theorem special_sound {l m h b p q lo z u cut : ℕ} {fs : List PrimeList}
    (mp : 0 < m) (bp : 0 < b) (hp : p.Prime) (hq : q.Prime) (odd : q%2 = 1) (lt : p+2 ≤ q)
    (po : p%2 = 1) (lb : lo ≤ p) (ub : p < z)
    (low : (l : ℚ)/m * primeRatio p (firstExp p) * primeRatio q 2 < C)
    (hi : C < (h : ℚ)/b * primeLimit p * primeLimit q)
    (cert : casesOK u cut 1 fs = true) (check : special u cut l m h b lo z fs = true) : False := by
  simp only [special,decide_eq_true_eq] at check
  obtain ⟨hu,eu,pc,lc,scale,bound⟩ := check
  have low := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (primeRatio_mono hp.two_le
      (show 2 ≤ firstExp p by unfold firstExp; split <;> omega))
      (by positivity : (0:ℚ) ≤ l/m)) (primeRatio_nonneg hq.two_le)).trans_lt low
  have pp := hp.one_lt
  have qp := hq.one_lt
  have pos : (1 : ℚ) < p := by exact_mod_cast pp
  have pos' : (1 : ℚ) < q := by exact_mod_cast qp
  have B : (0 : ℚ) < b := by exact_mod_cast bp
  have M : (0 : ℚ) < m := by exact_mod_cast mp
  rw [twoFrac hp.two_le, twoFrac hq.two_le, div_mul_div_comm, div_mul_div_comm, C,
    div_lt_div_iff₀ (by positivity) (by norm_num)] at low
  rw [C, primeLimit, primeLimit, div_mul_div_comm, div_mul_div_comm,
    div_lt_div_iff₀ (by norm_num) (by positivity)] at hi
  refine close_interval cert hu eu lc pc (by positivity) bound hp hq po odd (by omega) lb ub ?_ ?_
  · rw [mul_comm _ (26 : ℚ)] at low
    simp only [mul_assoc] at low
    simp only [mul_assoc]
    exact_mod_cast low
  · rw [mul_comm _ (26 : ℚ)] at hi
    have a : 27*(b : ℚ)*((p-1 : ℕ) : ℚ)*((q-1 : ℕ) : ℚ) < 26*h*p*q := by
      rw [Nat.cast_sub pp.le, Nat.cast_sub qp.le, Nat.cast_one]
      simpa only [mul_assoc] using hi
    have a' : 27*b*(p-1)*(q-1) < 26*h*p*q := by exact_mod_cast a
    have s := Nat.mul_lt_mul_of_pos_right a' (by omega : 0 < u)
    have r := congrArg (fun x : ℕ => x*p*q) scale
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 27*b by omega)
    linarith only [s,r]

private theorem mainScan_sound {l m h b p q lo n k : ℕ}
    (mp : 0 < m) (bp : 0 < b) (hp : p.Prime) (hq : q.Prime) (odd : q%2 = 1) (lt : p+2 ≤ q)
    (olo : lo%2 = 1) (po : p%2 = 1) (lb : lo ≤ p) (ub : p < lo+2*n)
    (low : (l : ℚ)/m * primeRatio p (firstExp p) * primeRatio q 2 < C)
    (hi : C < (h : ℚ)/b * primeLimit p * primeLimit q)
    (check : mainScan l m h b k lo n = true) : False := by
  unfold mainScan at check
  split at check
  · exact fastTest_sound mp bp hp hq odd lt olo lb ub low hi
      (scan_sound check hp lb ub (po.trans olo.symm))
  · rw [Bool.or_eq_true] at check
    rcases check with c | c
    · exact special_sound mp bp hp hq odd lt po lb ub low hi table1496880 c
    · exact special_sound mp bp hp hq odd lt po lb ub low hi table591948 c

private theorem last_two {rs : List Row} {lo skip k n : ℕ} (len : rs.length = 3)
    (odd : lo%2 = 1) (ok : mainScan (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den k lo n = true)
    (later : Closed skip rs (lo+2*n)) : Closed skip rs lo := by
  intro f ps m
  have sz : ps.length = 2 := by have := m.length; omega
  obtain _ | ⟨p, ps⟩ := ps
  · simp at sz
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 by simpa using sz)
  obtain ⟨pp, po, _, lb, pe, _⟩ := m.remain p (by simp)
  obtain ⟨qp, qo, _, _, qe, _⟩ := m.remain q (by simp)
  have lt := (List.pairwise_cons.mp m.sorted).1 q (by simp)
  by_cases h : p < lo+2*n
  · obtain ⟨mp, ml⟩ := boundsFrac_sound m.rows false
    obtain ⟨bp, bh⟩ := boundsFrac_sound m.rows true
    refine mainScan_sound mp bp pp qp qo (by omega) odd po lb h ?_ ?_ ok
    · change (boundsFrac false rs).val * primeRatio p (firstExp p) * primeRatio q 2 < C
      rw [ml]
      have gp : firstExp p ≤ f p := pe
      have gq : 2 ≤ f q := by unfold firstExp at qe; split at qe <;> omega
      have low := mul_le_mul (lower_le m.rows) (primeRatio_mono pp.two_le gp)
        (primeRatio_nonneg pp.two_le) (knownNN m.rows)
      exact (mul_le_mul low (primeRatio_mono qp.two_le gq) (primeRatio_nonneg qp.two_le)
        (mul_nonneg (knownNN m.rows) (primeRatio_nonneg pp.two_le))).trans_lt
          (by simpa [tailRatio, mul_assoc] using m.value)
    · change C < (boundsFrac true rs).val * primeLimit p * primeLimit q
      rw [bh]
      have hi : C < upper rs * primeLimit p * primeRatio q (f q) := by
        simpa [tailRatio, mul_assoc] using withFirst m
      exact hi.trans_le (mul_le_mul_of_nonneg_left (primeRatio_lt_limit qp.two_le).le
        (mul_nonneg ((knownNN m.rows).trans (known_le_upper m.rows)) (primeLimit_nonneg pp.two_le)))
  apply later f [p,q]
  refine ⟨m.rows, ?_, m.sorted, m.length, m.value, m.support⟩
  intro a ha
  obtain ⟨ap, ao, na, _, ae, av⟩ := m.remain a ha
  simp at ha
  exact ⟨ap, ao, na, by omega, ae, av⟩

private def rise (rs : List Row) : ℕ :=
  let a := boundsFrac false rs
  (26*a.num-1)/(27*a.den-26*a.num) + 1

private inductive Tree where
  | ban (i j : ℕ)
  | single
  | sweep (k n : ℕ) (later : Tree)
  | high
  | low
  | exp (index : ℕ) (same higher : Tree)
  | prime (len : ℕ) (hit miss : Tree)
  | raise (len : ℕ) (later : Tree)
  | assume (index : ℕ)

private abbrev State := List Row × ℕ

private def check (skip : ℕ) (hyp : List State) : Tree → List Row → ℕ → Bool
  | .ban i j, rs, _ =>
      if hi : i < rs.length then
        if hj : j < banned.length then
          let r := rs[i]
          decide (r.fixed = true ∧ geom r.prime r.exp % banned[j].val = 0)
        else false
      else false
  | .single, rs, p =>
      let l := boundsFrac false rs
      let h := boundsFrac true rs
      decide (rs.length = 4) && oneImpossible l.num l.den h.num h.den p
  | .sweep k n later, rs, p =>
      let l := boundsFrac false rs
      let h := boundsFrac true rs
      decide (rs.length = 3 ∧ p%2 = 1) &&
        mainScan l.num l.den h.num h.den k p n &&
        check skip hyp later rs (p+2*n)
  | .high, rs, _ => decide (27 * (boundsFrac false rs).den < 26 * (boundsFrac false rs).num)
  | .low, rs, p =>
      let b := (boundsFrac true rs).mul (tailFrac p (5-rs.length))
      decide (2 ≤ p ∧ p % 2 = 1 ∧ (rs.length < 5 ∨ rs.any (fun r => !r.fixed) = true) ∧ 26*b.num < 27*b.den)
  | .exp i same higher, rs, p =>
      if h : i < rs.length then
        let r := rs[i]
        decide (r.fixed = false ∧ r.exp % 2 = 0) &&
        check skip hyp same (rs.take i ++ {r with fixed := true} :: rs.drop (i+1)) p &&
        check skip hyp higher (rs.take i ++ {r with exp := r.exp+2} :: rs.drop (i+1)) p
      else false
  | .prime len hit miss, rs, p =>
      let next := afterGap (p+1) len
      checkOddGap (firstOdd (p+1)) len && check skip hyp hit (rs ++ [⟨p,firstExp p,false⟩]) next &&
        check skip hyp miss rs next
  | .raise len later, rs, _ =>
      let cutoff := rise rs
      let next := afterGap cutoff len
      let b := (boundsFrac false rs).mul (limitFrac cutoff)
      decide (2 ≤ cutoff ∧ 27*b.den < 26*b.num) &&
      checkOddGap (firstOdd cutoff) len && check skip hyp later rs next
  | .assume i, rs, p => decide (hyp[i]? = some (rs,p))

private theorem check_sound {skip : ℕ} {hyp : List State} (assumptions : ∀ s ∈ hyp, Closed skip s.1 s.2)
    {tree : Tree} {rs : List Row} {p : ℕ} (verified : check skip hyp tree rs p = true) :
    Closed skip rs p := by
  induction tree generalizing rs p with
  | ban i j =>
    simp only [check] at verified
    split at verified
    next hi =>
      split at verified
      next hj =>
        intro f ps m
        obtain ⟨_, _, he, _, valid⟩ := m.rows _ (List.getElem_mem hi)
        obtain ⟨fix, dv⟩ : rs[i].fixed = true ∧ geom rs[i].prime rs[i].exp % banned[j].val = 0 :=
          of_decide_eq_true verified
        have h := valid _ banned[j].property
        rw [he fix] at h
        exact h (Nat.dvd_of_mod_eq_zero dv)
      next => simp at verified
    next => simp at verified
  | single =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at verified
    exact last_one verified.1 verified.2
  | sweep k n later ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨len, odd⟩, ok⟩, rest⟩ := verified
    exact last_two len odd ok (ih rest)
  | high =>
    intro f ps m
    obtain ⟨pos, val⟩ := boundsFrac_sound m.rows false
    have h := Fraction.more pos (of_decide_eq_true verified)
    rw [val] at h
    exact close_over h f ps m
  | low =>
    intro f ps m
    let b := (boundsFrac true rs).mul (tailFrac p (5-rs.length))
    obtain ⟨hl, ho, free, h⟩ : 2 ≤ p ∧ p % 2 = 1 ∧ (rs.length < 5 ∨ rs.any (fun r => !r.fixed) = true) ∧ 26*b.num < 27*b.den :=
      of_decide_eq_true verified
    obtain ⟨pos1, val1⟩ := boundsFrac_sound m.rows true
    obtain ⟨pos2, val2⟩ := tailFrac_sound hl (5-rs.length)
    have h1 := Fraction.less (Nat.mul_pos pos1 pos2) h
    rw [Fraction.val_mul, val1, val2] at h1
    exact close_under hl ho free h1 f ps m
  | exp i same higher ihs ihh =>
    simp only [check] at verified
    split at verified
    next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at verified
      obtain ⟨⟨⟨fix, even⟩, hs⟩, hh⟩ := verified
      have shape : rs.take i ++ rs[i] :: rs.drop (i+1) = rs := by
        have hd : rs.drop i = rs[i] :: rs.drop (i+1) := List.drop_eq_getElem_cons h
        rw [← hd, List.take_append_drop]
      have splitResult := split_exp (rs := rs.take i) (ts := rs.drop (i+1)) even
        (ihs hs) (ihh (by simpa [fix] using hh))
      have row : ({ prime := rs[i].prime, exp := rs[i].exp, fixed := false } : Row) = rs[i] := by
        cases hr : rs[i]
        simp [hr] at fix
        simp [fix]
      rw [row, shape] at splitResult
      exact splitResult
    next _ => simp at verified
  | prime len hit miss ihh ihm =>
    simp only [check, Bool.and_eq_true] at verified
    exact split_prime verified.1.1 (ihh verified.1.2) (ihm verified.2)
  | raise len later ih =>
    let cutoff := rise rs
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨hc, hb⟩, hg⟩, ht⟩ := verified
    intro f ps m
    obtain ⟨pos, val⟩ := boundsFrac_sound m.rows false
    have h := Fraction.more (Nat.mul_pos pos (limitFrac_pos hc)) hb
    rw [Fraction.val_mul, val, limitFrac_val hc] at h
    change C < lower rs * primeLimit cutoff at h
    have eq : primeLimit cutoff = 1 + (((cutoff-1 : ℕ) : ℚ)⁻¹) := by
      have hc' : (2 : ℚ) ≤ cutoff := by exact_mod_cast hc
      unfold primeLimit
      rw [Nat.cast_sub (by omega : 1 ≤ cutoff)]
      field_simp [show (cutoff : ℚ)-1 ≠ 0 by linarith]
      ring
    rw [eq] at h
    exact raise_floor hc h hg (ih ht) f ps m
  | assume i =>
    exact assumptions _ (List.mem_of_getElem? (of_decide_eq_true verified))


/- Compact postfix notation for the branching certificates. The stack
   always contains ordinary Trees. Bits are consumed least significant
   first. The codes 00 and 01 mean low and exponent split. The remaining
   three-bit codes are 010/110 for raise/prime, 011 for forbidden factors, and 111 for a sweep
   or special node. Gap lengths below 7 take three bits.
   No property of the decoder is needed in the proof. -/
private def topTree (s : List Tree) := s.headD Tree.low

private def decodeStep (v : ℕ) (s : List Tree) : ℕ × List Tree :=
  let x := topTree s
  let y := topTree s.tail
  let a := (Nat.div v 8)
  bif Nat.beq (Nat.mod v 4) 0 then ((Nat.div v 4), .low :: s)
  else bif Nat.beq (Nat.mod v 4) 1 then ((Nat.div v 32), .exp ((Nat.mod (Nat.div v 4) 8)) x y :: s.tail.tail)
  else bif Nat.beq (Nat.mod v 4) 2 then
    let n := bif Nat.blt (Nat.mod a 8) 7 then (Nat.mod a 8) else (Nat.mod (Nat.div a 8) 128)
    let rest := bif Nat.blt (Nat.mod a 8) 7 then (Nat.div a 8) else (Nat.div a 1024)
    bif Nat.beq (Nat.mod v 8) 2 then (rest, .raise n x :: s.tail)
    else (rest, .prime n x y :: s.tail.tail)
  else bif Nat.beq (Nat.mod v 8) 3 then ((Nat.div a 4096), .ban ((Nat.mod a 8)) ((Nat.mod (Nat.div a 8) 512)) :: s)
  else
    let n := (Nat.mod a 64)
    bif Nat.beq n 0 then ((Nat.div a 524288), .sweep 13 ((Nat.mod (Nat.div a 64) 8192)) x :: s.tail)
    else bif Nat.blt n 60 then ((Nat.div a 64), .sweep 6 n x :: s.tail)
    else bif Nat.beq n 60 then ((Nat.div a 64), .single :: s)
    else bif Nat.beq n 61 then ((Nat.div a 64), .high :: s)
    else bif Nat.beq n 62 then ((Nat.div a 1024), .assume ((Nat.mod (Nat.div a 64) 16)) :: s)
    else (Nat.div a 134217728, .sweep 21 (Nat.mod (Nat.div a 64) 2097152) x :: s.tail)

private def decode : ℕ → ℕ → List Tree → Tree
  | 0, _, s => topTree s
  | k+1, v, s =>
    let r := decodeStep v s
    decode k r.1 r.2

private abbrev Evidence := {s : State // Closed 5 s.1 s.2}

private def ev {rs : List Row} {p : ℕ} (h : Closed 5 rs p) : Evidence := ⟨(rs,p), h⟩

private theorem certifyBlock {rs : List Row} {p : ℕ} (earlier : List Evidence) (k v : ℕ)
    (ok : check 5 (earlier.map Subtype.val) (decode k v []) rs p = true) : Closed 5 rs p := by
  refine check_sound ?_ ok
  intro s hs
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
  exact c.property

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem sigma_ratio {n : ℕ} (npos : n ≠ 0) :
    (∏ p ∈ n.primeFactors, primeRatio p (n.factorization p)) = (sigma 1 n : ℚ) / n := by
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      primeRatio p (n.factorization p) =
          (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p := by
    rw [← sigma_primeRatio (Nat.prime_of_mem_primeFactors hp)]
    simp [sigma_one_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), geom_eq]
  calc
    _ = ∏ p ∈ n.primeFactors, (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p :=
      Finset.prod_congr rfl hs
    _ = (∑ d ∈ n.divisors, d : ℕ) / (n : ℚ) := by
      rw [Finset.prod_div_distrib, sigma_geom npos, Nat.cast_prod]
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization npos).symm
    _ = (sigma 1 n : ℚ) / n := by simp [sigma_one_apply]

/- If 26 σ(n) + 1 = 27 n and p^e exactly divides n then
   t = 26 σ(n) / (1 + ... + p^e) satisfies p ∣ t + 1.
   Thus p^(e+1) ≤ 27 n, strictly since p ≠ 3. -/
private theorem slack_bound {p n : ℕ} (pos : n ≠ 0) (mem : p ∈ n.primeFactors)
    (big : 3 < p) (eq : 26*sigma 1 n+1 = 27*n) :
    p^(n.factorization p+1) < 27*n := by
  have pp := Nat.prime_of_mem_primeFactors mem
  have pd := Nat.dvd_of_mem_primeFactors mem
  have exp := pp.factorization_pos_of_dvd pos pd
  have gd : geom p (n.factorization p) ∣ 26*sigma 1 n := by
    rw [sigma_one_apply, sigma_geom pos]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => geom q (n.factorization q)) mem) _
  obtain ⟨t, ht⟩ := gd
  rw [ht] at eq
  have gs : geom p (n.factorization p) = p * geom p (n.factorization p-1) + 1 := by
    rw [geom_eq, geom_eq, Nat.sub_add_cancel exp, Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ']
  have dv : p ∣ t+1 := by
    have h : p ∣ geom p (n.factorization p)*t+1 := eq.symm ▸ (dvd_mul_of_dvd_right pd 27)
    rw [gs, add_mul, one_mul, add_assoc] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_right p _) t)).mpr h
  have le : p-1 ≤ t := by have := Nat.le_of_dvd (by omega) dv; omega
  have hgeom : geom p (n.factorization p) * (p-1) = p^(n.factorization p+1) - 1 := by
    rw [geom_eq, geom_sum_mul_of_one_le (by omega)]
  have weak : p^(n.factorization p+1) ≤ 27*n := by
    have hm := Nat.mul_le_mul_left (geom p (n.factorization p)) le
    omega
  refine lt_of_le_of_ne weak ?_
  intro h
  have : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (n := n.factorization p+1)
    (by rw [h]; exact dvd_mul_of_dvd_left (by decide) n)
  rcases (Nat.dvd_prime pp).mp this with h | h <;> omega

private theorem slack_value {p n : ℕ} (pos : n ≠ 0) (mem : p ∈ n.primeFactors)
    (big : 3 < p) (eq : 26*sigma 1 n+1 = 27*n) :
    C * primeRatio p (n.factorization p) < (sigma 1 n : ℚ) / n * primeLimit p := by
  have hp : (3 : ℚ) < p := by exact_mod_cast big
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero pos
  have e : 26*(sigma 1 n : ℚ)+1 = 27*n := by exact_mod_cast eq
  have bound : (p : ℚ)^(n.factorization p+1) < 27*n :=
    by exact_mod_cast slack_bound pos mem big eq
  rw [pow_succ] at bound
  unfold C primeRatio primeLimit
  field_simp [show (0 : ℚ) < p by linarith, show (0 : ℚ) < p-1 by linarith]
  linear_combination bound - (p : ℚ)^n.factorization p * p * e

private theorem initial {m p len : ℕ} (odd : Odd m) (card : m.primeFactors.card = 5)
    (pp : p.Prime) (big : 5 < p) (pd : p ∣ m) (lb : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q)
    (a : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (b : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (avoid : ∀ q, Forbidden q → ¬ q ∣ sigma 1 (m^2))
    (eq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (gap : checkOddGap (firstOdd (p+2)) len = true)
    (checked : Closed 5 [⟨p,firstExp p,false⟩] (afterGap (p+2) len)) : False := by
  have m0 : m ≠ 0 := by have := Nat.odd_iff.mp odd; omega
  let n := m^2
  have pos : n ≠ 0 := pow_ne_zero _ m0
  have eq' : 26*sigma 1 n + 1 = 27*n := by
    change 26 * (sigma 1 n - n) = n - 1 at eq
    have bn := Nat.le_of_dvd (Nat.pos_of_ne_zero m0) pd
    have mn : m ≤ n := Nat.le_self_pow (by decide) _
    omega
  have pf : n.primeFactors = m.primeFactors := Nat.primeFactors_pow _ (by decide)
  have mem : p ∈ n.primeFactors := by rw [pf]; exact Nat.mem_primeFactors.mpr ⟨pp,pd,m0⟩
  have cond (q : ℕ) (hq : q ∈ n.primeFactors) :
      GoodPrime n.factorization 5 p q := by
    rw [pf] at hq
    obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
    have qlow := lb q qp qd
    have eqf : n.factorization q = 2 * m.factorization q := by simp [n, Nat.factorization_pow]
    refine ⟨qp, Nat.odd_iff.mp (qp.odd_of_ne_two (by omega)), by omega, qlow, ?_, ?_⟩
    · unfold firstExp
      split
      next h =>
        have hd : q^2 ∣ m := h.elim (a q qp qd) (b q qp qd)
        have := (qp.pow_dvd_iff_le_factorization m0).mp hd
        omega
      next =>
        have := qp.factorization_pos_of_dvd m0 qd
        omega
    · refine ⟨Nat.even_iff.mpr (by omega), ?_⟩
      intro r bad dvd
      apply avoid r bad
      change r ∣ sigma 1 n
      rw [sigma_one_apply, sigma_geom pos]
      exact dvd.trans (Finset.dvd_prod_of_mem (fun j => geom j (n.factorization j))
        (show q ∈ n.primeFactors by rwa [pf]))
  let s := n.primeFactors.erase p
  let ps := s.sort
  have tail (q : ℕ) (hq : q ∈ ps) : q ≠ p ∧ q ∈ n.primeFactors :=
    Finset.mem_erase.mp (by simpa [ps] using hq : q ∈ s)
  have repr : knownRatio n.factorization [⟨p,firstExp p,false⟩] * tailRatio n.factorization ps =
      (sigma 1 n : ℚ)/n := by
    have t : tailRatio n.factorization ps = ∏ q ∈ s, primeRatio q (n.factorization q) := by
      unfold tailRatio
      have conv := List.prod_toFinset (fun q => primeRatio q (n.factorization q))
        (Finset.sort_nodup (s := s) (r := (· ≤ ·)))
      simpa [ps] using conv.symm
    rw [t, ← sigma_ratio pos]
    simpa [knownRatio, s] using Finset.mul_prod_erase n.primeFactors
      (fun q => primeRatio q (n.factorization q)) mem
  apply checked n.factorization ps
  refine ⟨?_, ?_, List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _), ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    obtain ⟨_, _, _, _, exp, ev⟩ := cond p mem
    exact ⟨pp.two_le, exp, by simp, ev⟩
  · intro q hq
    obtain ⟨ne, qm⟩ := tail q hq
    obtain ⟨qp, qo, q5, low, qe, ev⟩ := cond q qm
    have hp := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    refine ⟨qp, qo, q5, ?_, qe, ev⟩
    by_contra! h
    exact gap_sound gap (by omega) h qp qo
  · have sz : s.card = 4 := by unfold s; rw [Finset.card_erase_of_mem mem, pf, card]
    simp [ps, sz]
  · rw [repr, C]
    have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero pos
    have eqc : 26*(sigma 1 n : ℚ)+1 = 27*n := by exact_mod_cast eq'
    apply (div_lt_div_iff₀ hn (by norm_num)).mpr
    linarith
  · rw [repr]
    intro q hq
    have qm : q ∈ n.primeFactors := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons] at hq
      exact hq.elim (fun h => h.symm ▸ mem) (fun h => (tail q h).2)
    have := (cond q qm).2.2.2.1
    exact slack_value pos qm (by omega) eq'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f0 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩,⟨631,6,false⟩] 93157 :=
  certifyBlock [] 3 69578599567388 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f1 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩,⟨631,6,false⟩] 76957 :=
  certifyBlock [ev f0] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f2 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 1409 :=
  certifyBlock [] 235 1338432420323977937650433709320516605527337980818087673873487890077980844742386229539242134908058519446755120382265596761426050332196151371710794825119897953917639388245433264789878747378922751372982989075674578415651827270352820921795133588966100169391270552045504182864550514579169796320967920485788777581853981215620421758259803013411422884193944471486715616422894491864396329003517503016221236449322733837865149320597086829064045226123036581288487310176940936938372061386778873668393840380235599596932171172475881598737201850797736594754587572815113598639581849162462835018648895571508877751454349470110507617734218955080127460528536326647834112729783248342480526098928 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f3 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 1213 :=
  certifyBlock [ev f2] 155 21745457195374088716579192815513216029300900578071105765619108209576621699281541647278738751808703981232059942394234599304446985839961673161164460062371587428836692581364660228382604207254586111718487202028507712010322370097773420088728719544313239103867712671214867652754946600773543434673090323339530338376610870760269634154437578628664548485958968809898398243306785618146867812615804313266946521436488183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f4 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 1063 :=
  certifyBlock [ev f3] 187 12417352436916900433633106250582127558904160887566781887435220442780686837248838860282300169850869717111899913371879846469893947243985277247625937089056426800168012819301514564681840973732837294149994102594475934595928990767030094960637215990079492569921267144545729197142619668791467336683394012150595264364409151587712218004135494131779409174895591939325593662779237532236287343840621735949744025147249883231226174609356719567112949234009658456506871 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f5 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 947 :=
  certifyBlock [ev f4] 196 3319034045872947877477904227725960553449847149920924040085904104370948479956410302738709089843832382847114226206648484108731161767246954230669570904677907058078800337897629599140998977579433781807657515170463734604027429527278249911492148876289883752418572233516416893329362482194730884326611089446898505339255417635338670310011571750006633985181852901609862147171538670907152669834531537048399103436399973892500584037341438336561058182699423495150047944048345591 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f6 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 859 :=
  certifyBlock [ev f5] 141 201645274555920636487031671602199927468454606031489285352567982221908544810956767064460467179116900197052557042833853159478920564390262481583998859225161542040477853817388874482460971802680083812383647768642230385234608330924655859256379934395066065807555439842309222144397385938359077515395321254286096514462794458173952938081572849156599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f7 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 809 :=
  certifyBlock [ev f6] 133 7809504966262649724473371046983506894250241569968317440849664976297479176985709688403947392852700969291237017911585399090272523161865935921956914852156244251019656688489219369249818597268383777827636907189054915222278414946889511423809963921356276886418477941406690608909373380023650845175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f8 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 751 :=
  certifyBlock [ev f7] 85 209463743012024572202254446709497290498255125355450505844440032043401750576323589870393778941869708538387211866804948449144898666467080405407649560501921325671289250670052556686953931998972233351671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f9 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 719 :=
  certifyBlock [ev f8] 118 15321522112326125670826925901376795582736747341475251594502810188108485291691616713571928795695821390152455140669019052604447918604094763127800507593881166985424529424225560430053751221622521691973330159926299471131703369127503100830432094449954685313226899020022263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f10 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 683 :=
  certifyBlock [ev f9] 66 6627447962887705797904957541891023991791284592592411231377559621499691431730855507629057397259512325388715140767202744268879806925715603017205473344419610722807 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f11 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 661 :=
  certifyBlock [ev f10] 41 776717600775390997355464375531015218571206610749874166194098711165463212165213784149816793858551 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f12 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 659 :=
  certifyBlock [ev f11] 48 865231511869935373653115206249071438583144070014570573760702533261855532602603982898749791065281436811767 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f13 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩,⟨647,2,false⟩] 653 :=
  certifyBlock [] 35 1135346078583714085213539328400735649792757446443762551812751920387932188 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f14 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩,⟨643,4,false⟩] 647 :=
  certifyBlock [] 40 288988902657577189644347648402330764406012011314205791360864806573899682522564513626140 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f15 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩,⟨641,4,false⟩] 643 :=
  certifyBlock [] 42 306129658812004076267734850730474350765859111844448020119010981580294665420627533027015692771356 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f16 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩,⟨631,4,false⟩] 641 :=
  certifyBlock [ev f1] 39 8878613056683627711813768270575038954905284732789800502011234780234237705007780651511 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f17 : Closed 5 [⟨53,8,false⟩,⟨59,2,true⟩,⟨631,6,false⟩] 93011 :=
  certifyBlock [] 3 69578599735324 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f18 : Closed 5 [⟨53,8,false⟩,⟨59,2,true⟩,⟨631,6,false⟩] 76811 :=
  certifyBlock [ev f17] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f19 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 1409 :=
  certifyBlock [] 243 385776879963626119498180802538997766122792933695790682588871418736873171367506376031778712904575173215326377967030811140533673139320519638550375630393399378884426601597267914147102092988322217416581202634959219945388348727124142755950209855024879910368698240438766969737948994235709571020613090432905529771488450128387860409786610275130346977234810429803289094680407329849079327592843660268234435467984178090945846844578809451393230447839959171677482937433458171003928408669019032785425664047308745018199616251446091356108589703385794286136860520915272043694406396580932021933476214583788277256976062946406993759959146892982058981011011672932540731156959253159815472137068995753815299965424 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f20 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 1213 :=
  certifyBlock [ev f19] 160 729662755980070038474856529812026414656957111069474726866527119311019568500243029006700582469807602420398459201342584074771581853476587764407751837173294082437615704061019863506271845890928329507124791392678181969620040554079629132044901255626163717917515554547784606572699172311439519793752567605755227920930379194901658241052179508762854569946786593150447448183698847325572606294444031548346210188344433643323895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f21 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 1063 :=
  certifyBlock [ev f20] 217 141781100920850995178101073148226979451878918670004142084283507524731516320945195373031529515563419293147960699729197469155736305502049524957364603050493550574351807045092879687983639983482075090108514666972666697520171871558892639483808256115188992049747328216835067268802604651507368961215323122674334015618918808820285867112100350325600124720479400760976395638236999259885195769060031923902592584993728818164990188832125514044654202241436942915541561847425259064842590417503377589294733619069431 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f22 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 947 :=
  certifyBlock [ev f21] 223 2425386846202410974036996723428543713523412889299537251880761391025603013717628106944906032442476524579948075025328313388489525079437538178806713228101017882522984078813287266975716546347310382246984245554659299430199545562208123215248120207456878174883051281691471002034804574703696141363808876596923224588309334811924387631666855392444407052473197725763554621144070121979726572427146246177415260186654615153285539936797989474189950055000043132792596138697134912485877308639156819298027157010457867961093030391 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f23 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 859 :=
  certifyBlock [ev f22] 180 162015731564479235191490653389806422345541444383957442210107995852061354267811059238387133328267025706503307222472104821587736056389587200299433026082477498862481612453985441347715629958821879099061822099496612371196412430321040721263569779669956845343911810109881928695993913336829611777076060445577581348936962929513265263402312920508199704371621577987787383442448195693357470909186458356761723383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f24 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 809 :=
  certifyBlock [ev f23] 157 3211628451217116668488389076430541184198761898648778897421856597820607986360524254934163541746455812456620514571223173728443941252488763874297162478638760666921069028033274132825952771315056617680971289045810191146424725700053860337197946020998877225094974494172883254752572163210432131503722001902498185465209076585226654189475619454260656977310089719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f25 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 751 :=
  certifyBlock [ev f24] 91 1798682724586850411998143909830015064706865849258598432700081630216923058386379742646583705909198786322320161099961725266960304655702762107836187536375807239448914838545522678690829412115122897505769123709431 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f26 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 719 :=
  certifyBlock [ev f25] 139 5213643809198858151366304608928156269408872541764921137580801777915920377871282845906591226163306258283836613601057356051855611105388569465647705274624309264711276389731140713159144841331913576406717364161615098572904529686051252381435931556180378064591833403373410200335377647428928164852917298450891255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f27 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 683 :=
  certifyBlock [ev f26] 93 20313089432313479262187887276986646485025343875515111830993714452439360422406904270803328928665012905925927072376399945361994297382882598069254531071203092055159205528387483931344819483489228567240119863178361537015 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f28 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 661 :=
  certifyBlock [ev f27] 75 736558254277468754497807980606095158389650982279998780222294065286090971485818109930107266475830335677498070362699802753205580977031847593242523526596030070908704696366262354423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f29 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩] 659 :=
  certifyBlock [ev f28] 61 548369013522268952550043849330445481988668911499646275320105284574837389367500952981268780564882540734923042312688525429691510979527159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f30 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩,⟨647,2,false⟩] 653 :=
  certifyBlock [] 61 14253364926098280090366409791609731570876341536853298292765528376264980365640643333625812843220862936217960973713045800952555503644 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f31 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩,⟨643,4,false⟩] 647 :=
  certifyBlock [] 37 1121068140733334450224049888460637517340573989930213086426846784021106832515205749008412 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f32 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩,⟨641,4,false⟩] 643 :=
  certifyBlock [] 39 1277429534451155504762530151059751749310590217894519511302891780904484824549113356290336796 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f33 : Closed 5 [⟨53,6,false⟩,⟨59,2,true⟩,⟨631,4,false⟩] 641 :=
  certifyBlock [ev f18] 37 504425667499935065312393142085693561131220394522721208725549845636384901625340407 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f34 : Closed 5 [⟨53,4,true⟩,⟨59,2,true⟩] 631 :=
  certifyBlock [ev f16,ev f15,ev f14,ev f13,ev f12] 34 1075979134793042998831654941530745641855589290822636306265114545213615081975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f35 : Closed 5 [⟨53,4,true⟩,⟨59,8,false⟩,⟨631,6,false⟩] 150799 :=
  certifyBlock [] 3 69578592290844 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f36 : Closed 5 [⟨53,4,true⟩,⟨59,8,false⟩,⟨631,6,false⟩] 134599 :=
  certifyBlock [ev f35] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f37 : Closed 5 [⟨53,4,true⟩,⟨59,8,false⟩,⟨631,6,false⟩] 118399 :=
  certifyBlock [ev f36] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f38 : Closed 5 [⟨53,4,true⟩,⟨59,8,false⟩,⟨631,6,false⟩] 102199 :=
  certifyBlock [ev f37] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f39 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 1423 :=
  certifyBlock [] 246 205366245356745267847095308299466805059182635571582707012773887631562329858795678047545432818200596219516435142839714031842827516390744862567714051240139016206627349092890949270976345831269667532286305040872390192767142498628041179376745155505078630207278769250016503160895675222147512385355096634684062533698149859947637631191588772509572225259650308496387352568549323373913772546222434956360484370505642737701289043395937885243136573768234312100746472664467530080860150521214970440930910657360898337479446693003955371926862238593112079281963302130086385663736945459813437701882872332793836001791633691355007177365547232510946031914949431009544271076970394438176821783415418183249808423240176 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f40 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 1217 :=
  certifyBlock [ev f39] 174 6038232026962911788831372211146763584443741841751017607395407770719991518875292269599411191362435531010345261328642340346188526009385278709183334464659913747655843656563984685834896682324751048932421034730690057993744722268861457743626259069973076614406936778398400736623740152117331997366291770402107202805498190850648583837959498264848782222696475272516345433575018095347986581254214748479272472934789551390991761910423110951512544483460382946722295 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f41 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 1069 :=
  certifyBlock [ev f40] 221 61711616426727207612214942095518662927887411104525250699394527989894990113096231063048024896328789806762230851872643984198404481089889263874427000445684812920710688726612959553630763054959326968462961800684513140076675408646753371785302754828923399106976928996134155111032656844065791199210169181608694160057955933820664096207284862496302074384153732482771483172967521745343654438918671465026919846141310139615953588797825563540785608343457668766543894863929812426546175884687567205102300113389845003219730935 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f42 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 953 :=
  certifyBlock [ev f41] 190 7454826370292805800213874768477912388234212497436087632300971112154797118336060580748047791677943680469923323540512298044038963855990190030972331464967042214452281506728210612298981409304304188348097406231095598008793775980171940778223539228647137844709168348246599374892740816505146027984738135788817270714648284792721471396969019384439880649658663876660386064924125120356334207515169220207609734285954570348006096898041549547217135120723590112313847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f43 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 863 :=
  certifyBlock [ev f42] 165 131542497929942263608925942520716480583721940997222112239852378608367311849547917633470896413049260443014408552629461252601441167916340295268127449146948125804944264085942799740160632261922361595993613078764477808603087822934876191109872303169813780574610253637501819777553739704099245498699335423816809579790311580909479933600191645976972618745909297304023412095047566646018551 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f44 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 811 :=
  certifyBlock [ev f43] 139 7169605748614934693316435486436353605463676038590001632672439234540008302846995155228094902037778864927119931010715498680292500800463397587416883231911535692239490437590215976457119234534916717849439468456798060157877187300985769946625380395335676512832506644680817844787420951536712919209740074367269985950374265335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f45 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 751 :=
  certifyBlock [ev f44] 115 20660824078926868064395136751092971572480523759834973088792016325480617724438678291862037125305515958645730796498108887977077840483433312587315236622288866325016320775040196760332060529861476103536287254990565821170793808938523560531203337511957107540471 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f46 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 719 :=
  certifyBlock [ev f45] 101 717453314341414854669618875539250011122652250105278042546652306530577959284778880971201319429354289063013687469972904237519669644357107938681913071913417546006173314555708146696948600533123284238700923486061914265134214043369975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f47 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 683 :=
  certifyBlock [ev f46] 137 142910419808152337289499091505226183754134773997141013097159025078026837581115554169600278413724464217150455998025740377226080217573545682901969969431750764136127946890967277893665147075998175353646036214867070733500133503171751648572619456884637742457292808636921392585372824435918340599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f48 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 661 :=
  certifyBlock [ev f47] 136 52512367732138658838214510709218292748947317570419373414996160576568538117533600989254618363413322492228588263518559151630012951578079824548354118116716710942036882163314996019592257762732444198608690992062193942201785809601192272204297978794329942345641043854779046115398595609079 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f49 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩] 659 :=
  certifyBlock [ev f48] 122 2682489214900369454529811024900198581811131963677836531145197315280270813637544633207478914265207005309189854743630388272676602059360831736012731868932737164739505234107671407346266305588587697730250419489436931394749910666821713116989392912887 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f50 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩,⟨647,2,false⟩] 653 :=
  certifyBlock [] 25 4488379334630007165531971759156216288289153876751649029890512924 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f51 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩,⟨643,4,false⟩] 647 :=
  certifyBlock [] 30 501296923680982928595887087155964822208675039801994145745099761083215900 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f52 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩,⟨641,4,false⟩] 643 :=
  certifyBlock [] 54 2721368297082910463334099141444036983584057096194765838569331049874531595101053913266259791373017564032947932314226716 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f53 : Closed 5 [⟨53,4,true⟩,⟨59,6,false⟩,⟨631,4,false⟩] 641 :=
  certifyBlock [ev f38] 53 6336681421233977315057709116958786034552386179934576158665213661706734749508132523306272649816190756161394369015 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f54 : Closed 5 [⟨53,8,false⟩,⟨59,8,false⟩,⟨631,6,false⟩] 150703 :=
  certifyBlock [] 3 69578592426012 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f55 : Closed 5 [⟨53,8,false⟩,⟨59,8,false⟩,⟨631,6,false⟩] 134503 :=
  certifyBlock [ev f54] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f56 : Closed 5 [⟨53,8,false⟩,⟨59,8,false⟩,⟨631,6,false⟩] 118303 :=
  certifyBlock [ev f55] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f57 : Closed 5 [⟨53,8,false⟩,⟨59,8,false⟩,⟨631,6,false⟩] 102103 :=
  certifyBlock [ev f56] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f58 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 1423 :=
  certifyBlock [] 238 45600466815175548306781141039027913171567294063314247855122390080732334008525481893139845348285672727490664583213701273167295836518457928409394975877948753812288885161968501756821038676018787030226826419798145148018656534033833144747109058116548240236936305073742647332469452828456976196401864573369760244960447050307361118471935716098928823684129498523150711288673079349046444432301537114200099225329605552009695496309829372582934388028702487885879431894417619455262676541835200846903466932620926984637460506909062764050008136301511803533448799791922956775594894264235194330521882675598683535984550384232698645030809963935359095711114527679243375874892513589471423751421805040 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f59 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 1217 :=
  certifyBlock [ev f58] 172 386446849725626354430217757934689679373854107280269989941847776204763503920306758166984548598965439861109875867970011425262673749931058757997661978570356116900044025557372072930570441344493374710449805501665857542383791235046099464562544080967803890198357563699201989915952715317342441744853630225254864421630815900447973440327226399546337537874315195479738906147175031397796852266817309270040682835694069121415847290518550289239852255472459632131408375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f60 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 1069 :=
  certifyBlock [ev f59] 212 15066312606146848438832862860277978825923154436160563548553902681603899742450127950133644121881436121108054663022368258194038645965574620548767104975164346850902815907925405052395641704392976191435086867881651670241709893078961251643767449265874963299961217462040748178856450247067636758502581762366541271735632571689599877293083706333096347988708856345156242316511298184957568451739597504147702805784866629377092328540780357284317344900560510757643534957571695607338630293819723912293575539244586548560375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f61 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 953 :=
  certifyBlock [ev f60] 194 1954238003998451886345745680027688075254360113068813574222947897190334391853145005681367532697479383545711332758824239516860910540119929802859471633469712567368900711947779069153120305060887430722893232563358910954164394025154404491421281456601108268722625110326763326250158273263428900448778423379503588139022819131711424117999266456314845901089269457935131197221838206975481076947819837576208204757880606872453072557674840980112214133982684403636126319095 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f62 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 863 :=
  certifyBlock [ev f61] 201 2143809308857080219363883025527103027585286693248310620178279120983321907975570681275133262899455459204581586585821178145197128356828839087855887119988807279675856183979256449993680589531439812499125893039614208792850296254479617498719871947629326056697157990433621310435029438422324749264446255846256544063756910044953696824641759923509435668583047308341485387909374883005617338061745774337644532450770163735222590363647454344763810025826105225030666459394167992975863 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f63 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 811 :=
  certifyBlock [ev f62] 167 222850776772163521333233552359144694498632067299440575251379432268919073140391921220128403253286315850536237477929547951272155137677816796627781813206684862026905698543638764590073314720675401276993115426831082834693251991793902802480900738666052059594850274223085417849941124809556808752013185249729654101661980073448290145909993431283617736434991109044262541170284091680321092537913570799159628497399 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f64 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 751 :=
  certifyBlock [ev f63] 162 45190242245012656142433205327803797726740971056757103207168345826002365587665208243544958799778664282574470411902707363701910727949912462389362141312876239973528740489816872542905360611107327100841377599413918243645895738208732649154278064299076459313516400238154588643015850396710813027735588651125041472613656212499188300507520189189119657462080963063 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f65 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 719 :=
  certifyBlock [ev f64] 126 4397976020027931956473870200187814796593364674238542400390318833662085768439856886985287835240883827876105605886759991478322154016560405564744618640880659496712338086312076152926834892739252046239023953149763760412700302925726784243812670032942374426193223166942376208316968873460215 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f66 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 683 :=
  certifyBlock [ev f65] 166 31562606970519822237106466032694913720575612495206288445281653520176181516764146839305091367997692427661404356216910138041468172272663368842213991798455414513611978859715987335233718433704290848972884340998331124413872442389968514468349635283925073941049084994399219737453637261168672435233825306589182596727235300930524461888340754270654658362770697044066807 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f67 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 661 :=
  certifyBlock [ev f66] 167 3187607204290518786487966749616947637515037073560434041244572025792542262607351680197270781082361698951924057531044422792626920356447261530309552678101610165743326298054345324253943525287153836355568698067369289084280416113357901942752830767981281855441176867919530799156271959049085468275288689550904759347151083657246826672765140701380055546935528501376398361079 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f68 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩] 659 :=
  certifyBlock [ev f67] 106 8464238297216803921845795888769243135485098106920198381174712198002695618021154390933292140419730800514655608559638819940109021850108536634061559556668325880658969569494079188668603868062950791165181891829773337079 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f69 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩,⟨647,2,false⟩] 653 :=
  certifyBlock [] 27 602420076593592117640829704190873912930826057108477560584147592583323676 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f70 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩,⟨643,4,false⟩] 647 :=
  certifyBlock [] 39 17937089836639544715281721946966377822615172317429771527238929517138018465227570564300828 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f71 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩,⟨641,4,false⟩] 643 :=
  certifyBlock [] 37 5172913457110143654212953942899586234256318273390840321907797253077378677049557020 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f72 : Closed 5 [⟨53,6,false⟩,⟨59,6,false⟩,⟨631,4,false⟩] 641 :=
  certifyBlock [ev f57] 79 584615956927645514815352165681222737521372894894442663386030770492852489357667643907244532005621113390843081044299073401087142803407790114054583265760759026147070511778248939069943 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f73 : Closed 5 [⟨53,4,true⟩,⟨59,4,false⟩] 631 :=
  certifyBlock [ev f53,ev f52,ev f51,ev f50,ev f49] 48 186789778134599624624528380241837138322665995655392966089575998620578544853936002178277618148393052937619959 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f74 : Closed 5 [⟨53,4,false⟩,⟨59,2,true⟩] 631 :=
  certifyBlock [ev f34,ev f33,ev f32,ev f31,ev f30,ev f29] 32 15363787714561750789813021285766683511961876895986449014804187598490190449655 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f75 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2969173 :=
  certifyBlock [] 2 14243868 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f76 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2952973 :=
  certifyBlock [ev f75] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f77 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2936773 :=
  certifyBlock [ev f76] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f78 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2920573 :=
  certifyBlock [ev f77] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f79 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2904373 :=
  certifyBlock [ev f78] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f80 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2888173 :=
  certifyBlock [ev f79] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f81 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2871973 :=
  certifyBlock [ev f80] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f82 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2855773 :=
  certifyBlock [ev f81] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f83 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2839573 :=
  certifyBlock [ev f82] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f84 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2823373 :=
  certifyBlock [ev f83] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f85 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2807173 :=
  certifyBlock [ev f84] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f86 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2790973 :=
  certifyBlock [ev f85] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f87 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2774773 :=
  certifyBlock [ev f86] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f88 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2758573 :=
  certifyBlock [ev f87] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f89 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2742373 :=
  certifyBlock [ev f88] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f90 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2726173 :=
  certifyBlock [ev f89] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f91 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2709973 :=
  certifyBlock [ev f90] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f92 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2693773 :=
  certifyBlock [ev f91] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f93 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2677573 :=
  certifyBlock [ev f92] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f94 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2661373 :=
  certifyBlock [ev f93] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f95 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2645173 :=
  certifyBlock [ev f94] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f96 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2628973 :=
  certifyBlock [ev f95] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f97 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2612773 :=
  certifyBlock [ev f96] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f98 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2596573 :=
  certifyBlock [ev f97] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f99 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2580373 :=
  certifyBlock [ev f98] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f100 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2564173 :=
  certifyBlock [ev f99] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f101 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2547973 :=
  certifyBlock [ev f100] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f102 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2531773 :=
  certifyBlock [ev f101] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f103 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2515573 :=
  certifyBlock [ev f102] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f104 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2499373 :=
  certifyBlock [ev f103] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f105 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2483173 :=
  certifyBlock [ev f104] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f106 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2466973 :=
  certifyBlock [ev f105] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f107 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2450773 :=
  certifyBlock [ev f106] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f108 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2434573 :=
  certifyBlock [ev f107] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f109 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2418373 :=
  certifyBlock [ev f108] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f110 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2402173 :=
  certifyBlock [ev f109] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f111 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2385973 :=
  certifyBlock [ev f110] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f112 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2369773 :=
  certifyBlock [ev f111] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f113 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2353573 :=
  certifyBlock [ev f112] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f114 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2337373 :=
  certifyBlock [ev f113] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f115 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2321173 :=
  certifyBlock [ev f114] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f116 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2304973 :=
  certifyBlock [ev f115] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f117 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2288773 :=
  certifyBlock [ev f116] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f118 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2272573 :=
  certifyBlock [ev f117] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f119 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2256373 :=
  certifyBlock [ev f118] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f120 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2240173 :=
  certifyBlock [ev f119] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f121 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2223973 :=
  certifyBlock [ev f120] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f122 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2207773 :=
  certifyBlock [ev f121] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f123 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2191573 :=
  certifyBlock [ev f122] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f124 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2175373 :=
  certifyBlock [ev f123] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f125 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2159173 :=
  certifyBlock [ev f124] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f126 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2142973 :=
  certifyBlock [ev f125] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f127 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2126773 :=
  certifyBlock [ev f126] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f128 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2110573 :=
  certifyBlock [ev f127] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f129 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2094373 :=
  certifyBlock [ev f128] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f130 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2078173 :=
  certifyBlock [ev f129] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f131 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2061973 :=
  certifyBlock [ev f130] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f132 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2045773 :=
  certifyBlock [ev f131] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f133 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2029573 :=
  certifyBlock [ev f132] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f134 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 2013373 :=
  certifyBlock [ev f133] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f135 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1997173 :=
  certifyBlock [ev f134] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f136 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1980973 :=
  certifyBlock [ev f135] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f137 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1964773 :=
  certifyBlock [ev f136] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f138 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1948573 :=
  certifyBlock [ev f137] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f139 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1932373 :=
  certifyBlock [ev f138] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f140 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1916173 :=
  certifyBlock [ev f139] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f141 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1899973 :=
  certifyBlock [ev f140] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f142 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1883773 :=
  certifyBlock [ev f141] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f143 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1867573 :=
  certifyBlock [ev f142] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f144 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1851373 :=
  certifyBlock [ev f143] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f145 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1835173 :=
  certifyBlock [ev f144] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f146 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1818973 :=
  certifyBlock [ev f145] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f147 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1802773 :=
  certifyBlock [ev f146] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f148 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1786573 :=
  certifyBlock [ev f147] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f149 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1770373 :=
  certifyBlock [ev f148] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f150 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1754173 :=
  certifyBlock [ev f149] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f151 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1737973 :=
  certifyBlock [ev f150] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f152 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1721773 :=
  certifyBlock [ev f151] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f153 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1705573 :=
  certifyBlock [ev f152] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f154 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1689373 :=
  certifyBlock [ev f153] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f155 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1673173 :=
  certifyBlock [ev f154] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f156 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1656973 :=
  certifyBlock [ev f155] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f157 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1640773 :=
  certifyBlock [ev f156] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f158 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1624573 :=
  certifyBlock [ev f157] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f159 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1608373 :=
  certifyBlock [ev f158] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f160 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1592173 :=
  certifyBlock [ev f159] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f161 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1575973 :=
  certifyBlock [ev f160] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f162 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1559773 :=
  certifyBlock [ev f161] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f163 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1543573 :=
  certifyBlock [ev f162] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f164 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1527373 :=
  certifyBlock [ev f163] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f165 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1511173 :=
  certifyBlock [ev f164] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f166 : Closed 5 [⟨53,4,true⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1491641 :=
  certifyBlock [ev f165] 277 5459746335178588368615169863588142959244390973434929520754560421871926043700061751548471060259437945505046503053700156595056132719752954675186686236003374017255625316748112953845565720302517048010214964082775832529001755251052214067595332874273014751211071654408566099086007298878122670744692035078737251293380146965129157737072511208636010040885692931787206375824193591189652727147094588690124713061401865541169648964908375908659825521494989519568955594025330661358729706371782659991338117506121769025360172198591799925907974299232391273479357540366710065481261961168766750465303019652178423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f167 : Closed 5 [⟨53,4,true⟩,⟨61,8,false⟩,⟨467,6,false⟩] 84833 :=
  certifyBlock [] 3 69578590791708 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f168 : Closed 5 [⟨53,4,true⟩,⟨61,8,false⟩,⟨467,6,false⟩] 68633 :=
  certifyBlock [ev f167] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f169 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩] 919 :=
  certifyBlock [] 259 410250687470758691679931524160981471985678315740899485223774351694241872714297472076601109522840677937806519428588238821263061519553131461047447401973421393225881807438753225919985864713663852223317008834021058624753748454470306061589865594581205788275091744503473574081233072626076450074591701798959569175877813670933150070471711649333885658669053900938481584401510919422975795445692125567809750129438549454487828758668066723057497453658301502263306267344458631051309518229576109190325216616824679484716715579431754709475090838666414652226247067667715322904064612759777958181238550927482979015229697271445613369474556350224953966245042437977591244610131337800086248267784621413160747399306462961135571521160304444365311996755147023615271904 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f170 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩] 761 :=
  certifyBlock [ev f169] 283 161950151421351230207944269541570445059528164628240677804260555825259851701528798039872574615914594470222637896832573143011682515110081635955096880806882065477474306341901887260141212123372285389642777635806411402400838422546945644629037775774274800375271160259709270128814253877199617060427261184330463668669485035629548063047283849606593568405375095610057858706576021080114846005485545466186962802426435421943751063219447648924661425608141887601899126395131230175850458348107327319298416292929768859832641342635432258756527332609039054878558550283246514922494964880191408407678216033174132916397875198160366304331116039063400778648986242186616332583415 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f171 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩] 641 :=
  certifyBlock [ev f170] 262 2520621647919426495022768760029079567479125344433365914400793749325851882940099969421371179883047331126499592284206542395763537544463146280946012132146391557729153368392060772441749429567723578540027918263461189337046174279207060493330062152140214138524526109214279316896339726798446052045079435505044633388789136094074662178507198113592696661005810398575084802080261866220114168151003061435549619131869005702347276279729744331944600912367275759350547153509831811069927000895976387823424086643831190573641738964064803432997258190290763687610691008045358744104047260384922812959621350452068855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f172 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩] 557 :=
  certifyBlock [ev f171] 156 1552134354601311146830292951974871331263931395483405735904801425434042408373432511589744589964665293057404367257935703699228274165024656316552931523005600405843817707574943167086681098524785564306256817815931850405421338926994372450352948214960245466109413772311266543606222467773012390105569520941230945602068556034691218890522797438752000811757166115007542559223 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f173 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩] 509 :=
  certifyBlock [ev f172] 99 30433619072663814148603584492242920943405082679064528190246385124863075423515560535322404884887189204335555363559415769502405196867894279243535480285113781667509357979769635820703543956927839887286823616206045687 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f174 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩] 499 :=
  certifyBlock [ev f173] 89 1880979743130790942846512795873208893574779540953780849254284739139014561631903515400505598397181092888213478836105906222676299950886913489857415677549103111261335514676526306277163511 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f175 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩] 487 :=
  certifyBlock [ev f174] 111 42935939203122241793906865398197794740082830953639437108780805322273852476963016705470197464600367911961289207537500170487896960202566952364862469758413916701185543920146000139186289563390856552846751353960604462809235098620363255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f176 : Closed 5 [⟨53,4,true⟩,⟨61,6,false⟩,⟨467,2,false⟩] 479 :=
  certifyBlock [ev f168] 58 266096175576315046697614059718965246572733227859994690808689961470197409694364242260232159604248903287915265625161922719913875389837297112375799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f177 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1700137 :=
  certifyBlock [] 4 74709445180465640667132 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f178 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1683937 :=
  certifyBlock [ev f177] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f179 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1667737 :=
  certifyBlock [ev f178] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f180 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1651537 :=
  certifyBlock [ev f179] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f181 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1635337 :=
  certifyBlock [ev f180] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f182 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1619137 :=
  certifyBlock [ev f181] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f183 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1602937 :=
  certifyBlock [ev f182] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f184 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1586737 :=
  certifyBlock [ev f183] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f185 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1570537 :=
  certifyBlock [ev f184] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f186 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1554337 :=
  certifyBlock [ev f185] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f187 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1538137 :=
  certifyBlock [ev f186] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f188 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1521937 :=
  certifyBlock [ev f187] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f189 : Closed 5 [⟨53,10,false⟩,⟨61,10,false⟩,⟨463,6,false⟩] 1497193 :=
  certifyBlock [ev f188] 286 515569567669605552301633322985958646344427023318557075044875101395780818803948215611969227147436205925804353215315268252814576539036742854613505018894996670330180887029939450150884456892356703691835842925016787187378333472090436650538167382765483950902147978713018418682142202025204462712563433797666861835028352818484917625863923099576068970630617103902479230907500422273940079986178828799376141810885863040549951463350042943615730554996278853431124289564133996952888725643258337695410164285935370751691895008887790811453173163980489927310070383066788600914022525914698503210875939799174304983632896503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f190 : Closed 5 [⟨53,8,false⟩,⟨61,8,false⟩,⟨467,6,false⟩] 84547 :=
  certifyBlock [] 3 69578591096860 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f191 : Closed 5 [⟨53,8,false⟩,⟨61,8,false⟩,⟨467,6,false⟩] 68347 :=
  certifyBlock [ev f190] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f192 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩] 919 :=
  certifyBlock [] 257 3205083481900407313909317101000465137162700740860808699540645804660506051402505596536209082765532514169890008025368414537669082467797634740797026913529583483893009051257078156821173329589367146632600262156399790505081796998711072019015246862947594528340990539446544515895621168969530836187186918200930454701371500865083808226021048534627605461284208874982158289569104469417143663884322092147548109154763894555680883134935837607828537399873291507368830327285361725629029062839886553259798273418124622316666928377781608281481670131182918848062039975104184921543464087770203398323167114684518239489605137806435941574300279492689915876877546983291856914594264359027141895530219218716294489658101289512542181664570107715250124333277662057866208 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f193 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩] 773 :=
  certifyBlock [ev f192] 289 9284766918250972170269106597689688239693417932649176782088455938041000874888724900835804561736620432809107588859385929526067687472634570308517321821843959670818908140950180981545646935794853309658725280894892354490542571220281314596532319458392346974176464583783223576596394795999104458270391963089400299467728996574536453222030058693117110452144344792628698382832636657364483833078873706479497393606791601458189142410533163594320360701058075767641412469641618055787938481964749399970679135398238213697501547289042414901207286935406159368790459771256376999852888449088651704812407651064162499127883384617539827256226309219611040046032148681474134176399863 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f194 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩] 643 :=
  certifyBlock [ev f193] 257 874804636911245138598794372501583711682159163895079654002173551585073182536844936487026983817610205918598230562187090450106587590996996006648738511991169407637617044538974927466375273870559082863197678023822800819823739345649396629257878075808175300724416816019900704445981698440281088636147429891444013065676571001077309439347911362677949635256955176426450269132713017295573145236207068820396500407665956305350597883932586009858737382233173955178983687737074866915442665575897901603478890796143002432542168981042370023744983172566903192013079798581616907423543018681707419567600299944835594937541891520168439 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f195 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩] 563 :=
  certifyBlock [ev f194] 186 186078031704807585089251843452040818461587642048223669233931135730716355566187963774400916650121732489912660242867159323472894468900203474940639194618881360040054687547677509931247549329232044005559001007568237247931521222421652392331512327448538026347374289207084440826835174756254711862250037175605743594474954716555242875960681798008651966317503767087867755710209537397703328913529419701653548343301145435043661442088656402750298274564112887 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f196 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩] 509 :=
  certifyBlock [ev f195] 134 14780611262581450786517082702700383441170548568454129238899157201725483639718604625994866369394670143187635949216833205020417415173896407290650926053098162791993426916773051098754499981891044929245495301535213113889323921989397732171050850428435139588467272254246770834398374943245941095885144567 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f197 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩] 499 :=
  certifyBlock [ev f196] 80 1972333151769641679377350769467515557429278798116269571731808853139119233332771454219581722829402148577769884329002717408020062480477090438967746037680611491108096492598528001891651891200503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f198 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩] 487 :=
  certifyBlock [ev f197] 190 210339055505868270707075693025593835107884612327555969841650314327246968837670324736031272548605330115876725068988777355966720784895682535844586211209581805652441037032130728252179450656625272742515473403782807163618236021227763610508802127463357820525107849067034631269866174344526838412969201302986053571867393263589639900155817997991955110328187492450060097132759385545783104103805788920026854195690876400324754731847354771800567 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f199 : Closed 5 [⟨53,6,false⟩,⟨61,6,false⟩,⟨463,4,false⟩] 467 :=
  certifyBlock [ev f189] 203 1815558125851332971999465708666619059618182770062158019804490769387196193275313943090847068111217170326274682728648049267239515932014644002620628745836184608895603370400029638447030771293903123326179270825441076120813890939746600137843981821253512472349281087360000234473830635124949066841003334143608960503663666219409861120516875720715714505889879244016935584422660855689614912231154700727599104311667549777318625985379330759905476085108348857807303948827405488304833105888076279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f200 : Closed 5 [⟨53,6,false⟩,⟨61,4,false⟩] 463 :=
  certifyBlock [ev f199,ev f191,ev f198] 153 74678364934396795496572331397624465143704909846811702100577004001482060783102345830011455984403032260962119866227007537769052797306152455173293120248548572948831203167612189236117690679883053968303827901427030687751395055634330481196155422400449677267484045520214078097344180095700887533908760035731119533007905531760631993674646187114011788791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f201 : Closed 5 [⟨53,4,true⟩,⟨67,6,true⟩,⟨277,6,false⟩] 26591 :=
  certifyBlock [] 29 4687160868828036505557613532921976854066177239810843097895571484 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f202 : Closed 5 [⟨53,4,true⟩,⟨67,6,false⟩] 463 :=
  certifyBlock [] 288 4401083327500955560422355553348538508083796683145249914658475838793235996649973353642127045289532678449307428553066978739713871114961374034954547042762614880383754584746939403169298133240605844685264471228830579602404073665879067499718783292802002252021891477165366471548957585543248448904037285911797091742857100246898053126901586610257302869566847611439733721875462904624418900119982483099265679655647668463896721364478443273233599221125045272518525175212828067945629866259798293176099489049678030211750057085018614692435746371913283073031047064466417902021060097961435875923971828635752468046575405163804469999725961669825258553959615250615096125850934612043285201295438097917311942849451025719625009217345169652808508143616624 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f203 : Closed 5 [⟨53,4,true⟩,⟨67,4,false⟩] 317 :=
  certifyBlock [ev f202] 274 14749926297766740420029150553206404191444051845113261223923953900307655647694362811208561072957082810633941371075668296022079225129228453555022204663604005937857236169834634041817962087881562522935770504353465750665284836185143276022847934919630881908668863660332651285302877293734752860982281407913607534261172365473343287545765010019901994259732972435890388008275171351723296243264760679553481770991897986604229579475900317484650215324163522516772309017773012376251397731134610978596190741134035499443332255166040642876265733753087621935892995932757900686494211739338383083779017894693680007126914467452827692547894212264439 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f204 : Closed 5 [⟨53,4,true⟩,⟨67,4,false⟩] 283 :=
  certifyBlock [ev f203] 137 16197183720051998354872738972643283826603147655367156434504213184949027940640873334616370119465043551550357980209933588716615817019648306976803198483411493264904760214206882253475555604791506690741397531064138281920465504444040617359777183542915706770389243210515920467207853271933534176990573610813149381375612757553471238493667831 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f205 : Closed 5 [⟨53,4,true⟩,⟨67,4,false⟩,⟨277,4,false⟩] 281 :=
  certifyBlock [ev f201] 34 8295355297250126725736754942986893732248006953780567864552927131302715120487495536668 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f206 : Closed 5 [⟨53,8,false⟩,⟨67,8,false⟩,⟨277,6,false⟩] 26591 :=
  certifyBlock [] 47 692759349547930154177533479428369874701479907868015583587977007650441028885259511812124 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f207 : Closed 5 [⟨53,6,false⟩,⟨67,6,false⟩] 467 :=
  certifyBlock [] 284 201307774618923894418074502706345661711575384127639587857061248169181905650344264178572624671964684333798916898788550661966534319674820750704699223341762759076185831718667630127119112871306739527076919655250248176773777625277769442585017606000513858687471894760635435120756089465522106428656081030446195022947679167882172641283074151785170637031801300642764502741550812561728958697751759758238517539540488263148663520969278291640647775619875697886724214394227876640977580241810932094331851151426691182590514089948073900165744607084412060682536945897641369704270886210746139501019198134944885464490486205690324458493612510311155577874621481418219080111966507951123166769497191506846906240923524558617428656543548016 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f208 : Closed 5 [⟨53,6,false⟩,⟨67,4,false⟩] 317 :=
  certifyBlock [ev f207] 286 153171991960239725535422733641166664363672536595598313961170493134284394787747843131416091400825267712737921130665589360249283592732254159175388837274968232683930156749349991485651932479168034835148586313872191442307268491551195099252211674905599726327818291866042977932275007705338085457839932095856993276207625264516931744845247151225348942465729466179863247387705950248741834398100272472515640571629883871979648602700309769387811202631397900207716571044699043943266912189820586131775464370332392564834395242541902056797515031632081964486306764314853387662257656267879322221478500710330259552163564634599849510231428786039894752220843386580891454546393661943 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f209 : Closed 5 [⟨53,6,false⟩,⟨67,4,false⟩] 283 :=
  certifyBlock [ev f208] 144 149392651399376864667152665795016039549628729155901085576070633195796015834590914768072347002054410812167994200190811152142516659732247350975961012117366471843874180145159208465216946886355988614750501972927184165796845428101600838842212957822698145969064291783948708075408604052604095884315351910224331004989657179800023702163304762501732299102716407 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f210 : Closed 5 [⟨53,6,false⟩,⟨67,4,false⟩,⟨277,4,false⟩] 281 :=
  certifyBlock [ev f206] 34 6352686346644265111402607703462354822440921049123117175011156720960761743228704883191 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f211 : Closed 5 [⟨53,4,true⟩,⟨71,2,true⟩,⟨223,6,false⟩] 95821 :=
  certifyBlock [] 3 69578601695260 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f212 : Closed 5 [⟨53,4,true⟩,⟨71,2,true⟩,⟨223,6,false⟩] 79621 :=
  certifyBlock [ev f211] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f213 : Closed 5 [⟨53,8,false⟩,⟨71,2,true⟩,⟨223,6,false⟩] 111961 :=
  certifyBlock [] 2 14139420 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f214 : Closed 5 [⟨53,8,false⟩,⟨71,2,true⟩,⟨223,6,false⟩] 95761 :=
  certifyBlock [ev f213] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f215 : Closed 5 [⟨53,8,false⟩,⟨71,2,true⟩,⟨223,6,false⟩] 79561 :=
  certifyBlock [ev f214] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f216 : Closed 5 [⟨53,4,true⟩,⟨71,2,true⟩,⟨223,4,false⟩] 62897 :=
  certifyBlock [ev f212] 27 7479168241389664514456014234515270551839939927944949145192686071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f217 : Closed 5 [⟨53,6,false⟩,⟨71,2,true⟩,⟨227,4,false⟩] 10499 :=
  certifyBlock [] 35 523011637884067145774226581686394032074487892782056375928257753399140259393564 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f218 : Closed 5 [⟨53,4,false⟩,⟨71,2,true⟩,⟨227,4,false⟩] 10487 :=
  certifyBlock [ev f217] 32 270681555698563650995055915236433600028819848901912425647789970784759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f219 : Closed 5 [⟨53,4,true⟩,⟨71,2,true⟩] 359 :=
  certifyBlock [] 285 1736483468552714144398258001378403355317516079249566874636295398885542618979168007106680207274272834662883917641186019022067027602909359633847581309001924953815632654060238466358095167507481615455073168755040203547303272435974867271594408999306125780567033074511824375486296528835054251537757546469198648211185757630905987260430963951387181458757516059490276624441634951064865035885345132554351930601425058441797709258940552200000098417303735286298867171179390396005353820486311506764266838391900974125730948306155009904703838343762983343746134007921138927491313513044445146179896652593048769498385525221849980714152191417101583387957037117449232082284993906875838079225563690449280656667360 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f220 : Closed 5 [⟨53,6,false⟩,⟨71,2,true⟩] 359 :=
  certifyBlock [] 286 434120243101317110954837904497915070907994970081978103026211402356635578049140423663533615605339699868485805501049567127203476314064163008015466574852727439566910569691395732059501281066571176892413576117548351812190312306733529727414318155339759339853524535375427711084232696193331193963874447971705977826449013170209426697254429853965404261942402238130847093514061523756272396081104680702281734673099105085065854284225948425313470199347699677208845128704907670157296640293523156134291414054962567012878880075083292907737508879587322885954769322425056855475083295860989657173800670303814924840284508622740041624663645674174994117703960958192099393811972364115084908068735463884945495356128 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f221 : Closed 5 [⟨53,4,true⟩,⟨71,2,true⟩] 251 :=
  certifyBlock [ev f219] 175 1142107763901169856883272609228470702727846536998973973080738488970445903551371449312323378823929994220975875476338111584950757847956266893503766193534548357242718997685839627222671715658098490782796484467514319706657011421170837760772118459159927068236385021422739546284953491818970702974852816901671034501445136869450385741031955872367084639328142115312549536095771780479986842425698537919905637274262307210494455 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f222 : Closed 5 [⟨53,4,false⟩,⟨71,2,true⟩] 239 :=
  certifyBlock [ev f221,ev f220] 278 1011305575583378862626614620927309318173813661824293256844420143942138830707036459660319247687753015325983965766043477956666725393837978575503973912473383113670658189662619148059840573822453481982487440780054930492477117536402821158678482234388303756614758932866294233850148818079985150703150156431431518406879035511223203974829725179451519037099227113432403652448376771641736871302128863781607903666192988526299992464452493872468198759792030071085749724869725772943412551964210034332592017741342177297550144982718599201082970175069327425861740315383893131539716422997334380623979720824458016802303238033647574662409616349856033356874743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f223 : Closed 5 [⟨53,4,false⟩,⟨71,2,true⟩] 229 :=
  certifyBlock [ev f222] 173 33078458088676828092612993937277789278879248865020405606061272345388391853461640574783081434815104155033374196745352860834374701823991196147603227075976190826020431034864092645118047608547666883427530311726373308255378035798794335906927964590414508945845890544717875794174630105502880490355861813784984561280588695008440446369123626730238118646059457468791172515463671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f224 : Closed 5 [⟨53,4,false⟩,⟨71,2,true⟩] 227 :=
  certifyBlock [ev f218,ev f223] 29 81360681082343493289538144242417571082513395902220508473496013038583 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f225 : Closed 5 [⟨53,4,true⟩,⟨71,8,false⟩,⟨223,6,false⟩] 124967 :=
  certifyBlock [] 3 69578599288860 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f226 : Closed 5 [⟨53,4,true⟩,⟨71,8,false⟩,⟨223,6,false⟩] 108767 :=
  certifyBlock [ev f225] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f227 : Closed 5 [⟨53,4,true⟩,⟨71,8,false⟩,⟨223,6,false⟩] 92567 :=
  certifyBlock [ev f226] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f228 : Closed 5 [⟨53,8,false⟩,⟨71,8,false⟩,⟨223,6,false⟩] 125093 :=
  certifyBlock [] 3 69578599188508 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f229 : Closed 5 [⟨53,8,false⟩,⟨71,8,false⟩,⟨223,6,false⟩] 108893 :=
  certifyBlock [ev f228] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f230 : Closed 5 [⟨53,8,false⟩,⟨71,8,false⟩,⟨223,6,false⟩] 92693 :=
  certifyBlock [ev f229] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f231 : Closed 5 [⟨53,6,false⟩,⟨71,4,false⟩,⟨223,4,false⟩] 76283 :=
  certifyBlock [ev f230] 65 973742628055638009323795403391988036618451248442363764417455106172359106491668963672041443852133342026296385105696930423466193155531367758312398330880123383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f232 : Closed 5 [⟨53,4,true⟩,⟨71,4,false⟩,⟨227,4,false⟩] 10831 :=
  certifyBlock [] 33 17669688375592581481461170115135543947526753450910938896490220119514109980 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f233 : Closed 5 [⟨53,4,false⟩,⟨71,4,false⟩,⟨227,4,false⟩] 10831 :=
  certifyBlock [ev f232] 42 34594426021518425905692314689805751567986393569678143720996510922692508659761934370767128604 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f234 : Closed 5 [⟨53,4,true⟩,⟨71,4,false⟩] 373 :=
  certifyBlock [] 285 531814653231354843196170658763964694983050511508250429448345089664715860143805773784327678871807703244475992973405849253489518907204219390134578305805631250820942036979261433433715494854179121593394196399343091098733563959807933524295739892468948930121547237545785011001005527118250947685617191232441945706674908929778936142654298145142953834554621430752554457229147612440690955792577957518524268163498436920709272787832184508096985721188904226000369222824713926776246752698149666276571968076783622764988361716646697819256044556215533862303653033519139000617657793452067181475717696514745815416408150886506700226896719104411537076402386030920065266902845973096588671826794232607456 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f235 : Closed 5 [⟨53,4,true⟩,⟨71,4,false⟩] 263 :=
  certifyBlock [ev f234] 281 3283810725018064109547356401790779212929846041175997655590800401310687155504597067320772251213232181899046412653785077937738710260597620735800771838186088713966133694487993871072729506210817657636743219997248414722729152652806345372685228778292937464811411541171404302069263065630566369445164219012311024475405044486082755817008598577719013030564839389192690030374828533992998233994983675502577049766653541964492675550664582334021372946376412497302871701518120831419801547263309254077693111733230582864640716414930330636832158915042653994457509209080303319790816925848480766725069182935136318067596528365939458880251974272617369852674551 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f236 : Closed 5 [⟨53,6,false⟩,⟨71,4,false⟩] 373 :=
  certifyBlock [] 285 4154801978369959712470083271593474179555082121158206480065196012784675623682880018719901676807995780613666197228584013691419863403461106322266614140876185761833833728660665542622041389953722905901726560005364097724788580965484789005085261488234717753318899812609567999869634194590251089695061243239158690820395736692774928287516319073799481583329795648262296340227827189202206278748807430845645664193555854409792927642188894870977854720391197426079846531323781550908049883930038763131575024066416730886249613989954051632167359704299448366683905829750022584626485048974038159668705064753926101691375046834742113364307226646150581174215961662478953735508082380519476674817530458848 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f237 : Closed 5 [⟨53,6,false⟩,⟨71,4,false⟩] 277 :=
  certifyBlock [ev f236] 289 113407299588290403977999496535544385114131125192069026605809645331130382976823750824771273099682887814700052347526182331653562501549804682798646673206189208498948268073576791187784927936230104618457586758824376531822515543199048185536376745765068185531028472491960755884191476783614489791146629838457898325856213107306942048281169594298775810755859077268222011811171300126331848382705876874119545193128389425366406296821594620712384388218970851225758624258507061696586897571762714782295311615750178371079997575190472602109743557916528062917569537316348535110864608238633255608541715581199067040964771124287325144842743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f238 : Closed 5 [⟨53,4,false⟩,⟨71,4,false⟩] 239 :=
  certifyBlock [ev f235,ev f237] 166 2203134157366810332648013043699891372020637393363426666709134228858692919360289805657286145251227196007837850897299012390942988055175270352669602793720501787933490256709406639753589736351231959368032837395576251680483049621823534227630005550668598379680931534442761026071700170814519793897419351781540074235811238342940592309369087736475996486536063164259501355196790244560346914243937585259054071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f239 : Closed 5 [⟨53,4,false⟩,⟨71,4,false⟩] 229 :=
  certifyBlock [ev f238] 148 22291187785922047231322336130372302207157121080236534154245428083050231441895753964601149500400269486676371991868621710670160389007032078894206259600545399657270460035209417857391629584205180570005582987059733550415622090673648903421114514894806175695167173986999527687921811954175851382976634420620572121803759256055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f240 : Closed 5 [⟨53,4,false⟩,⟨71,4,false⟩] 227 :=
  certifyBlock [ev f233,ev f239] 22 2516177856608049568807796284545951490529310618491017116407227383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f241 : Closed 5 [⟨53,4,false⟩,⟨71,2,true⟩] 223 :=
  certifyBlock [ev f216,ev f215,ev f224] 51 74530208519510713722902369494009237674381994186988637245428555575936869938227041496021532770764941667874805783068583961486839 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f242 : Closed 5 [⟨53,4,true⟩,⟨73,4,false⟩] 347 :=
  certifyBlock [] 276 1109836865891201577479330570776846526736273893555265432438103239123675602998341534369577059117477671589748670271996833560616702826618708027073421121518181074058686620257141781211089445565220636955705185531041857796095541468996707611001494848444277245873926000285858688053716483509346985580913019671608416856280337700300435843556911110917431300813186948518639754313273405702030709953542221443049084256794066589698449870956514160708385728953472537034445147339722486157744393671411134939101232256468292012845499529868511826044104419475590579733429408027813056138752064361354999975615938996832873512080145102953641745469085742137359000290217133325614332206588805488 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f243 : Closed 5 [⟨53,6,false⟩,⟨73,4,false⟩] 359 :=
  certifyBlock [] 269 7830722235387466777210706150896739647012044535965141082430239594429273180850956647991341432351646595935318512953355666471201168842704483983221606795464237835543488310187714094260688888448300940821537149975655110821416513032369666064103653505792738381439063028556113638087575732257812963919349586579271878204848088906906226485868202394576578519873097381048151752543352013013143493140404213897153396560831008733467514056736054003818803877538338675341491387421301972617783232865455422639938440149163499659537764774029941854761626705496477992532229525455717347951753452481591356073809155645243197736450218951612116089618800 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f244 : Closed 5 [⟨53,6,false⟩,⟨73,4,false⟩] 263 :=
  certifyBlock [ev f243] 289 39539782079418524458084650256955700636164452106908073170607778280157489013569645572907062803241941439240877667548439312616585618685390691447471698872294377828279387246843695881276197413316739209842687708176534143422525762158122960080948918895427870636777854673825715923023272347453088599257112240328195995464505879652757198211398910580484202077918628114001215329031680871118303563783521553879816611251967200191974168393308168777592401426955352416974603166968895372028933965754029178943128482824369916250120840306855936746947967389445628289921677262726186466856639475174209183367107515490202919136100855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f245 : Closed 5 [⟨53,4,false⟩,⟨73,4,false⟩] 251 :=
  certifyBlock [ev f242,ev f244] 279 5303221709946808381711586776511756546051420357167670759333517755031275809754324087964387284598232910003927720503013324630361369404989498191598030555343687105847408589897736489974432381744399732689483960027865028790320971924905358093305708053855185461911698035806184215448879199271803092135381959924205371031033255999804138211847178794122339727771657814408284102060312405658138641738117136157381890424659419911954017125771762079482829348129516259145008720924676921829375798909280362288654420379337235537429872718180074467502423492918170542146111581769394675581941848615674966867904067196206358466221185996610044919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f246 : Closed 5 [⟨53,4,false⟩,⟨73,4,false⟩] 223 :=
  certifyBlock [ev f245] 167 44138546911714126085365375062670013109389135077046727981972452887975651074055482363670209565773329786770685887861882277220482975965807916407057219711627690571043465124522272489311970545972672644209354461059101808722716855824290839747259445727813567103759725034941837466326612598562752609377385868279478867775550646102206377342005539522853882378392210196110840803968241821307152217716710579379035517307754611191 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f247 : Closed 5 [⟨53,6,false⟩,⟨79,4,false⟩] 251 :=
  certifyBlock [] 253 21313469739627012949816136117237211420288452726589295224935174206864974050199933341439577385539690421634392238001002275396517040479179571265195464414484444836183119003101519282227866817162603820475046236593132614850259559077931852834880987230796768157293971802584290157155414816907660921587761542234215471450648820292481326775303555197230655164033956264579569862782122915168528152394109726789543854694811094964260981808253552623992943556611157143308558999298832605412685372736489483066842429229046965066059469729330624713639321691445675471205822390768063852575298957571012762844641457417474045310080234144240 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f248 : Closed 5 [⟨53,4,false⟩,⟨79,4,false⟩] 241 :=
  certifyBlock [ev f247] 264 11071985725255947342749093679055567167356875372254197442451154952626145902310162188271341940675351993152596516369542544951988439158679395563294526366535641005316609766261999198411378267184443884896896313519028834328643313116277160770022980614209857804493392041402789931822372742042476924623898301157353253022265451668094374442744878840749256089717777936931610053703685323447982353872496289433285379877523613877278637440290391271695232462988553832396482805667207433495550141782498973172193924088871080901002934046909658250251995448774307362416364117662563397363771991399956086991770186868992217367889125345843939877446616597681965761015 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f249 : Closed 5 [⟨53,4,false⟩,⟨79,4,false⟩] 193 :=
  certifyBlock [ev f248] 286 26395165426644040064913720759554791679915205821467340497065797615837394114190882046964005777974526769604212658452966001869027217308968525674960850311803883603227661486906649470504719900228559659363945616855774051791611671482374640388145205121935911068788707689415082691812402606196682908022847710383670013926016786205869249892828988918628674594427940239634811114573134770149400971977476161997131718656860938218673689666526364135424284763522595223967760597621997675817858533704304700283472325770270833248444081254823334058932182125001747896975009812853200156029003251733271330129452689257394587061447750287863 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f250 : Closed 5 [⟨53,4,false⟩,⟨79,4,false⟩,⟨173,2,false⟩] 179 :=
  certifyBlock [] 64 63362662592684873409614547329830451493187099392759585327378315534091080727220402716160242940113750289267006801622413228472776023790106974911778199580 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f251 : Closed 5 [⟨53,4,true⟩,⟨83,4,false⟩] 251 :=
  certifyBlock [] 183 39957679849343156976622621778411078018402868114051427614971831869373312143777957592871416213321824780330726961752450062403843203241642313699318083821632344924059704188352962019046691281280461164612984963104375333639382850868159030698908592419532944934301199324888014700607918535664941764985838522229736656866318041311842697104924707262912401652424309038279018498204811353156714063071525525431567468619459970798151540549190050288 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f252 : Closed 5 [⟨53,4,false⟩,⟨83,4,false⟩] 227 :=
  certifyBlock [ev f251] 267 11589433608763625759635994914443982472541651984974285801078433248234339189845624538270577215970594307308028422380459273083510343509419189419770528769963646222327510831820674875929009966183028545147512298843208893259970161445268743588624026036016611891940910594556538578070165426387922879923095226853755117221978498952628778575908804750657445529036185876335311423000924211231517763664444695275338809961578719777038358583068775659204113558787140007680394731055258840581069638637430508080538930924607979589015562805552087477253250761701235254457890931960424500952347991732939593393156396959709918753326348001776 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f253 : Closed 5 [⟨53,4,false⟩,⟨83,4,false⟩] 179 :=
  certifyBlock [ev f252] 242 41500926372638293460749361439093552172309530508832072267124327289565164077201873718132723292676832927606723368513215404212417720090754867344978506113531396125572317253137660214558161195755951298956588297756083837958043351248615403000022398894537591177000499547563866421308094566759235474238869733782785884719327750425351080715883960033002316527635644097076576653277641801421183611278596253818772355248940273809758504978899837256863177250020217667563590075135073703901793619696674041061911515413691755645338103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f254 : Closed 5 [⟨53,4,false⟩,⟨83,4,false⟩] 163 :=
  certifyBlock [ev f253] 188 46282649529002525155321822328659004484192918038743311161073712539544836179702418812656112892022052171792777217702631889856625041305233259769346965173183221095037814847874340656235233602598335732848398785485034211938634428121134067294184578169600120155174173996871159829987307870784425314248735191759480482338182523271932585076663408817502530989736541848901964034786169305714052820866743799106371700362084643319808503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f255 : Closed 5 [⟨53,4,false⟩,⟨89,4,false⟩] 239 :=
  certifyBlock [] 287 4247904004932471762671022443961453657059046440697754495327969613138000448874665061913942292316609669349808540905059915680679363225389613060437793785268687288082330405705263112912749039196497691904151382549655297104895212533297335279666539912641353493052112890845223151736776381454183235990591876518219538441661205961699350167756724258712491817402415226362680433888260814350517507284983429010157662720465138800050734602178127058500925930297394043092397016337594242756437396673694425732002817998763053566224775675620773807941066658398401879282117722260674590774621712982056541551227984308506602064154236970358213670946417265520809799112895958970256091854893536 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f256 : Closed 5 [⟨53,4,false⟩,⟨89,4,false⟩] 149 :=
  certifyBlock [ev f255] 267 640600638254747642189085803304826242700582196743176635129822118840107240079459275504824973260749418023130337278867523642575381772935539596770833310253790581364290043392687183106468856107957218292664994757902177986518171850335207219780000069394213673643963267821115490135676778866503257346829148472603411525743524851628495971628396452900616343738280309516426770316786507672778574673592159762867519105220726481600046843266867199669932784897783908551234623310028112219111184890292911892551740345487687882700363481698052450950585414834443879451732172326745580597202736916652077243941125325303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f257 : Closed 5 [⟨53,4,false⟩,⟨89,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 77 1241141649012849859808376295663781422136518985178543580860137915615010983593308395063608144259698134933141762814019130692309234818559883020269290642680936442140371578419152924 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f258 : Closed 5 [⟨53,4,false⟩,⟨97,4,false⟩] 173 :=
  certifyBlock [] 272 28370352179243272930549772553760756930286983350461339608876627079519407891883019438261976717954988344794383107277112532366349678427476000688035763098274782508383332984909180921510760868260711833924930682531386581781004873583097203161174693691249718445991795259345994759607581686964679649727607397447622318739449797367469518526747551412759762224528746062605734620943240258631237484815551134775679835864032176500003247933870167872765118716636789712139929098682003680891971156825409258736670880205756656225209792455240395969187101575740941699674921221522917571285498541448619544539615405113994351950460392093363344431977812881983897119247645284131440 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f259 : Closed 5 [⟨53,4,false⟩,⟨97,4,false⟩] 137 :=
  certifyBlock [ev f258] 219 255776970107785956799966543131686720710279606393088011952225734090069407870844311320015231936325674362059607002516574899196823285933261283265342714803043688832863992342734996090905064403570400977718455157751760728373364920647136632961901307114994855203392865336240046926325968961461956266409139145610653344210955534918955298038668008358271779408851029488458562898341484553276547768925269152406513509769503552862837206384174772186845541260753871728995297607891486637699174203895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f260 : Closed 5 [⟨53,4,false⟩,⟨101,4,false⟩] 157 :=
  certifyBlock [] 284 13358237284364659084333187725260253257460398944226891502414736596272913369249349633474645898637663505670868033391960092424698330092405558371134019043251213160867997838831868415868644403772747300128375545997726142206853888555621104483445726579801045823722045950725947970239231642554558699007546310689956240119846203657577983129199179450921171853078217821754383632661559078127800926909881536455312164121326548336654265250927633784318995124596842861219276550239861237459031407631948038811655577215197980506056354398523204246376462853873823087101438529512253351878587886031736425667573300398659857721706371821090907532460527062711698903528032 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f261 : Closed 5 [⟨53,4,true⟩,⟨103,6,false⟩,⟨113,6,false⟩] 21277 :=
  certifyBlock [] 24 2323377341321036389223139797806628595252555703012629985539545274396 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f262 : Closed 5 [⟨53,6,false⟩,⟨103,6,false⟩,⟨113,6,false⟩] 21277 :=
  certifyBlock [] 31 1020919885146498939578325499233004541485306792114617480999613124422134856462243868 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f263 : Closed 5 [⟨53,6,false⟩,⟨103,4,false⟩,⟨113,4,false⟩] 21277 :=
  certifyBlock [ev f262] 37 1259782969480053158246237281009030619007802809121350127776395114592708617793876230647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f264 : Closed 5 [⟨53,4,false⟩,⟨103,4,false⟩] 137 :=
  certifyBlock [] 280 292818415728086707923688691374577750163812390330571884817686358005136130370346504108961782045930932510978075104517049472631491435315576211597878470402679379544889063877349338305315034557581490549422559700088399508891055492114178979913937509297319280959111169949833279661641723427255475209695615171200050734109821600598178699289889607160354258783217584108165625110376406609565782414104232807526070293082445084682007520463058188068821840023057202521809507368175247325506251951129097956620735750522225095424949448723226907525885994532430848285169580215999201021341823107670594411237207481810773296087900946946945104009078422678439542845256822839392689048437104 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f265 : Closed 5 [⟨53,4,false⟩,⟨107,4,false⟩] 157 :=
  certifyBlock [] 274 39974238833268102332902595447994863182636648394313615165437191041948974770998672974524192137113699495900833349753245348395858107346918448291660542289886578144004494645835356149371980687284160347999940550831659764468213351666331976149512288406470361377387542838484807343051075407332263239233447752281935852207877922146834596162848476495968377492153249715858778824511761240034398112916877012716472897121019814868507324945276908008833941797567148801938299284499849720362394939434715486655975102801488132378762491435708265703514638959501221116629339023765610951432395636946053186325481916427124595277132640 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f266 : Closed 5 [⟨53,4,false⟩,⟨107,4,false⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [] 45 145074146924008020096656682944979968225159649161010787518590957193172080940599898653401775423020585482283036 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f267 : Closed 5 [⟨53,4,false⟩,⟨109,4,false⟩] 151 :=
  certifyBlock [] 281 10612089229135279104247971495065746937886344872212952386232404369821895831375579808215707647825960390151500708025376494409960371225634838476610993194200254397921569547734794750318694575629065820515427124713690353743180756354549091015819613217034858284146981509907643267161684561226767910987383402028340134315581573054530390803374039528028172467439912370546447946015722749507917792610085693685950488929312348498446061128217429463286663808030187960499988284522971001841856832502448955690297169317245654192794827883032069527279917033740916878032453090382061960628605061455753473754470558896985803270507959997809008 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f268 : Closed 5 [⟨53,4,false⟩,⟨113,4,false⟩] 131 :=
  certifyBlock [] 280 200448925130077965791471637112583538197722934003548661278178600598591131997063224008946923805935835615748129290553976489191128086576478446803108185324290227808999001183533338783001823372034080813604682253804753548071988677398044519163278074974371912455692952795190589784073751225764857378413431120745771261436107534426928859803346079742553424234284171957219145890725054990680091406913661962145302738475885862942871780308000381725609345696640811630418013785691511364510327016332367277898502107471666605802318740833556378097808348566596835991060057904060727963827739549248541987968614323648653194917394947793758885284087645989436547696 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f269 : Closed 5 [⟨53,4,false⟩,⟨131,2,true⟩] 137 :=
  certifyBlock [] 174 514696327950974227963391318200080167443659745717154194612192141748964818386227998340466766953383415415408181008368886504329033259196064278768739404601417741633207033242319625717004339850804356741833000401426606142382215589752856308926749146050421766745109423265834921428343938985634809418852326190771094027225308230474659927114978314106720649997936077378378569198816855157193567834543382896 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f270 : Closed 5 [⟨53,4,false⟩] 163 :=
  certifyBlock [] 278 94145298618179896452679900860732513028621722951490900460095528281214438146645630078187923042585983067726817772249308799746044645957326960087023798341762985525915319196760012947094688719721641537943704903384682956279209522374076593846220384900114177763534291718950456886622449381404946270609406745439471705482535629437384437550231097519331805197521294136257548516209482662486090091974735204581560888560580797692186839983291187087431658857182108283397260031148080155085994995667369304938824333527777395424 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f271 : Closed 5 [⟨53,4,false⟩] 149 :=
  certifyBlock [ev f270] 242 357689331613100488503835551894992195269568819611784780648472775595632670747836645578275620813857352982925571430219283709160333193043305874817330832090787204736091150633312792619259622049691837462875728537729420920253645909793897670946044937943337138547181093328093792531901629968624974588000047475422888166118117015049088635386977074622734734093986271659731299665219341996677049960006277449388879708067081379255464452854276066697776750527961733217844777482781585522233103712331431520864277056923288683653590942199 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f272 : Closed 5 [⟨53,4,false⟩] 137 :=
  certifyBlock [ev f271] 216 692304541279949496560618854486359237853827950523227972185418570385644154552588275781097695915964376048801581821416335134253507445290973927594493964488818425828087236947867226158609869396460186460840077978100936885476616769627693340996125661181220795334980162324278541604134794165884475551901769373496378275717352582322731949636704460044452913917899544222384608992583359189330437570973561885597261122579920502135649989349559285620831591854751711804718108497817290521784743353892897254365434152577208812023 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f273 : Closed 5 [⟨53,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 209 853425683579347815893618074947063308754031984160243272634942092014435728362684764359936202500303299486691964320349067198729014687820765676023917341382689919193360619994233549969807646264206265228314015167120098274071738878261274144234160183611986480611868144386164490819082653480722708443355258902970692984034353791960259896201963009917778461839064526600707052103926418605182125515486054390238337363676060310245038243129129213897299548579900528983990074349896304 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f274 : Closed 5 [⟨53,4,false⟩] 113 :=
  certifyBlock [ev f268,ev f273,ev f269,ev f272] 191 6911126256550382909881687167998058150787375518572306442267085262047386045373677571530533555556034854192368292270575297883552394483045506522714068664703476821011627686876355402651022564535683362239806391518743101593332884421760663278819690985058816708161654938062877168035704424391616835085247013182709344625166843600102449662223460269470990766748338187408894153107699537315984385726267058326177748160926853741433686291335882693923376125052919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f275 : Closed 5 [⟨53,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [ev f266,ev f265] 175 123964277399789174996478406615106463821465614897320777465517956020210475538812306844083775808000095423849472426871081862798803085956111566043167324360137713918286578719849318710793709637414206219786492420231062406145676043092535395763837936638085151538166118068840466048825665315346613358904421350599198415180669348072786270660176641229437879194125698603008672367607 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f276 : Closed 5 [⟨53,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev f261,ev f263,ev f264] 153 41483154976675504817082749826445972184292843567771659350279586991810009938996352465733039383281079503186003548747713810202212759286457188997944761798378662637911950053462930196963813417114790324874735863279708768021418731086909655412376059509086256343197182755222356565537841199380523694645052409137570151105257160360630215774711625399109111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f277 : Closed 5 [⟨53,4,false⟩,⟨101,2,false⟩] 103 :=
  certifyBlock [ev f260] 191 9861862884594783265530199148713591570485203388091925108764055828021380008213803153234549692381591298049636723615625328328462775373506330425599857366398888433039704860566976328066596080774025091080221591834783831327242491597211814815632844824554459755068257135557055161738321884076455314911470571950946011609473217596036182986783830421687686904798196659581104260872418097074629675845603165879899562551669916151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f278 : Closed 5 [⟨53,4,false⟩] 97 :=
  certifyBlock [ev f259,ev f277,ev f276,ev f275,ev f267,ev f274] 272 12326539494473517502046835473049837063835651917552092662296842066348538455252129399096673787298524642914404052286618964109663744763413467329641516070924916847633166872951642883914583247965015338261322868139496036352060350187880554614531893655640519106907704606939746035599221425438745540125520623521930242333158496898757684861702135993661529407041873974868242708475458725591251089890840538824273156818831021953818545804283470215401236233136653441428453929381646184106624515917891238769281908570050579344176362517863104928069901486858131043066328148990829758739656761805509833161791829808055774199 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f279 : Closed 5 [⟨53,4,false⟩,⟨83,2,false⟩] 89 :=
  certifyBlock [ev f254] 80 11118437017189193867657849168809657062889496608500544611973003775314043588897003895249993940794404851630171353717901897824321697731338703974305649273162682497572718403586761846190172626143028429950517751 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f280 : Closed 5 [⟨53,4,false⟩] 79 :=
  certifyBlock [ev f250,ev f249,ev f279,ev f257,ev f256,ev f278] 273 6257219476258588500957022519123240072312369462090231535294424384656040241423003279119921403760157485479416237849155697308009128583127248092225080584282217977918447151929936975659567175174786761379047262648741897396299628514005303982343856287222072546090919549600980124944381795505259424814631828662813329519984441892818109856791140402902640144486709349303464077260044946473997870624036945215379962443754733811384925002898231173044638427336847391753610390731344655252610177442760157310039365386817147071479711503276982199374390981413762529526998225168858445222875905987420516630332892838478382820343 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f281 : Closed 5 [⟨53,4,false⟩] 71 :=
  certifyBlock [ev f241,ev f227,ev f231,ev f240,ev f246,ev f280] 117 1010185064796778295646369148081056514586917026260808939828027247999573269833628836440706558693453551032634673387602168147293515118949152189656258107496093662298879164227876921206198634782093540575439864694834157709180208246669552155936643821081260633312961790628729806361701656173360836961245528517623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f282 : Closed 5 [⟨53,4,false⟩] 67 :=
  certifyBlock [ev f205,ev f204,ev f210,ev f209,ev f281] 160 1816148716694476642664147822950932958169732103551185681731198293065635444040565015172019305855700851487026702374504011100978219922182734590164809519583685794932038608961070165233220782557346401437255471547127894763610128590484365643681729517183606888616660111947947509745572356736659826085031464308911215360977413214812571602044421197655316115127890012663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f283 : Closed 5 [⟨53,4,false⟩,⟨59,2,false⟩] 61 :=
  certifyBlock [ev f74,ev f73,ev f72,ev f71,ev f70,ev f69,ev f68] 54 276672219225966107158518987749507169224255160837856446954648666359227793634289278945412330691128240391660253063645810657562103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked53 : Closed 5 [⟨53,4,false⟩] 59 :=
  certifyBlock [ev f283,ev f166,ev f176,ev f175,ev f200,ev f282] 181 610140913292486184889435555160671703355133641086523075867840880254738638136348772406549112560252334150435102250601489779457747414592674642791401905589439768899568802386817877274392205651556829603426962718995073175004403115782721082683864253464013659330384558262476135854680843477370041402376882157180960013828219427008678915582942917469310280609300002874689295620513638775914103614770770769954926683607328025591 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c0 : Closed 5 [⟨59,2,true⟩,⟨61,6,false⟩] 397 :=
  certifyBlock [] 284 237103878159924894008170335274938112403588072114954577695086406491903501367246246925718205056270993559286816918544437070822723800611944769090739681423998567160657731872133036813247780226494695257138056267372441666388621205534682253702173517011774390434510133549089349400226917125641517001621105736897996900568371897296071791464140420344859162434301272654142699021417030233217913354789076015268734936119471203043948426437782917853662612257694667966761983294153957789915754380353656235271379344307340304062063369136285087395556673936633459305481712095283712787107408158731136830212250186102616113513036693880417517756846643228936368567560555130832547043088251018829610976502950782897518178531182734139790090864 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨59,2,true⟩,⟨61,4,false⟩] 263 :=
  certifyBlock [ev c0] 249 1129810643567757858433992736769362578117570870244858039328365284797074396842069671952946410011246836891057014996628428753186974625973596651562204289914272301620354094879745589069474567489010423079842791071082362437754625225259967127713137689606173231244932583730068699735543935271354375726155482585130683449774008325436178670870052601754353998580674215970305986432208046052820285934834152831294080520363092306813851279091883005256524227790213891792230411703974106923917961980258323892862677763426676597289287681431854175600529533977031887191703122945567735370554501073896551067094287090167 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,4,true⟩] 159151 :=
  certifyBlock [] 3 69578600726556 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,4,true⟩] 142951 :=
  certifyBlock [ev c2] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,4,true⟩] 126751 :=
  certifyBlock [ev c3] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,4,true⟩] 110551 :=
  certifyBlock [ev c4] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,4,true⟩] 161759 :=
  certifyBlock [] 3 69578598055964 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,4,true⟩] 145559 :=
  certifyBlock [ev c6] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,4,true⟩] 129359 :=
  certifyBlock [ev c7] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,4,true⟩] 113159 :=
  certifyBlock [ev c8] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,4,true⟩] 94079 :=
  certifyBlock [ev c9] 50 91530329987209725943600598810350404457640675671653766736214995142878404302557618801861676218844312233894391 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,6,false⟩] 159611 :=
  certifyBlock [] 3 69578600255516 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,6,false⟩] 143411 :=
  certifyBlock [ev c11] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,6,false⟩] 127211 :=
  certifyBlock [ev c12] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨59,2,true⟩,⟨67,6,true⟩,⟨179,6,false⟩] 111011 :=
  certifyBlock [ev c13] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,6,false⟩] 165317 :=
  certifyBlock [] 3 69578594412572 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,6,false⟩] 149117 :=
  certifyBlock [ev c15] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,6,false⟩] 132917 :=
  certifyBlock [ev c16] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,6,false⟩] 116717 :=
  certifyBlock [ev c17] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨59,2,true⟩,⟨67,8,false⟩,⟨179,6,false⟩] 94079 :=
  certifyBlock [ev c18] 90 1324292452055991163165283776582656866319286482265503495252748090056464168293737215230691622546779624717534841840417655787864716869206302092569402308614814234534095083081210811983651319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨59,2,true⟩,⟨67,6,false⟩,⟨179,6,false⟩] 94079 :=
  certifyBlock [ev c14,ev c19] 74 33244204769480825813291111911746546880422506279647090499630801654005351414035787001657126517419888080839785515642762368601167332880090122694440687428599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨59,2,true⟩,⟨67,4,false⟩] 281 :=
  certifyBlock [] 267 25484272226756073815383840633530295861296347976726359116714972276219098213572032136542428360022614733456190268229777724429109824030346208564562872790086944724797030256127384299097693587298720657610975428331506475865349395853326696909604403661039215335418637982878390561353405322500227220815222342898106581486789774958934666773351342146201210500974574148368404518246547289379569650829532466800036915647612161628935412031476914619479253187024142548274631891038060786788008140751226310437149259916556541657533187124002931964812016336223906616606724777265981412209489221007804126482939496523777192003931990619977662049297376 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨59,2,true⟩,⟨67,4,false⟩] 191 :=
  certifyBlock [ev c21] 260 34863025759922906070087663403982436388870704740581139634090776421155447124588696120698328264958656389602473498912456623087362662160512178529632580902314470538077979885443140441213964808958586211907144379076111317411188887486343667256130406435289540309227282283629598271260952451752128222012734343981590073345531636746809558796595020256874414800163424816512077767733304392465476657145464702951280684504058004236411903652809259010481884692284750493340451722060042547037068806911209448869108168963219865923852858687201089847661583377032284168870703146170167811755263500976631 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨59,2,true⟩,⟨67,4,false⟩,⟨179,4,false⟩] 181 :=
  certifyBlock [ev c5,ev c10,ev c20] 48 11931366373538806705541647259615359522162792175368556311523206603424980890133352512936372922404110555890509303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨59,2,true⟩,⟨71,2,true⟩] 193 :=
  certifyBlock [] 285 91899135791699466213842199430890800995139055092862414167480223036255960608359493645585171209325145553991187030921778500809117044762054258789094957084972050963448930218109870755704363189414539478843778128717442375695195900009123582892835884539035630813264950602024771338600868156979260635589864671640501327482972450932111390792320379519087409645356525902361087949986240369115152507138880072292347868034133699295475279714606168797320006656177506745010378887093625802294764065388618879880620631376063294008195904985266432614215595930254174311052567427638352031054548824714422742667393855534442608518730600738119099199866896334790035081433107873328941765430748397968214789090599280 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨59,2,true⟩,⟨71,4,false⟩] 223 :=
  certifyBlock [] 285 39884461454741537937771053425888668217763128179456287609138401040146449017605134156127957376454670150732612840113421360622378809168975920072766786071645105050258085976995867075918419467237033582990107085405178692135504098577406790024620578431771284128181432725142193706630511860928478433681544672703710298419653463933383762937161660787129337404559384068475850127544111838872911430556012781520951576225462721847104938376681574036678188951488255156473418503665198124643395215564410264294680299514537181931841617367946774133246672887452923539498036399022523003988039076213602268115034246744776167106078792116245379472563394954088303943027707255838293944547565936 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨59,2,true⟩,⟨71,4,false⟩] 157 :=
  certifyBlock [ev c25] 279 44756410633808837862332296625274923896227422656298978153433855281296119224728504843289642405779825304299863813121577601779608920001121738742918840881572584524592513402058637750363775979369709124938175182394973935543427970289854978947379934954648461659033118267099984218416702198892337366465048653361063295233611922582656399015634288302217628057438892556687572269585978521814483070120386617387957477792077953501684134487925461766373409619123198820237117837489808861812762877113768226977509669475008454957051818299661676005122054208475429157461082407882911473185319375941208464212595695820690012822162153007902779212279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨59,2,true⟩,⟨73,4,false⟩] 181 :=
  certifyBlock [] 279 3126880019600402818432086359910179837104417129291530235421379718244237626970735639360908036925520956233040835612860697227409390923427006204225432622783678639257450184056421930001503442392182291267111970562994148487987164010299469343052391715690145848277374635748182198147619905602317606442999693996674377919974244708597520082304450767531915363247210034591473625301051876684692271484764558992503398418754381663440722381180927149774251210002050584110496239230156408067292704615236775625613028018608447725805866442458456236684329178416073563369991881016705398712250085469046462481234468202770421859805647898268053378182939290615824467387529269497479536 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 286093 :=
  certifyBlock [] 3 69578590361628 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 269893 :=
  certifyBlock [ev c28] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 253693 :=
  certifyBlock [ev c29] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 237493 :=
  certifyBlock [ev c30] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 221293 :=
  certifyBlock [ev c31] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 205093 :=
  certifyBlock [ev c32] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 188893 :=
  certifyBlock [ev c33] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨59,2,true⟩,⟨79,8,false⟩,⟨127,8,false⟩] 172693 :=
  certifyBlock [ev c34] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨59,2,true⟩,⟨79,4,false⟩] 157 :=
  certifyBlock [] 287 243666773265161784534847905587867510272320443656607625435640684404894622635695484210226079457618745444425200923711602284677613598604417282577953182503717065398302286267563379911951375294012017636946743236433857479420830143751545659667379137051572842758767723389302249880136363583484086799535662301710347050553246094582801943894145902237389436678231294676111504040520459448384477127676854912165500291376443219456694417612236369341742745705382088179006521440626105587384372355570932787031090905194003807203391914050927437216710888684122118214646472811607430487190635767702396035465529591114854902684979158372994033441823678701098355548818290407088612586996208 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨59,2,true⟩,⟨79,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [ev c35] 56 412382385920466572263749741791008694154475049246469372609952649605054479754304550789223883295203278598036243964155687633729130673682334269628919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨59,2,true⟩,⟨83,4,false⟩] 137 :=
  certifyBlock [] 280 60960654357719317329677330349681281167847332154763059030654964970132535917713912601037605255662041514324305581336580848294169622783564559746863645194578387514857882243198580588018777436118382104581400494845329268551494639483727886059527248400074579706927163357700563036687812406456169511913474649131848846221202094274027548616669021749433863054547294705224196187153576556495005123185826625317940598160063927227400780344501382939683399087549639090924529610761190159122702009773448299776948979833466612663191787525653823209879114111879477809360540129066133276463970948159120353510323115971897813712670148400977332976537423030513695879392 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨59,2,true⟩,⟨97,4,false⟩] 103 :=
  certifyBlock [] 282 8669419335686112795240114712791646607704409683633068317963213989980424683544473036830860191692567293979599411919329735159986246748194660838726401950643720724199932658381327092301304878356891536677141042138933008670700417935166478816521753905070179477640101042521525530818048228425492513943500217458645895327867227677434534309579777957034802996693158466392326939204034355312071126758165308366096182168961005863885645928838511655571572284032744090021076984029665457820251748657755363455134340894731476857136888562848843687874336710978023049476287131120044545066885332995388141311849778059340198646973480223685071866523819115351844592075248 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨59,2,true⟩] 149 :=
  certifyBlock [] 262 8209129563199206726341576900456986082908870851209135819757232419167200711493164828900873827809618069302030982869989525718754562770485521662052151441427330394074638595696173731012660858285150097246293770550934920277718633012460044837594225328743381807771837662892422292783281139317221474074288504111568147864154800306594403546874276827763908772785411157197842456386531570960419036217584319787791456135373606847125195372238914696000251283712243264708645979370716817363329920 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨59,2,true⟩] 131 :=
  certifyBlock [ev c40] 290 72309723210675435916942932469604671902643766240590702576778453441707565027452221284579449019871095123467617368105520687043658304096598599661269492176456212531391537797173848000144770375198963375014537151769197833740849439535485527893091584396864884836879699198937332686028677639543358608456513811670250147844193031384847031915713769409330673186379244401537407553288241619944650229008762095991270917780149623505871458945622476744736258095353569963232794158871681728074362203702760591897941300347909736485869206405472738177294523467380841083335200656624785755235345939130755605212302969537015 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨59,2,true⟩] 113 :=
  certifyBlock [ev c41] 250 30232731829246927207781872478436407044213310590590242973830786270158706816569338233348452955036153294746098471188142484160718174059254534173654766594664810650902686872454367181445493379390296006501441640277728226170719654464305442906072774870431888623034728795296710579009984876887167100909469530602355403309467974332201031369812372249043686991277127383250731830754592229748765256333966911435240924140417825674623898757130832251012780238338546809167343554731080650959234116709590837576914095320469232073689865907853665327361913864169882124791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨59,2,true⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [] 160 127860930888933994179311874243287167893946822446925798718417502986285835299915011969480699428367050514320779831029152528670032293775980641474576710914960651900181040661590240012943676008824209617373140403731409694064169815640837734580148277797438331076480167240277667158917572308217202913094556855402164666724647280693814583507039030352250858882756822923592691748106592 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨59,2,true⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [] 214 2215752103713690347071798110944230905329067265100705493508446997373996104845552212975394234156925549168113318299600162310187245742697499405794075259183701723557330339788728358969014814017927616588266652254385154579608925012440436214905962282889030051511874927853507191280369155525066170628603151562720403364004993462643935413419517569485009383612625863015625057102894706547246090839840875375377555473739244080821673087156385493586439534502248901700186970704465094605141134459120 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨59,2,true⟩,⟨101,2,false⟩] 103 :=
  certifyBlock [] 221 64877260286709843400726797454264351733259564243787333740989764644132473283191632796425361502395188219454394683011144610841661858726289490629236375988889745679701422030618133186420762639987330804811967335164906724255916424416608924407861356717600454635321231678315107429742982310115821065580518395041861822577736937301891756072095997983587141179291935567947173547347846045654122208533758985617670958011454177475287618975285217831963865673207947552671827683235921644548992727798698250435363782902128 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨59,2,true⟩,⟨89,2,false⟩] 97 :=
  certifyBlock [] 285 7184626357622292787886274034547675474762490801261738932563666576629719642369209453688949595176104579563147810420008338522601350980987960899905988023630325109630520480896605762301055520818774264058306172303933575502108270611167206564269586012463904255462958748199358025400302968387245607111564182451920637668668975329998230697529983727665818881610629947520353282956173810016227118782970812313470481529439477080477254406927563608892039399604377147207066668367489896621294688296890689710921328013332000754794088988979744564749727508073187404061821516571555908866363805892020158216363007626445754066027996354791810860043672806940112551075360852399309752063814409486107172591236215648 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨59,2,true⟩] 83 :=
  certifyBlock [ev c38,ev c46,ev c39,ev c45,ev c44,ev c43,ev c42] 284 7081996630724836053490360088781677309102966718834776093770533535967671004346854940704717141528094265175525127940806920890525565616776558496661134528458155649966213705881437585584104727541767509142090019981271116894637419604097842345873125955564273475298348706162263371712137914226618721750605350652645387178650494105528062638877899313289941015228231005740257037780291243890950001088338391127497328561276686157209308143122846700085763243760499115905315453479825126181975415021061008839089694680897563414023637792371275309346822513622274482103214680374609089534636556792279308893302894883322726955812241562788750523483424237519585894913020923383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨59,2,true⟩,⟨73,4,false⟩] 79 :=
  certifyBlock [ev c27] 183 4165098573761660824840187110735004165253669631854377801569248291784968454376843170310505422209530524274307513638661933764127807376022796892291816487707862393997809267433042690674666391541621147783933145066120007805985338975670864127425603823055161338682306899601553731369779189820608095292616159066470898411014405093416658120719637073104214144167262354934779514831939331666564935096507837138190964575162003999654391 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨59,2,true⟩,⟨71,2,false⟩] 73 :=
  certifyBlock [ev c24,ev c26] 144 490626813236446808818399792926124421813449090515345798840121144982996836952777665114794024415013098698980861595088633261163661143426166420825324502018715322322589769162672935506441645472931686039335924759267864649509253312273825244018489027188106682563545783055484859749645574199837063395130105564394908547446443271159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨59,2,true⟩] 67 :=
  certifyBlock [ev c23,ev c22,ev c49,ev c48,ev c37,ev c36,ev c47] 187 1553088076352727234100952182641751524185866608676778165077500871257216126831018299290730647567977086400995069391780918141830118394474964392247792502761631144060072292241767760684748908987675035222279544728071883051940073698249813631045979381845165321668925814544250924665117033595662725166484794094733603049957859979345100278966625854063040466305434650692125132960247156939183086127785747919728724812838086753394406817983991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨59,6,false⟩,⟨61,6,false⟩] 419 :=
  certifyBlock [] 282 46648715299784116794764972362772409506276029245979472007228274690578043255484709877469940552110724227160627566818256834550224933153494794513531170856969387964937812133680720124409562869129385006108602826645430392568394127269139629114478595433318517539661033300782764643610993998106333181156264437467445676528855151663305412953013196690918903443406580287920681081210141552582713205255504495325697042643265075718209779177448863822310404088253253666347673645794639567664714852979795738796483439855470503927986077566638451638500095278384602135666338292171480667115930211256956280498161931167121794541710480288975836527533588112476353363978906899403873229136140793941719502780232171549937004896 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨59,4,false⟩,⟨61,4,false⟩] 271 :=
  certifyBlock [ev c51] 274 31012027759159933362438848208929248004375539418920615747777805450876403648445388058659650038762965004079626924372396987147705871493182545529551863555572383156765760347014780232702515772634782284986529020748577774471573427250983613771008616275691080951624060820396064911387976800525867995398197438350968175502062509791717322475952550205947166171518560389041703958255080572422399966595947557328739959707907392696258961818495909283600259607674317868100823167655162854987561536731344907824632882642321160329007301322434226967237410398528951078204515684826625324905345699522958835598018678258756886846920318738737179724787026299679972301163057224424923950110441975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 319769 :=
  certifyBlock [] 3 69578599055388 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 303569 :=
  certifyBlock [ev c53] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 287369 :=
  certifyBlock [ev c54] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 271169 :=
  certifyBlock [ev c55] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 254969 :=
  certifyBlock [ev c56] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 238769 :=
  certifyBlock [ev c57] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c59 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 222569 :=
  certifyBlock [ev c58] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c60 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 206369 :=
  certifyBlock [ev c59] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c61 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,4,true⟩] 190169 :=
  certifyBlock [ev c60] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c62 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 320881 :=
  certifyBlock [] 3 69578597916700 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c63 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 304681 :=
  certifyBlock [ev c62] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c64 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 288481 :=
  certifyBlock [ev c63] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c65 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 272281 :=
  certifyBlock [ev c64] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c66 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 256081 :=
  certifyBlock [ev c65] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c67 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 239881 :=
  certifyBlock [ev c66] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c68 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 223681 :=
  certifyBlock [ev c67] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c69 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 207481 :=
  certifyBlock [ev c68] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c70 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 191281 :=
  certifyBlock [ev c69] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c71 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,4,true⟩] 173561 :=
  certifyBlock [ev c70] 140 16958466614039207488636944842890942780251031141724878411309570701453495898268405533423492291917704527184044490009133885715300584066147538425806072474473446481244187941722695150337117581412188902127077432531652359038589455217587610786463634077609862939682681029205354482337976494941161411380191366368699602614411767 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c72 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 322001 :=
  certifyBlock [] 3 69578596769820 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c73 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 305801 :=
  certifyBlock [ev c72] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c74 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 289601 :=
  certifyBlock [ev c73] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c75 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 273401 :=
  certifyBlock [ev c74] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c76 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 257201 :=
  certifyBlock [ev c75] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c77 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 241001 :=
  certifyBlock [ev c76] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c78 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 224801 :=
  certifyBlock [ev c77] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c79 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 208601 :=
  certifyBlock [ev c78] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c80 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 192401 :=
  certifyBlock [ev c79] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c81 : Closed 5 [⟨59,8,false⟩,⟨67,6,true⟩,⟨179,6,false⟩] 173599 :=
  certifyBlock [ev c80] 273 132543522167644625120237650470634839543835349901997663453080248368894629193637020050431203054126901283095186840226520762114179177809271356689560995482651555462271914933581624504887453296285763946412196722940647262576369389261612075765887056408309254202574399137509241684430380415128878330570871356371273300230414519331396756992369959119004717363618894538519602925196305761051190027328802264449316597612426700315389608715272012839372723098829481634158805738320533396953531921184915546842077648707143153611860565855101431 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c82 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 322607 :=
  certifyBlock [] 3 69578596149276 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c83 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 306407 :=
  certifyBlock [ev c82] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c84 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 290207 :=
  certifyBlock [ev c83] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c85 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 274007 :=
  certifyBlock [ev c84] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c86 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 257807 :=
  certifyBlock [ev c85] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c87 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 241607 :=
  certifyBlock [ev c86] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c88 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 225407 :=
  certifyBlock [ev c87] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c89 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 209207 :=
  certifyBlock [ev c88] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c90 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 193007 :=
  certifyBlock [ev c89] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c91 : Closed 5 [⟨59,8,false⟩,⟨67,8,false⟩,⟨179,6,false⟩] 173573 :=
  certifyBlock [ev c90] 255 2855423480114092752003384311246470627398009175147511735545680870154521761267240127401851550269733638519433392710437563839514620268593129455895225700232859193210814384386167479321464631597892645712217359228253117628857090840973949659317000086351394839603392066437884056194049991069820520525093426021337817234338844578304419569705252841847579090469372376420309530749261523485324736227014029402534320387163668228309782194230010946320817040597436518970174669048299946460424830638920844853965199455985479066744578551 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c92 : Closed 5 [⟨59,4,false⟩,⟨67,4,false⟩] 277 :=
  certifyBlock [] 288 11943119390267826574959020610304474266156094379544948836774189932602304550360545680209899952723973843855396181203183251330465476103970797696086876997557102388218829117671077515497768703228835508113097509233586365883900864067025206246173037275464579139973282957404234354777799301232996089234732737190642513323228698164629444442649342203399306521822659240614296226396981182699973712553607589856175740848596951917956814082540787664672802137979440659379429170352610795610852556679436788155789690850384103785176558705044684840537114168660351775848891695015090469744151323752775448447609424317352622001318223634787836451359837231536252568326018281900399146450417210563606879883243294303200 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c93 : Closed 5 [⟨59,4,false⟩,⟨67,4,false⟩] 229 :=
  certifyBlock [ev c92] 239 1525702849187011997437670354551099448499259199203494872546125446724256175403269771865752885584156034135263658107843560816149705741064568437149885184780693991694309881869749058074931237831093865883378301143483669240710323911806268535294100500501676278296721813465764401287192773966895626035593301624019979258081069883230134765708746120903227674947106329933169046310970019606792241974091517934123209188116698372881305447826050366921249774771159594373629332756794452299939448846730491580868635291428447289847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c94 : Closed 5 [⟨59,4,false⟩,⟨67,4,false⟩] 181 :=
  certifyBlock [ev c93] 277 68227275838720043811761570379492177767146985345568354716152456703280570922377919412447735869567671724408590394125868548097570665445795430255242901017073033521177095889252023180572844066347746083993081740349630522318675191909136756751018423414184740922800032329643449519853721192706934764003530246604680775827243627011216166110122745495327850292605422818974920547850657543880428569611225999871075923553315260760198665438119056974786924005053751749585920069152469486933950745840102626704444457209299337792797174544331691119970518343468202804161065609090409118144450068075993390933296529047978108269068791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c95 : Closed 5 [⟨59,4,false⟩,⟨71,2,true⟩] 229 :=
  certifyBlock [] 260 2796094779645664125987047902017332100336242323287781118673399358007290665162724120332106939678769550637898156806228562585612789672038564776308788136270178635303522042498551351125826517501691820124765129719424990102212259228865396418054945489879568341025161720664222306230992437359049387416452446232581323154075332935233437941592689431971531893271031235221492359994881767052373932908544348010120933324769734008076522850810869120669362611212338287398031516353050517810318658645938281059464522725740198718115530581423444660841456960108053094727044135244223772379944744911643480799529558384 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c96 : Closed 5 [⟨59,4,false⟩,⟨71,4,false⟩] 229 :=
  certifyBlock [] 268 7274710596873272235725284641129271490103207614506920205471040503489177438567642767209462296774712155619821320659973271250094155696293713122202837841830645622131557416358591224659060542394791117205569924057098218711279397083374030638999073037374738027640733399787698861330408373987106538239831653657087089709857136573311509405499542122670966421035427165425172114503593365897256719571761074418984566975589490231293742864199176335615588711649915716864940054280098669867829591298090500869172788382995808284802378125024272623484792679060416542700713533069577966315432248554774751262310784927464264948024863818976016884208 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c97 : Closed 5 [⟨59,4,false⟩,⟨71,4,false⟩] 181 :=
  certifyBlock [ev c96] 280 1144663743864954203410574972966529992935615282459460123579876842693379838675207160651323007301732284535266162802782698229721500758382943199809032158794517473923788317085488935197324809548549651354879804296858556172312735030947390523253111127608066778314035580838765953140805750450486966539510657650486724310206661453242260630549754654943818177004351259958523050793340672698240477650767789780350499287445351799486755649544358894778743925192233895407809685157544234508317799285249775696100973462169613087305091629993118845511717151429552710596613864316918160818419612377498463498670406012562690383185377369489911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c98 : Closed 5 [⟨59,4,false⟩,⟨71,2,true⟩] 157 :=
  certifyBlock [ev c95] 278 1365739564612026360465623377055000656369168469965790321982273512738753131924541591809157175930787859931560914870224627309836297708411265545954975250719206415947554627979841646935665720342096531864740587380222006981072872508763430938987348499175986200309456854930159406833409365031995782954864268590351446405012822507091792647724815647880409832834696825857479669569975726868439653949978437828069659797439580839106808368167582036721057945604162691030099657845105869492098008938377463360133912414535460950188726213868150772573994917881398483769084882664203676837396656024077050092131181428201819072000860428397937143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c99 : Closed 5 [⟨59,4,false⟩,⟨73,4,false⟩] 191 :=
  certifyBlock [] 281 256666868717467879429914109354221995740044893637052769565643849655916950829213648008521993892396603783675280295224601014717200515581925726746341314048438566493900904262107712827162598316766787635302422629239349423173401299963559761888562487985731998695566208433690316288694724952179749865068109316678166780943086140584898036003679130039868931576499579145526479114958832471306197356247682276486594446028626683598471686184031550133723711936866607762331145950915651567949981729570252221846758366907324171026274414589361550559417393321390294215579283022865019622082220840202919872190162747126117901162459862212669001431485214951604394179938092237168 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c100 : Closed 5 [⟨59,10,false⟩,⟨79,10,false⟩,⟨127,8,false⟩] 659003 :=
  certifyBlock [] 4 74709445688439225047036 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c101 : Closed 5 [⟨59,10,false⟩,⟨79,10,false⟩,⟨127,8,false⟩] 642803 :=
  certifyBlock [ev c100] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c102 : Closed 5 [⟨59,10,false⟩,⟨79,10,false⟩,⟨127,8,false⟩] 626603 :=
  certifyBlock [ev c101] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c103 : Closed 5 [⟨59,10,false⟩,⟨79,10,false⟩,⟨127,8,false⟩] 610403 :=
  certifyBlock [ev c102] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c104 : Closed 5 [⟨59,4,false⟩,⟨79,4,false⟩] 163 :=
  certifyBlock [] 284 2469757474397109426502334736963004004445698973593746909239838402632464449384701183347731657174152512108900969753493035116618803153126478166050131161900535204568961241946303027347586599550499611368994893963235829202113479546840374897082591031998856749339945300400142266725386275298821384608049922800806445697947877226452405367904536110955540385546705917185206241393815947957032371630253135762911604983071701868138540742188198263538805587866106087777335791728203766458381966358647518462362868307011590861100467988048350833763261485934233747536606617993338440511109965810441279097503468227247618105935761053206198003151984514283104454556596704966615417414140400 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c105 : Closed 5 [⟨59,4,false⟩,⟨79,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [ev c103] 111 745586964393764748808563081496006212671646755432424843487639276285456256748235525152877253421990395442339936469417307829779426555804608588076187692654453752938458824110759392923981975083732044610061654764125954848940273558455306575143582459902841381367 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c106 : Closed 5 [⟨59,4,false⟩,⟨83,4,false⟩] 139 :=
  certifyBlock [] 287 1563278675279592193479251171902362483580713049480576911952227383147745756573585315175451423044098656487075120617957302445755676396124990557461077981281774282892167421700728727719212168675499307544058404141130476089708545803443164929530418829245055536476666390533115928761000173536432742490541763483797359867716017607229091278665627270567401940234863497450101020325930266769815098813446792673911693160398687363413168233397119203199030518781784928963720360899376759436228419893835368818279223725338684817637050056627176798150189607112295911399830413078675397071331984199949036947610675856830027072639553327428649030135957539709505145998205894571180272 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c107 : Closed 5 [⟨59,4,false⟩,⟨89,4,false⟩] 127 :=
  certifyBlock [] 275 2000629297934895964427413963751025061613845381904592789476254345405178593213576099080285679964795038120401724805067437813377032161721986230212863087985931839516379755445521742778070445882565294642452353832893196798418425349394565232785425617421118962571808783542526276677377218974847255732182789943282122503159613993147520919331233245918738201124061679348543632863970529145837010947312398210058314652983854897654336820479760220782705996997083805997174147844898401285922498986564574024828103081140290379806536316086842907057475447497354571783102242743388896472019498302157200233249229539303353618996082150526823672331391681622880 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c108 : Closed 5 [⟨59,4,false⟩,⟨97,4,false⟩] 107 :=
  certifyBlock [] 286 7853506832031801801286026281137864166245902564856892754569100501987022894763201907974273832537687760244324553396546256948061804683872033665874666129256635476736434078644797270118260454045203625022748663047002241576862849981594076970432009896265089149994583373138786752074353692744177718788504682017989864610950139068011113441072196722861080063215050021246837683483444753904346127893812637444624796594226062677953074487291542109927959591786255169497412306874797655934141896982214220852794331288087112752581036383026074089676635556930967501166851609386542419941851542813503000952108427565370070235618066927830884663836217311464115659539759809008 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c109 : Closed 5 [⟨59,4,false⟩,⟨101,4,false⟩] 107 :=
  certifyBlock [] 288 30081589969196324133607219444466316676314709139316302067527884926814881628276633032881274433659587440151186363836983509638215792194387028328706488862851184136388797961601101189774278700432911589789590689641263230079800546682290047767460173632503913303809061335603341593838658266893445371731765558991076048343500370470560630031951610978137481879348166676102811558630949679150665111168631090830046854177696617134911513799170901665396086824471570687979030165947886889102212768374956031912015112708267591298021692157306541990884687595361415323857419875046291509736810011668580658307221478549622030171507274444824015460715742636022059652559782256 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c110 : Closed 5 [⟨59,4,false⟩] 149 :=
  certifyBlock [] 279 5203154009070388526594391662513238224854743993900305510765774196130574759991388993626333680236466281696574417407112899135567102468837351086868003008716172929814605412120509131617326545106750160838543225479689839635552913603014655253284271786884338499615065658264818090323897838228688317978660516045793616833890202135042969784639561792294329769277132029854570875331714268939332666874639090748579364954398006777039577072352024378278365139606937852478252302952661415709727070713838278566143995422860927872 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c111 : Closed 5 [⟨59,4,false⟩] 131 :=
  certifyBlock [ev c110] 274 27852692240358514154015727179500870943713958110770395533902983721942881339223569804419253142539868070551444698331568250035303277236173648732143840439776763645657350764230912834617243436595434213062418539029320600833858561384321628613938660169617409643805699960201739163372082484892398916719202204707786481135851836850002859609035718011833906979685803500079415916965044312492867539046279071914565023449084660623889528174770687321354473589193803815811024440829683844303038650267358794222931594809959351296455498218173037318792506693357930560002042444843450871 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c112 : Closed 5 [⟨59,4,false⟩] 113 :=
  certifyBlock [ev c111] 260 21574798372999221387525008830576465095896833570292238931198778345180772119522503382168923383972364303873624088961165669047485714364754784346054097739400097528281676196757229006289782849798934532266178943089902057080551941240291422497230574583517013044035011801041735571100176057711054281252230335588970059905736321697396626685201572032280683401159298436667735336921557692360548699208626239813128731792685223750168508564307827470036975200509783713943602926024136598232842707608582294370300179204229501880953922714734286824800315404176019339613469911496111941478744345297424461970251973111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c113 : Closed 5 [⟨59,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [] 238 7298093421170195186846360271317286412397276389118682189974072487622167930752112531665022499224186844125779254978384048921710130197450290531726975691087135044546843018891854944770186514340053250496882433579350837107487705907617117692413373469959738026525062778042886435793038099727568182945664860143502108879017604746487075237001406702829482313219573559391379623794077783278716044820032987388496762609731866795921760323062002875129434973987365685814297169722166444248776014214492573258682234431972755492602592288767767826381957951840 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c114 : Closed 5 [⟨59,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [] 252 138410382968390390686381819004649516879076078473716795000398366217481003681558149231036942421424053300206477533538114724265035788199470310579384634266054777672002956639863687037723723606672986415975800889495971346775589423175518644024282618489140071593665704494099576163970991324920831158519256219783178068141270834311899710077206483316692802840519583350762977489045318069994634585691015232135271714279208997496129983681877544500004005275934637882891892398711369729531652723856803035138489728422130876902029204194150107262607461932619907473624578842508107343041053040 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c115 : Closed 5 [⟨59,4,false⟩] 97 :=
  certifyBlock [ev c108,ev c109,ev c114,ev c113,ev c112] 271 4201697610135426444735570857776277024517001993187914606137602646992994163890243369100691317412644812072037846533950486259279540578153646671012712412929470489163068414544950926668006528093604781106614736328517252211301787990886632267650859947755921692502258658977948328953990167344260042375199538131797643980426064098400042670776224239544361564766784589562219437230051778283678548095189043359165424784886172788980392735754257031665647413844014166116603328693855682992612688220021471595923790977955157869971073710016218344950270472433804792718498469507799447367268244481537913333318729281550777771430761545751476415535715087058808454646263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c116 : Closed 5 [⟨59,4,false⟩] 83 :=
  certifyBlock [ev c106,ev c107,ev c115] 205 1480330126273002108557180689125514993537014154360395013713019881271235106717349370166117554837804470239727639078010421342977371691832706163415867131266348695869241168579808481137282207248731698032937256032134756525464158911645660367437267215737951314706978577698295357649762485233121010037033329167856926084663956108065673757594838270837921679999180430169559288727548889651947230222711520908090177815743460804842129411623454178150671901091882487 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c117 : Closed 5 [⟨59,4,false⟩,⟨73,4,false⟩] 79 :=
  certifyBlock [ev c99] 174 2132111603818362416660827628166323572428831818621889344482180231665217498906700344822233392976029575524788487902517898255873692858140339896357628911882630071399767730624757326781433477077725380733325321895725502208277425497398643056752354261091657067875307941720560036438926975527260236710753658918979279431709039398179608357687870057075438630681471068308247455411085722694681632433859679303341710335296946849748058615 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c118 : Closed 5 [⟨59,4,false⟩,⟨71,2,false⟩] 73 :=
  certifyBlock [ev c98,ev c97] 170 1651961653740384311904351959693995332382297459202459598920724951995538714769169885893130436224921692272892590957079020198564737927939133135241385249113312419807929691118418159966501430743812762146906099111967547282521263383473560101139983651593227357320484784732950533434899779995955535946734712498130302685737762133074824719323454122441426267482534853239285314253464888283402227385335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c119 : Closed 5 [⟨59,4,false⟩,⟨67,4,false⟩] 71 :=
  certifyBlock [ev c61,ev c71,ev c81,ev c91,ev c94] 234 27508406064204676525160862412990106561690023111582227343594329886780236079021173193800789792224485238674688440591462726156111356006350327603660217022810771804391030344643297545073093503969871074772997592062639478002571222327514200671763008979725362512521791003242543690535209376159911189010179929780622932289608261616205600288591218617006274393391978673891346108597662853861611165220678386477392229008237972513666453327865539774751324765587293072102236590877689506398475038010301942780052351809667131895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c120 : Closed 5 [⟨59,4,false⟩,⟨61,4,false⟩] 67 :=
  certifyBlock [ev c52] 150 8014502186800289157304097945618843708250349318723582244113798687866921786530702364743586348568438128750882102389173526304374601475520547837085106697165559170938514775329111923414771744977745519574699153259333601240711278305830425801271725073342063696107553738495643723531731559384572323076960896972929323454873804025079365257413352020322255351 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c121 : Closed 5 [⟨59,4,false⟩] 61 :=
  certifyBlock [ev c120,ev c119,ev c118,ev c117,ev c105,ev c104,ev c116] 161 32315276530830754137195643822197739599022974170581113162686795456025369553058769766589896949601260700310608711010548030622859959602387351124204008012891236444866252491319531830875735342774067532165585217593659900015302182461731586054151860097745304612646075693243703400618358771944509438337255942683875665106330212866991650670746309451408558888870347746525032846671082470721114151411088536575185710583 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨59,2,false⟩] 61 :=
  certifyBlock [ev c1,ev c50,ev c121] 77 81646497312760258656573598278853914732590148725735485577619916050224537068935162875356590368566329483294586352679534187142574686738756245589264174815586774549596162942455 (by decide +kernel)

end FivePrimeCofactor59

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro m odd card lb pd a b e n3 _ _ _ _ _ _ _ _ _ _ _ _ eq
  have av : ∀ q, FivePrimeCofactor59.Forbidden q → ¬ q ∣ ArithmeticFunction.sigma 1 (m^2) := by
    intro q hq
    rcases hq with h | ⟨qp, gt, test⟩
    · exact h.symm ▸ n3
    · exact e q qp gt test
  by_cases hit : 53 ∣ m
  · exact FivePrimeCofactor59.initial (p := 53) (len := 2) odd card (by norm_num)
      (by decide) hit lb a b av eq (by decide +kernel) FivePrimeCofactor59.checked53
  have lb59 : ∀ p : ℕ, p.Prime → p ∣ m → 59 ≤ p := by
    intro p hp pd
    have lo := lb p hp pd
    by_contra! lt
    have hi : p ≤ 58 := by omega
    interval_cases p
    · exact hit pd
    all_goals revert hp; decide
  obtain ⟨q, qp, qd, ql⟩ := pd
  have le := lb59 q qp qd
  have hq : q = 59 := by omega
  subst q
  exact FivePrimeCofactor59.initial (p := 59) (len := 0) odd card (by norm_num)
    (by decide) qd lb59 a b av eq (by decide +kernel) FivePrimeCofactor59.checked
