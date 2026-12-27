import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Six prime factors in the cofactor, least prime 79 or 83.

* Original question, part 1: https://mathoverflow.net/questions/235576
  (formalized by @mgv27, R3 by @bigdegenenergy).
* The cofactor equation and congruence conditions come from the reductions,
  with the final split by @jacobtop-tcg:
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean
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

Most large sweeps use a separate argument. Write s/u for the upper
product so far, normalized by 27/26. Set d = u-s, t = dp-u. The last
two primes p and q satisfy t*(q-1)+D = sp with 0 < D and a uniform
upper bound on tD. Thus sp/t = s/d + su/(dt) is very close to an
even integer. On each block we approximate its scaled values from
below by a polynomial in the binomial basis, with an upper bound on
the remainder (series_sound). The vector of values fits into fields
of 184 bits each. A bit test marks possible near-integers in parallel
(mark_sound), after which probes_sound lets us test individual
candidates. All calculations, including the packed sieve, are verified
in the Lean kernel.
-/




namespace SixPrimeCofactor83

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
private theorem pr113 : Nat.Prime 113 := by norm_num
private theorem pr127 : Nat.Prime 127 := by norm_num
private theorem pr139 : Nat.Prime 139 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr163 : Nat.Prime 163 := by norm_num
private theorem pr197 : Nat.Prime 197 := by norm_num
private theorem pr199 : Nat.Prime 199 := by norm_num
private theorem pr211 : Nat.Prime 211 := by norm_num
private theorem pr271 : Nat.Prime 271 := by norm_num
private theorem pr281 : Nat.Prime 281 := by norm_num
private theorem pr307 : Nat.Prime 307 := by norm_num
private theorem pr379 : Nat.Prime 379 := by norm_num
private theorem pr401 : Nat.Prime 401 := by norm_num
private theorem pr439 : Nat.Prime 439 := by norm_num
private theorem pr449 : Nat.Prime 449 := by norm_num
private theorem pr461 : Nat.Prime 461 := by norm_num
private theorem pr487 : Nat.Prime 487 := by norm_num
private theorem pr547 : Nat.Prime 547 := by norm_num
private theorem pr571 : Nat.Prime 571 := by norm_num
private theorem pr631 : Nat.Prime 631 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr727 : Nat.Prime 727 := by norm_num
private theorem pr751 : Nat.Prime 751 := by norm_num
private theorem pr811 : Nat.Prime 811 := by norm_num
private theorem pr881 : Nat.Prime 881 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr1051 : Nat.Prime 1051 := by norm_num
private theorem pr1087 : Nat.Prime 1087 := by norm_num
private theorem pr1291 : Nat.Prime 1291 := by norm_num
private theorem pr1301 : Nat.Prime 1301 := by norm_num
private theorem pr1543 : Nat.Prime 1543 := by norm_num
private theorem pr1579 : Nat.Prime 1579 := by norm_num
private theorem pr1699 : Nat.Prime 1699 := by norm_num
private theorem pr2083 : Nat.Prime 2083 := by norm_num
private theorem pr2141 : Nat.Prime 2141 := by norm_num
private theorem pr2647 : Nat.Prime 2647 := by norm_num
private theorem pr3067 : Nat.Prime 3067 := by norm_num
private theorem pr3389 : Nat.Prime 3389 := by norm_num
private theorem pr3691 : Nat.Prime 3691 := by norm_num
private theorem pr3739 : Nat.Prime 3739 := by norm_num
private theorem pr3907 : Nat.Prime 3907 := by norm_num
private theorem pr3931 : Nat.Prime 3931 := by norm_num
private theorem pr4051 : Nat.Prime 4051 := by norm_num
private theorem pr5023 : Nat.Prime 5023 := by norm_num
private theorem pr5503 : Nat.Prime 5503 := by norm_num
private theorem pr5647 : Nat.Prime 5647 := by norm_num
private theorem pr5741 : Nat.Prime 5741 := by norm_num
private theorem pr6079 : Nat.Prime 6079 := by norm_num
private theorem pr6221 : Nat.Prime 6221 := by norm_num
private theorem pr6763 : Nat.Prime 6763 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr8431 : Nat.Prime 8431 := by norm_num
private theorem pr8803 : Nat.Prime 8803 := by norm_num
private theorem pr8933 : Nat.Prime 8933 := by norm_num
private theorem pr8971 : Nat.Prime 8971 := by norm_num
private theorem pr9631 : Nat.Prime 9631 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr12583 : Nat.Prime 12583 := by norm_num
private theorem pr12967 : Nat.Prime 12967 := by norm_num
private theorem pr13003 : Nat.Prime 13003 := by norm_num
private theorem pr13567 : Nat.Prime 13567 := by norm_num
private theorem pr14071 : Nat.Prime 14071 := by norm_num
private theorem pr15919 : Nat.Prime 15919 := by norm_num
private theorem pr16481 : Nat.Prime 16481 := by norm_num
private theorem pr17911 : Nat.Prime 17911 := by norm_num
private theorem pr26839 : Nat.Prime 26839 := by norm_num
private theorem pr27919 : Nat.Prime 27919 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr48907 : Nat.Prime 48907 := by norm_num
private theorem pr53551 : Nat.Prime 53551 := by norm_num
private theorem pr57787 : Nat.Prime 57787 := by norm_num
private theorem pr62081 : Nat.Prime 62081 := by norm_num
private theorem pr62189 : Nat.Prime 62189 := by norm_num
private theorem pr63113 : Nat.Prime 63113 := by norm_num
private theorem pr79531 : Nat.Prime 79531 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr103231 : Nat.Prime 103231 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨31,pr31⟩,⟨37,pr37⟩] (by decide +kernel)
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr125539 : Nat.Prime 125539 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr1733 : Nat.Prime 1733 := by norm_num
private theorem pr138641 : Nat.Prime 138641 := certify 3 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨1733,pr1733⟩] (by decide +kernel)
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr142591 : Nat.Prime 142591 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr1669 : Nat.Prime 1669 := by norm_num
private theorem pr150211 : Nat.Prime 150211 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨1669,pr1669⟩] (by decide +kernel)
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr479 : Nat.Prime 479 := by norm_num
private theorem pr158071 : Nat.Prime 158071 := certify 6 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨479,pr479⟩] (by decide +kernel)
private theorem pr6427 : Nat.Prime 6427 := by norm_num
private theorem pr192811 : Nat.Prime 192811 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨6427,pr6427⟩] (by decide +kernel)
private theorem pr2657 : Nat.Prime 2657 := by norm_num
private theorem pr212561 : Nat.Prime 212561 := certify 3 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨2657,pr2657⟩] (by decide +kernel)
private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr299861 : Nat.Prime 299861 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨29,pr29⟩,⟨47,pr47⟩] (by decide +kernel)
private theorem pr1069 : Nat.Prime 1069 := by norm_num
private theorem pr352771 : Nat.Prime 352771 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨1069,pr1069⟩] (by decide +kernel)
private theorem pr11813 : Nat.Prime 11813 := by norm_num
private theorem pr354391 : Nat.Prime 354391 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11813,pr11813⟩] (by decide +kernel)
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr739 : Nat.Prime 739 := by norm_num
private theorem pr376891 : Nat.Prime 376891 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨739,pr739⟩] (by decide +kernel)
private theorem pr521 : Nat.Prime 521 := by norm_num
private theorem pr415759 : Nat.Prime 415759 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨521,pr521⟩] (by decide +kernel)
private theorem pr677 : Nat.Prime 677 := by norm_num
private theorem pr459007 : Nat.Prime 459007 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨113,pr113⟩,⟨677,pr677⟩] (by decide +kernel)
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr701 : Nat.Prime 701 := by norm_num
private theorem pr492103 : Nat.Prime 492103 := certify 23 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨701,pr701⟩] (by decide +kernel)
private theorem pr263 : Nat.Prime 263 := by norm_num
private theorem pr569659 : Nat.Prime 569659 := certify 2 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨19,pr19⟩,⟨263,pr263⟩] (by decide +kernel)
private theorem pr28541 : Nat.Prime 28541 := by norm_num
private theorem pr570821 : Nat.Prime 570821 := certify 2 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨28541,pr28541⟩] (by decide +kernel)
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr579883 : Nat.Prime 579883 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨127,pr127⟩,⟨761,pr761⟩] (by decide +kernel)
private theorem pr773 : Nat.Prime 773 := by norm_num
private theorem pr598303 : Nat.Prime 598303 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨773,pr773⟩] (by decide +kernel)
private theorem pr857 : Nat.Prime 857 := by norm_num
private theorem pr735307 : Nat.Prime 735307 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨857,pr857⟩] (by decide +kernel)
private theorem pr89 : Nat.Prime 89 := by norm_num
private theorem pr317 : Nat.Prime 317 := by norm_num
private theorem pr1184947 : Nat.Prime 1184947 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨89,pr89⟩,⟨317,pr317⟩] (by decide +kernel)
private theorem pr1097 : Nat.Prime 1097 := by norm_num
private theorem pr1204507 : Nat.Prime 1204507 := certify 5 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨61,pr61⟩,⟨1097,pr1097⟩] (by decide +kernel)
private theorem pr311 : Nat.Prime 311 := by norm_num
private theorem pr1371511 : Nat.Prime 1371511 := certify 13 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨311,pr311⟩] (by decide +kernel)
private theorem pr1181 : Nat.Prime 1181 := by norm_num
private theorem pr1395943 : Nat.Prime 1395943 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨197,pr197⟩,⟨1181,pr1181⟩] (by decide +kernel)
private theorem pr1193 : Nat.Prime 1193 := by norm_num
private theorem pr1424443 : Nat.Prime 1424443 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨199,pr199⟩,⟨1193,pr1193⟩] (by decide +kernel)
private theorem pr1217 : Nat.Prime 1217 := by norm_num
private theorem pr1482307 : Nat.Prime 1482307 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨29,pr29⟩,⟨1217,pr1217⟩] (by decide +kernel)
private theorem pr191 : Nat.Prime 191 := by norm_num
private theorem pr463 : Nat.Prime 463 := by norm_num
private theorem pr1768661 : Nat.Prime 1768661 := certify 2 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨191,pr191⟩,⟨463,pr463⟩] (by decide +kernel)
private theorem pr229 : Nat.Prime 229 := by norm_num
private theorem pr1373 : Nat.Prime 1373 := by norm_num
private theorem pr1886503 : Nat.Prime 1886503 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨229,pr229⟩,⟨1373,pr1373⟩] (by decide +kernel)
private theorem pr45971 : Nat.Prime 45971 := by norm_num
private theorem pr1930783 : Nat.Prime 1930783 := certify 5 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨45971,pr45971⟩] (by decide +kernel)
private theorem pr557 : Nat.Prime 557 := by norm_num
private theorem pr2389531 : Nat.Prime 2389531 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨557,pr557⟩] (by decide +kernel)
private theorem pr593 : Nat.Prime 593 := by norm_num
private theorem pr2573621 : Nat.Prime 2573621 := certify 2 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨593,pr593⟩] (by decide +kernel)
private theorem pr1709 : Nat.Prime 1709 := by norm_num
private theorem pr2922391 : Nat.Prime 2922391 := certify 17 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨1709,pr1709⟩] (by decide +kernel)
private theorem pr1973 : Nat.Prime 1973 := by norm_num
private theorem pr3894703 : Nat.Prime 3894703 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨47,pr47⟩,⟨1973,pr1973⟩] (by decide +kernel)
private theorem pr71 : Nat.Prime 71 := by norm_num
private theorem pr2129 : Nat.Prime 2129 := by norm_num
private theorem pr4534771 : Nat.Prime 4534771 := certify 13 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨71,pr71⟩,⟨2129,pr2129⟩] (by decide +kernel)
private theorem pr13873 : Nat.Prime 13873 := by norm_num
private theorem pr5049773 : Nat.Prime 5049773 := certify 2 23 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨13873,pr13873⟩] (by decide +kernel)
private theorem pr2273 : Nat.Prime 2273 := by norm_num
private theorem pr5168803 : Nat.Prime 5168803 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨379,pr379⟩,⟨2273,pr2273⟩] (by decide +kernel)
private theorem pr2309 : Nat.Prime 2309 := by norm_num
private theorem pr5333791 : Nat.Prime 5333791 := certify 12 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨2309,pr2309⟩] (by decide +kernel)
private theorem pr233 : Nat.Prime 233 := by norm_num
private theorem pr5529091 : Nat.Prime 5529091 := certify 2 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨113,pr113⟩,⟨233,pr233⟩] (by decide +kernel)
private theorem pr8537 : Nat.Prime 8537 := by norm_num
private theorem pr6812527 : Nat.Prime 6812527 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨8537,pr8537⟩] (by decide +kernel)
private theorem pr2789 : Nat.Prime 2789 := by norm_num
private theorem pr7781311 : Nat.Prime 7781311 := certify 21 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨31,pr31⟩,⟨2789,pr2789⟩] (by decide +kernel)
private theorem pr3041 : Nat.Prime 3041 := by norm_num
private theorem pr9250723 : Nat.Prime 9250723 := certify 11 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨3041,pr3041⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr3989 : Nat.Prime 3989 := by norm_num
private theorem pr15916111 : Nat.Prime 15916111 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨3989,pr3989⟩] (by decide +kernel)
private theorem pr4157 : Nat.Prime 4157 := by norm_num
private theorem pr17284807 : Nat.Prime 17284807 := certify 10 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨4157,pr4157⟩] (by decide +kernel)
private theorem pr823 : Nat.Prime 823 := by norm_num
private theorem pr19587401 : Nat.Prime 19587401 := certify 3 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨17,pr17⟩,⟨823,pr823⟩] (by decide +kernel)
private theorem pr2099 : Nat.Prime 2099 := by norm_num
private theorem pr21472771 : Nat.Prime 21472771 := certify 13 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨31,pr31⟩,⟨2099,pr2099⟩] (by decide +kernel)
private theorem pr67271 : Nat.Prime 67271 := by norm_num
private theorem pr22199431 : Nat.Prime 22199431 := certify 7 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨67271,pr67271⟩] (by decide +kernel)
private theorem pr28463 : Nat.Prime 28463 := by norm_num
private theorem pr33301711 : Nat.Prime 33301711 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨28463,pr28463⟩] (by decide +kernel)
private theorem pr46499 : Nat.Prime 46499 := by norm_num
private theorem pr33851273 : Nat.Prime 33851273 := certify 3 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨46499,pr46499⟩] (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 := by norm_num
private theorem pr39449441 : Nat.Prime 39449441 := certify 7 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨79,pr79⟩,⟨3121,pr3121⟩] (by decide +kernel)
private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr6761 : Nat.Prime 6761 := by norm_num
private theorem pr45717883 : Nat.Prime 45717883 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨23,pr23⟩,⟨6761,pr6761⟩] (by decide +kernel)
private theorem pr157 : Nat.Prime 157 := by norm_num
private theorem pr150721 : Nat.Prime 150721 := certify 31 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨157,pr157⟩] (by decide +kernel)
private theorem pr51245141 : Nat.Prime 51245141 := certify 2 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨150721,pr150721⟩] (by decide +kernel)
private theorem pr53 : Nat.Prime 53 := by norm_num
private theorem pr3852677 : Nat.Prime 3852677 := certify 3 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨17,pr17⟩,⟨53,pr53⟩,⟨1069,pr1069⟩] (by decide +kernel)
private theorem pr77053541 : Nat.Prime 77053541 := certify 2 27 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨3852677,pr3852677⟩] (by decide +kernel)
private theorem pr109 : Nat.Prime 109 := by norm_num
private theorem pr146940067 : Nat.Prime 146940067 := certify 3 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨109,pr109⟩,⟨823,pr823⟩] (by decide +kernel)
private theorem pr1013 : Nat.Prime 1013 := by norm_num
private theorem pr160479461 : Nat.Prime 160479461 := certify 2 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨89,pr89⟩,⟨89,pr89⟩,⟨1013,pr1013⟩] (by decide +kernel)
private theorem pr131 : Nat.Prime 131 := by norm_num
private theorem pr52951 : Nat.Prime 52951 := by norm_num
private theorem pr208097431 : Nat.Prime 208097431 := certify 6 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨131,pr131⟩,⟨52951,pr52951⟩] (by decide +kernel)
private theorem pr1195723 : Nat.Prime 1195723 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr251101831 : Nat.Prime 251101831 := certify 6 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨1195723,pr1195723⟩] (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := by norm_num
private theorem pr262209281 : Nat.Prime 262209281 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨127,pr127⟩,⟨1613,pr1613⟩] (by decide +kernel)
private theorem pr2053 : Nat.Prime 2053 := by norm_num
private theorem pr4691 : Nat.Prime 4691 := by norm_num
private theorem pr539314889 : Nat.Prime 539314889 := certify 3 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨2053,pr2053⟩,⟨4691,pr4691⟩] (by decide +kernel)
private theorem pr269 : Nat.Prime 269 := by norm_num
private theorem pr613 : Nat.Prime 613 := by norm_num
private theorem pr604842197 : Nat.Prime 604842197 := certify 2 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨131,pr131⟩,⟨269,pr269⟩,⟨613,pr613⟩] (by decide +kernel)
private theorem pr141941 : Nat.Prime 141941 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨47,pr47⟩,⟨151,pr151⟩] (by decide +kernel)
private theorem pr851647 : Nat.Prime 851647 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨141941,pr141941⟩] (by decide +kernel)
private theorem pr647251721 : Nat.Prime 647251721 := certify 3 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨851647,pr851647⟩] (by decide +kernel)
private theorem pr743 : Nat.Prime 743 := by norm_num
private theorem pr126311 : Nat.Prime 126311 := certify 23 17 [⟨2,pr2⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨743,pr743⟩] (by decide +kernel)
private theorem pr875335231 : Nat.Prime 875335231 := certify 7 30 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨126311,pr126311⟩] (by decide +kernel)
private theorem pr467 : Nat.Prime 467 := by norm_num
private theorem pr43052731 : Nat.Prime 43052731 := certify 2 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨439,pr439⟩,⟨467,pr467⟩] (by decide +kernel)
private theorem pr1205476469 : Nat.Prime 1205476469 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨43052731,pr43052731⟩] (by decide +kernel)
private theorem pr149 : Nat.Prime 149 := by norm_num
private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr1394714501 : Nat.Prime 1394714501 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨97,pr97⟩,⟨149,pr149⟩,⟨193,pr193⟩] (by decide +kernel)
private theorem pr7103 : Nat.Prime 7103 := by norm_num
private theorem pr1706822489 : Nat.Prime 1706822489 := certify 15 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨613,pr613⟩,⟨7103,pr7103⟩] (by decide +kernel)
private theorem pr179 : Nat.Prime 179 := by norm_num
private theorem pr264871 : Nat.Prime 264871 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨109,pr109⟩] (by decide +kernel)
private theorem pr94823819 : Nat.Prime 94823819 := certify 2 27 [⟨2,pr2⟩,⟨179,pr179⟩,⟨264871,pr264871⟩] (by decide +kernel)
private theorem pr1896476381 : Nat.Prime 1896476381 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨94823819,pr94823819⟩] (by decide +kernel)
private theorem pr577 : Nat.Prime 577 := by norm_num
private theorem pr12073 : Nat.Prime 12073 := by norm_num
private theorem pr111457937 : Nat.Prime 111457937 := certify 3 27 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨577,pr577⟩,⟨12073,pr12073⟩] (by decide +kernel)
private theorem pr2229158741 : Nat.Prime 2229158741 := certify 3 32 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨111457937,pr111457937⟩] (by decide +kernel)
private theorem pr445589 : Nat.Prime 445589 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨19,pr19⟩,⟨41,pr41⟩] (by decide +kernel)
private theorem pr891179 : Nat.Prime 891179 := certify 2 20 [⟨2,pr2⟩,⟨445589,pr445589⟩] (by decide +kernel)
private theorem pr5576998183 : Nat.Prime 5576998183 := certify 6 33 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨149,pr149⟩,⟨891179,pr891179⟩] (by decide +kernel)
private theorem pr277 : Nat.Prime 277 := by norm_num
private theorem pr7673 : Nat.Prime 7673 := by norm_num
private theorem pr5908670381 : Nat.Prime 5908670381 := certify 2 33 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨139,pr139⟩,⟨277,pr277⟩,⟨7673,pr7673⟩] (by decide +kernel)
private theorem pr167 : Nat.Prime 167 := by norm_num
private theorem pr33893 : Nat.Prime 33893 := by norm_num
private theorem pr474503 : Nat.Prime 474503 := certify 5 19 [⟨2,pr2⟩,⟨7,pr7⟩,⟨33893,pr33893⟩] (by decide +kernel)
private theorem pr8875104113 : Nat.Prime 8875104113 := certify 3 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨167,pr167⟩,⟨474503,pr474503⟩] (by decide +kernel)
private theorem pr337 : Nat.Prime 337 := by norm_num
private theorem pr12936304421 : Nat.Prime 12936304421 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨41,pr41⟩,⟨277,pr277⟩,⟨337,pr337⟩] (by decide +kernel)
private theorem pr137 : Nat.Prime 137 := by norm_num
private theorem pr223037 : Nat.Prime 223037 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨37,pr37⟩,⟨137,pr137⟩] (by decide +kernel)
private theorem pr17396887 : Nat.Prime 17396887 := certify 6 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨223037,pr223037⟩] (by decide +kernel)
private theorem pr15100497917 : Nat.Prime 15100497917 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨17396887,pr17396887⟩] (by decide +kernel)
private theorem pr373 : Nat.Prime 373 := by norm_num
private theorem pr13913 : Nat.Prime 13913 := by norm_num
private theorem pr19408913261 : Nat.Prime 19408913261 := certify 2 35 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨17,pr17⟩,⟨373,pr373⟩,⟨13913,pr13913⟩] (by decide +kernel)
private theorem pr397 : Nat.Prime 397 := by norm_num
private theorem pr15761 : Nat.Prime 15761 := by norm_num
private theorem pr24903325661 : Nat.Prime 24903325661 := certify 2 35 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨199,pr199⟩,⟨397,pr397⟩,⟨15761,pr15761⟩] (by decide +kernel)
private theorem pr173 : Nat.Prime 173 := by norm_num
private theorem pr37226181521 : Nat.Prime 37226181521 := certify 15 36 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨173,pr173⟩,⟨439,pr439⟩,⟨557,pr557⟩] (by decide +kernel)
private theorem pr457 : Nat.Prime 457 := by norm_num
private theorem pr4177 : Nat.Prime 4177 := by norm_num
private theorem pr43713558101 : Nat.Prime 43713558101 := certify 2 36 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨229,pr229⟩,⟨457,pr457⟩,⟨4177,pr4177⟩] (by decide +kernel)
private theorem pr431 : Nat.Prime 431 := by norm_num
private theorem pr1567117 : Nat.Prime 1567117 := certify 6 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨101,pr101⟩,⟨431,pr431⟩] (by decide +kernel)
private theorem pr1708157531 : Nat.Prime 1708157531 := certify 2 31 [⟨2,pr2⟩,⟨5,pr5⟩,⟨109,pr109⟩,⟨1567117,pr1567117⟩] (by decide +kernel)
private theorem pr215227848907 : Nat.Prime 215227848907 := certify 2 38 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨1708157531,pr1708157531⟩] (by decide +kernel)
private theorem pr27917 : Nat.Prime 27917 := by norm_num
private theorem pr240769 : Nat.Prime 240769 := certify 29 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨19,pr19⟩] (by decide +kernel)
private theorem pr282305023267 : Nat.Prime 282305023267 := certify 2 39 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨27917,pr27917⟩,⟨240769,pr240769⟩] (by decide +kernel)
private theorem pr502628805631 : Nat.Prime 502628805631 := certify 3 39 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨89,pr89⟩,⟨373,pr373⟩,⟨8011,pr8011⟩] (by decide +kernel)
private theorem pr919 : Nat.Prime 919 := by norm_num
private theorem pr714060279761 : Nat.Prime 714060279761 := certify 7 40 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨23,pr23⟩,⟨37,pr37⟩,⟨101,pr101⟩,⟨113,pr113⟩,⟨919,pr919⟩] (by decide +kernel)
private theorem pr967 : Nat.Prime 967 := by norm_num
private theorem pr7193 : Nat.Prime 7193 := by norm_num
private theorem pr875296605041 : Nat.Prime 875296605041 := certify 3 40 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨967,pr967⟩,⟨7193,pr7193⟩] (by decide +kernel)
private theorem pr1009 : Nat.Prime 1009 := by norm_num
private theorem pr39157 : Nat.Prime 39157 := by norm_num
private theorem pr1037517185381 : Nat.Prime 1037517185381 := certify 11 40 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨101,pr101⟩,⟨1009,pr1009⟩,⟨39157,pr39157⟩] (by decide +kernel)
private theorem pr1129 : Nat.Prime 1129 := by norm_num
private theorem pr637321 : Nat.Prime 637321 := certify 7 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨47,pr47⟩,⟨113,pr113⟩] (by decide +kernel)
private theorem pr1626150024341 : Nat.Prime 1626150024341 := certify 7 41 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨113,pr113⟩,⟨1129,pr1129⟩,⟨637321,pr637321⟩] (by decide +kernel)
private theorem pr38671 : Nat.Prime 38671 := by norm_num
private theorem pr1191453511 : Nat.Prime 1191453511 := certify 6 31 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨79,pr79⟩,⟨38671,pr38671⟩] (by decide +kernel)
private theorem pr1834838406941 : Nat.Prime 1834838406941 := certify 2 41 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨1191453511,pr1191453511⟩] (by decide +kernel)
private theorem pr7351 : Nat.Prime 7351 := by norm_num
private theorem pr11016462577051 : Nat.Prime 11016462577051 := certify 2 44 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨103,pr103⟩,⟨149,pr149⟩,⟨7351,pr7351⟩] (by decide +kernel)
private theorem pr1367 : Nat.Prime 1367 := by norm_num
private theorem pr2617 : Nat.Prime 2617 := by norm_num
private theorem pr7154879 : Nat.Prime 7154879 := certify 7 23 [⟨2,pr2⟩,⟨1367,pr1367⟩,⟨2617,pr2617⟩] (by decide +kernel)
private theorem pr12035021629289 : Nat.Prime 12035021629289 := certify 3 44 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨613,pr613⟩,⟨7154879,pr7154879⟩] (by decide +kernel)
private theorem pr587 : Nat.Prime 587 := by norm_num
private theorem pr929 : Nat.Prime 929 := by norm_num
private theorem pr239 : Nat.Prime 239 := by norm_num
private theorem pr487561 : Nat.Prime 487561 := certify 11 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨239,pr239⟩] (by decide +kernel)
private theorem pr29778361446737 : Nat.Prime 29778361446737 := certify 3 45 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨587,pr587⟩,⟨929,pr929⟩,⟨487561,pr487561⟩] (by decide +kernel)
private theorem pr349 : Nat.Prime 349 := by norm_num
private theorem pr2143 : Nat.Prime 2143 := by norm_num
private theorem pr121453 : Nat.Prime 121453 := certify 6 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨29,pr29⟩,⟨349,pr349⟩] (by decide +kernel)
private theorem pr1812169199976451 : Nat.Prime 1812169199976451 := certify 19 51 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨349,pr349⟩,⟨2143,pr2143⟩,⟨121453,pr121453⟩] (by decide +kernel)
private theorem pr70687 : Nat.Prime 70687 := by norm_num
private theorem pr9619414659135667 : Nat.Prime 9619414659135667 := certify 7 54 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨373,pr373⟩,⟨461,pr461⟩,⟨571,pr571⟩,⟨70687,pr70687⟩] (by decide +kernel)
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr941 : Nat.Prime 941 := by norm_num
private theorem pr1093 : Nat.Prime 1093 := by norm_num
private theorem pr695023534042345747 : Nat.Prime 695023534042345747 := certify 2 60 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨73,pr73⟩,⟨157,pr157⟩,⟨577,pr577⟩,⟨811,pr811⟩,⟨941,pr941⟩,⟨1093,pr1093⟩] (by decide +kernel)
private theorem pr1117 : Nat.Prime 1117 := by norm_num
private theorem pr59467 : Nat.Prime 59467 := by norm_num
private theorem pr1246573 : Nat.Prime 1246573 := certify 5 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨31,pr31⟩,⟨1117,pr1117⟩] (by decide +kernel)
private theorem pr1944052625982187267 : Nat.Prime 1944052625982187267 := certify 3 61 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨43,pr43⟩,⟨1117,pr1117⟩,⟨59467,pr59467⟩,⟨1246573,pr1246573⟩] (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

set_option maxHeartbeats 2000000 in
private def banned : List {q : ℕ // Forbidden q} :=
  [⟨39449441, forbid 26 pr39449441 (by decide +kernel)⟩,
   ⟨281, forbid 9 pr281 (by decide +kernel)⟩,
   ⟨3, Or.inl rfl⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨8011, forbid 13 pr8011 (by decide +kernel)⟩,
   ⟨691, forbid 10 pr691 (by decide +kernel)⟩,
   ⟨502628805631, forbid 39 pr502628805631 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨10303, forbid 14 pr10303 (by decide +kernel)⟩,
   ⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨15100497917, forbid 34 pr15100497917 (by decide +kernel)⟩,
   ⟨10332211, forbid 24 pr10332211 (by decide +kernel)⟩,
   ⟨29, forbid 5 pr29 (by decide +kernel)⟩,
   ⟨211, forbid 8 pr211 (by decide +kernel)⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨113, forbid 7 pr113 (by decide +kernel)⟩,
   ⟨991, forbid 10 pr991 (by decide +kernel)⟩,
   ⟨262209281, forbid 28 pr262209281 (by decide +kernel)⟩,
   ⟨101, forbid 7 pr101 (by decide +kernel)⟩,
   ⟨8933, forbid 14 pr8933 (by decide +kernel)⟩,
   ⟨41, forbid 6 pr41 (by decide +kernel)⟩,
   ⟨11016462577051, forbid 44 pr11016462577051 (by decide +kernel)⟩,
   ⟨1205476469, forbid 31 pr1205476469 (by decide +kernel)⟩,
   ⟨30103, forbid 15 pr30103 (by decide +kernel)⟩,
   ⟨127, forbid 7 pr127 (by decide +kernel)⟩,
   ⟨1394714501, forbid 31 pr1394714501 (by decide +kernel)⟩,
   ⟨22199431, forbid 25 pr22199431 (by decide +kernel)⟩,
   ⟨251101831, forbid 28 pr251101831 (by decide +kernel)⟩,
   ⟨215227848907, forbid 38 pr215227848907 (by decide +kernel)⟩,
   ⟨197, forbid 8 pr197 (by decide +kernel)⟩,
   ⟨63113, forbid 16 pr63113 (by decide +kernel)⟩,
   ⟨1087, forbid 11 pr1087 (by decide +kernel)⟩,
   ⟨151, forbid 8 pr151 (by decide +kernel)⟩,
   ⟨5908670381, forbid 33 pr5908670381 (by decide +kernel)⟩,
   ⟨727, forbid 10 pr727 (by decide +kernel)⟩,
   ⟨86143, forbid 17 pr86143 (by decide +kernel)⟩,
   ⟨17911, forbid 15 pr17911 (by decide +kernel)⟩,
   ⟨27919, forbid 15 pr27919 (by decide +kernel)⟩,
   ⟨1051, forbid 11 pr1051 (by decide +kernel)⟩,
   ⟨875335231, forbid 30 pr875335231 (by decide +kernel)⟩,
   ⟨604842197, forbid 30 pr604842197 (by decide +kernel)⟩,
   ⟨12936304421, forbid 34 pr12936304421 (by decide +kernel)⟩,
   ⟨1812169199976451, forbid 51 pr1812169199976451 (by decide +kernel)⟩,
   ⟨19408913261, forbid 35 pr19408913261 (by decide +kernel)⟩,
   ⟨16481, forbid 15 pr16481 (by decide +kernel)⟩,
   ⟨24903325661, forbid 35 pr24903325661 (by decide +kernel)⟩,
   ⟨8971, forbid 14 pr8971 (by decide +kernel)⟩,
   ⟨15919, forbid 14 pr15919 (by decide +kernel)⟩,
   ⟨1768661, forbid 21 pr1768661 (by decide +kernel)⟩,
   ⟨1706822489, forbid 31 pr1706822489 (by decide +kernel)⟩,
   ⟨37226181521, forbid 36 pr37226181521 (by decide +kernel)⟩,
   ⟨2083, forbid 12 pr2083 (by decide +kernel)⟩,
   ⟨43713558101, forbid 36 pr43713558101 (by decide +kernel)⟩,
   ⟨5741, forbid 13 pr5741 (by decide +kernel)⟩,
   ⟨571, forbid 10 pr571 (by decide +kernel)⟩,
   ⟨9619414659135667, forbid 54 pr9619414659135667 (by decide +kernel)⟩,
   ⟨881, forbid 10 pr881 (by decide +kernel)⟩,
   ⟨449, forbid 9 pr449 (by decide +kernel)⟩,
   ⟨2573621, forbid 22 pr2573621 (by decide +kernel)⟩,
   ⟨13567, forbid 14 pr13567 (by decide +kernel)⟩,
   ⟨282305023267, forbid 39 pr282305023267 (by decide +kernel)⟩,
   ⟨21472771, forbid 25 pr21472771 (by decide +kernel)⟩,
   ⟨539314889, forbid 30 pr539314889 (by decide +kernel)⟩,
   ⟨208097431, forbid 28 pr208097431 (by decide +kernel)⟩,
   ⟨751, forbid 10 pr751 (by decide +kernel)⟩,
   ⟨6763, forbid 13 pr6763 (by decide +kernel)⟩,
   ⟨77053541, forbid 27 pr77053541 (by decide +kernel)⟩,
   ⟨1834838406941, forbid 41 pr1834838406941 (by decide +kernel)⟩,
   ⟨547, forbid 10 pr547 (by decide +kernel)⟩,
   ⟨163, forbid 8 pr163 (by decide +kernel)⟩,
   ⟨631, forbid 10 pr631 (by decide +kernel)⟩,
   ⟨2229158741, forbid 32 pr2229158741 (by decide +kernel)⟩,
   ⟨415759, forbid 19 pr415759 (by decide +kernel)⟩,
   ⟨53551, forbid 16 pr53551 (by decide +kernel)⟩,
   ⟨3931, forbid 12 pr3931 (by decide +kernel)⟩,
   ⟨212561, forbid 18 pr212561 (by decide +kernel)⟩,
   ⟨3389, forbid 12 pr3389 (by decide +kernel)⟩,
   ⟨3691, forbid 12 pr3691 (by decide +kernel)⟩,
   ⟨5049773, forbid 23 pr5049773 (by decide +kernel)⟩,
   ⟨192811, forbid 18 pr192811 (by decide +kernel)⟩,
   ⟨459007, forbid 19 pr459007 (by decide +kernel)⟩,
   ⟨33851273, forbid 26 pr33851273 (by decide +kernel)⟩,
   ⟨492103, forbid 19 pr492103 (by decide +kernel)⟩,
   ⟨103231, forbid 17 pr103231 (by decide +kernel)⟩,
   ⟨487, forbid 9 pr487 (by decide +kernel)⟩,
   ⟨401, forbid 9 pr401 (by decide +kernel)⟩,
   ⟨19587401, forbid 25 pr19587401 (by decide +kernel)⟩,
   ⟨51245141, forbid 26 pr51245141 (by decide +kernel)⟩,
   ⟨8875104113, forbid 34 pr8875104113 (by decide +kernel)⟩,
   ⟨160479461, forbid 28 pr160479461 (by decide +kernel)⟩,
   ⟨3907, forbid 12 pr3907 (by decide +kernel)⟩,
   ⟨1930783, forbid 21 pr1930783 (by decide +kernel)⟩,
   ⟨62081, forbid 16 pr62081 (by decide +kernel)⟩,
   ⟨579883, forbid 20 pr579883 (by decide +kernel)⟩,
   ⟨647251721, forbid 30 pr647251721 (by decide +kernel)⟩,
   ⟨598303, forbid 20 pr598303 (by decide +kernel)⟩,
   ⟨570821, forbid 20 pr570821 (by decide +kernel)⟩,
   ⟨4051, forbid 12 pr4051 (by decide +kernel)⟩,
   ⟨12035021629289, forbid 44 pr12035021629289 (by decide +kernel)⟩,
   ⟨271, forbid 9 pr271 (by decide +kernel)⟩,
   ⟨3067, forbid 12 pr3067 (by decide +kernel)⟩,
   ⟨461, forbid 9 pr461 (by decide +kernel)⟩,
   ⟨146940067, forbid 28 pr146940067 (by decide +kernel)⟩,
   ⟨2647, forbid 12 pr2647 (by decide +kernel)⟩,
   ⟨735307, forbid 20 pr735307 (by decide +kernel)⟩,
   ⟨299861, forbid 19 pr299861 (by decide +kernel)⟩,
   ⟨714060279761, forbid 40 pr714060279761 (by decide +kernel)⟩,
   ⟨5503, forbid 13 pr5503 (by decide +kernel)⟩,
   ⟨3739, forbid 12 pr3739 (by decide +kernel)⟩,
   ⟨8431, forbid 14 pr8431 (by decide +kernel)⟩,
   ⟨29778361446737, forbid 45 pr29778361446737 (by decide +kernel)⟩,
   ⟨811, forbid 10 pr811 (by decide +kernel)⟩,
   ⟨695023534042345747, forbid 60 pr695023534042345747 (by decide +kernel)⟩,
   ⟨5023, forbid 13 pr5023 (by decide +kernel)⟩,
   ⟨875296605041, forbid 40 pr875296605041 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨1184947, forbid 21 pr1184947 (by decide +kernel)⟩,
   ⟨103, forbid 7 pr103 (by decide +kernel)⟩,
   ⟨2141, forbid 12 pr2141 (by decide +kernel)⟩,
   ⟨5576998183, forbid 33 pr5576998183 (by decide +kernel)⟩,
   ⟨1037517185381, forbid 40 pr1037517185381 (by decide +kernel)⟩,
   ⟨14071, forbid 14 pr14071 (by decide +kernel)⟩,
   ⟨6221, forbid 13 pr6221 (by decide +kernel)⟩,
   ⟨1301, forbid 11 pr1301 (by decide +kernel)⟩,
   ⟨1896476381, forbid 31 pr1896476381 (by decide +kernel)⟩,
   ⟨439, forbid 9 pr439 (by decide +kernel)⟩,
   ⟨5529091, forbid 23 pr5529091 (by decide +kernel)⟩,
   ⟨1291, forbid 11 pr1291 (by decide +kernel)⟩,
   ⟨1371511, forbid 21 pr1371511 (by decide +kernel)⟩,
   ⟨33301711, forbid 25 pr33301711 (by decide +kernel)⟩,
   ⟨1204507, forbid 21 pr1204507 (by decide +kernel)⟩,
   ⟨379, forbid 9 pr379 (by decide +kernel)⟩,
   ⟨1944052625982187267, forbid 61 pr1944052625982187267 (by decide +kernel)⟩,
   ⟨1626150024341, forbid 41 pr1626150024341 (by decide +kernel)⟩,
   ⟨138641, forbid 18 pr138641 (by decide +kernel)⟩,
   ⟨62189, forbid 16 pr62189 (by decide +kernel)⟩,
   ⟨1395943, forbid 21 pr1395943 (by decide +kernel)⟩,
   ⟨6812527, forbid 23 pr6812527 (by decide +kernel)⟩,
   ⟨1424443, forbid 21 pr1424443 (by decide +kernel)⟩,
   ⟨8803, forbid 14 pr8803 (by decide +kernel)⟩,
   ⟨354391, forbid 19 pr354391 (by decide +kernel)⟩,
   ⟨376891, forbid 19 pr376891 (by decide +kernel)⟩,
   ⟨3894703, forbid 22 pr3894703 (by decide +kernel)⟩,
   ⟨6079, forbid 13 pr6079 (by decide +kernel)⟩,
   ⟨1886503, forbid 21 pr1886503 (by decide +kernel)⟩,
   ⟨1482307, forbid 21 pr1482307 (by decide +kernel)⟩,
   ⟨125539, forbid 17 pr125539 (by decide +kernel)⟩,
   ⟨1699, forbid 11 pr1699 (by decide +kernel)⟩,
   ⟨142591, forbid 18 pr142591 (by decide +kernel)⟩,
   ⟨158071, forbid 18 pr158071 (by decide +kernel)⟩,
   ⟨199, forbid 8 pr199 (by decide +kernel)⟩,
   ⟨139, forbid 8 pr139 (by decide +kernel)⟩,
   ⟨26839, forbid 15 pr26839 (by decide +kernel)⟩,
   ⟨12583, forbid 14 pr12583 (by decide +kernel)⟩,
   ⟨2922391, forbid 22 pr2922391 (by decide +kernel)⟩,
   ⟨57787, forbid 16 pr57787 (by decide +kernel)⟩,
   ⟨48907, forbid 16 pr48907 (by decide +kernel)⟩,
   ⟨1543, forbid 11 pr1543 (by decide +kernel)⟩,
   ⟨150211, forbid 18 pr150211 (by decide +kernel)⟩,
   ⟨5168803, forbid 23 pr5168803 (by decide +kernel)⟩,
   ⟨9631, forbid 14 pr9631 (by decide +kernel)⟩,
   ⟨2389531, forbid 22 pr2389531 (by decide +kernel)⟩,
   ⟨5333791, forbid 23 pr5333791 (by decide +kernel)⟩,
   ⟨17284807, forbid 25 pr17284807 (by decide +kernel)⟩,
   ⟨352771, forbid 19 pr352771 (by decide +kernel)⟩,
   ⟨5647, forbid 13 pr5647 (by decide +kernel)⟩,
   ⟨67, forbid 7 pr67 (by decide +kernel)⟩,
   ⟨79531, forbid 17 pr79531 (by decide +kernel)⟩,
   ⟨7781311, forbid 23 pr7781311 (by decide +kernel)⟩,
   ⟨15916111, forbid 24 pr15916111 (by decide +kernel)⟩,
   ⟨12967, forbid 14 pr12967 (by decide +kernel)⟩,
   ⟨4534771, forbid 23 pr4534771 (by decide +kernel)⟩,
   ⟨45717883, forbid 26 pr45717883 (by decide +kernel)⟩,
   ⟨1579, forbid 11 pr1579 (by decide +kernel)⟩,
   ⟨307, forbid 9 pr307 (by decide +kernel)⟩,
   ⟨569659, forbid 20 pr569659 (by decide +kernel)⟩,
   ⟨13003, forbid 14 pr13003 (by decide +kernel)⟩,
   ⟨9250723, forbid 24 pr9250723 (by decide +kernel)⟩]

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

private def ValidExp (p e : ℕ) : Prop :=
  Even e ∧ ∀ q, Forbidden q → ¬ q ∣ geom p e

private def basicExp (p : ℕ) : ℕ := if p%3 = 1 ∨ p%7 = 2 ∨ p%7 = 4 then 4 else 2

/- The first row at small p can skip several exponents at once.
   The table contains tentative lower bounds. Proof follows blocks_sound. -/
private def extraExp (p : ℕ) : ℕ :=
  if p ≤ 1200 then Nat.mul 2 (Nat.mod (Nat.shiftRight 4868380083587321808629878689372769438786557943077902969627838927438832377311486562565481862065033649891447492346584103935720069626131288677113030459622098095899778498575426485946928082096495139253309313719560648389450600555705507839970963865619404151691365927371967568090709102515878363224705971093185493901378526307394486326937894653735774021849689752736125805774690790450186484145729576607079591690054205985480816068164675297199780774335890738146709486821153961698431263332654619043615880620028310154258118669098279702015911967147385951300635862137260145860465457500317577186150372967208778574881002098541144609219092824129232931665110046763593994205327993279067064537013533186478278088745690167436377883073979139590007510910005412020036650525109787273088508265049217492198103051769277537957239091991994464137539143115035485580796526447598658642476561761903917832126875938587421025417755566939124203249236302336077621961284755561449459592815960232647821533209449108758285910178503337333128430389297182440092300588528901192827386108998859258260940668702202330328437114164740096 (Nat.mul 3 p)) 8) else 0

private def firstExp (p : ℕ) : ℕ := max (extraExp p) (basicExp p)

private theorem base_two (p : ℕ) : 2 ≤ basicExp p := by
  unfold basicExp
  split <;> omega

private theorem first_two (p : ℕ) : 2 ≤ firstExp p :=
  (base_two p).trans (le_max_right ..)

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
  length : rs.length + ps.length = 6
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
    (free : rs.length < 6 ∨ (rs.any (fun r => !r.fixed)) = true)
    (h : upper rs * tailUpper lo (6-rs.length) < C) : Closed skip rs lo := by
  intro f ps m
  have len : ps.length = 6-rs.length := by have := m.length; omega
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

private def small1621 : ℕ := 874668816045302256668342967374790805726782944704144391206581984207575525086321432209989461298142496994401751150508848974297433038412724391367328370764534678704873189592176917401217793677385940700747386049883895871034155374722903763393689454674794409138937488460781591095512327346425716699913456944024915367
private theorem gcd1621 {p : ℕ} (hp : p.Prime) (lt : 1621 < p) : Nat.gcd p small1621 = 1 := by
  let s : List ℕ := [787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 983, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1307, 1321, 1327, 1361, 1367, 1373, 1399, 1409, 1439, 1447, 1451, 1453, 1459, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1597, 1601, 1609, 1619, 1621]
  rw [show small1621 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small4099 : ℕ := 14844327912486206783574095634091557152873812531424954936599445597256463576767766158760766628790178273325174372179452969626823568999174913853207680396853982335249831273462536574175153502872350092901841460172361179280429278552018854749742096066580064407667090300198000599961506822060678455475393924184384333643121452953298340618819382320760113
private theorem gcd4099 {p : ℕ} (hp : p.Prime) (lt : 4099 < p) : Nat.gcd p small4099 = 1 := by
  let s : List ℕ := [1627, 1637, 1663, 1693, 1697, 1709, 1721, 1747, 1753, 1783, 1787, 1789, 1801, 1823, 1847, 1861, 1871, 1873, 1877, 1879, 1889, 1907, 1931, 1951, 1973, 2011, 2027, 2039, 2087, 2111, 2131, 2153, 2161, 2179, 2207, 2221, 2237, 2251, 2273, 2281, 2287, 2309, 2339, 2341, 2347, 2351, 2383, 2389, 2441, 2477, 2521, 2549, 2591, 2633, 2647, 2657, 2659, 2683, 2693, 2699, 2707, 2711, 2767, 2797, 2801, 2819, 2833, 2897, 2927, 2953, 3001, 3011, 3037, 3049, 3079, 3167, 3187, 3229, 3259, 3271, 3301, 3323, 3389, 3391, 3461, 3623, 3631, 3637, 3671, 3697, 3719, 3733, 3803, 3863, 3881, 3943, 4019, 4051, 4073, 4099]
  rw [show small4099 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small140333 : ℕ := 540219070313421430013015359244814477381887452249503744539524901823483606493123566385119519526654268881408070338238820180311390052221344475322114830803945865354693185257891764133755577466475748066208542936450250363293560954264176004048172022034800060736048201
private theorem gcd140333 {p : ℕ} (hp : p.Prime) (lt : 140333 < p) : Nat.gcd p small140333 = 1 := by
  let s : List ℕ := [4127, 4129, 4211, 4283, 4423, 4463, 4583, 4637, 4643, 4931, 5003, 5023, 5107, 5113, 5153, 5261, 5431, 5471, 5501, 5981, 6007, 6101, 6359, 6361, 6569, 6689, 6763, 6907, 7109, 7541, 7727, 8429, 8521, 9067, 9161, 9257, 9749, 10111, 10691, 11353, 11527, 11743, 12037, 14479, 14929, 14939, 16619, 16741, 17027, 17791, 19301, 19913, 20543, 23557, 25229, 29137, 32831, 34877, 43499, 60259, 66863, 69697, 106187, 140333]
  rw [show small140333 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 4099 && (
    Nat.gcd p small1621 != 1 ||
    Nat.gcd p small4099 != 1)) ||
    (p > 140333 && (Nat.gcd p small140333 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 140333
  · simp [oddComposite, composite_false hp, gcd1621 hp (by omega), gcd4099 hp (by omega), gcd140333 hp (by omega)]
  by_cases e : p > 4099
  · simp [oddComposite, h, composite_false hp, gcd1621 hp (by omega), gcd4099 hp (by omega)]
  · simp [oddComposite, h, e, composite_false hp]

private def pattern (r n : ℕ) : ℕ := (2^(r*n)-1)/(2^r-1)
private def hits (a r n : ℕ) : ℕ :=
  let j := ((r - a%r)*((r+1)/2))%r
  pattern r (n/r+1) <<< j

private def masks (a n : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => hits a r n ||| masks a n rs

private def params : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773]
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

private def slowGap (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => oddComposite (a+2*k) && slowGap a k

private def firstOdd (a : ℕ) := a + (if a % 2 = 0 then 1 else 0)
private def afterGap (a len : ℕ) := firstOdd a + 2*len

private theorem slowGap_sound {a q len : ℕ} (verified : slowGap (firstOdd a) len = true)
    (lo : a ≤ q) (hi : q < afterGap a len) (hp : q.Prime) (odd : q % 2 = 1) : False := by
  have ho : firstOdd a % 2 = 1 := by unfold firstOdd; split <;> omega
  have le : firstOdd a ≤ q := by unfold firstOdd; split <;> omega
  unfold afterGap at hi
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [slowGap, Bool.and_eq_true] at verified
    by_cases h : q = firstOdd a + 2*k
    · rw [← h, oddComposite_false hp] at verified
      simp at verified
    · exact ih verified.2 (by omega)

private def checkOddGap (a len : ℕ) : Bool :=
  if a+2*len ≤ 16385 then
    Nat.beq (Nat.mod (Nat.shiftRight shortMask (Nat.div a 2)) (Nat.shiftLeft 1 len)) 0
  else slowGap a len

private theorem gap_sound {a q len : ℕ} (verified : checkOddGap (firstOdd a) len = true)
    (lo : a ≤ q) (hi : q < afterGap a len) (hp : q.Prime) (odd : q % 2 = 1) : False := by
  have ho : firstOdd a % 2 = 1 := by unfold firstOdd; split <;> omega
  have le : firstOdd a ≤ q := by unfold firstOdd; split <;> omega
  unfold checkOddGap at verified
  split at verified
  next top =>
    unfold afterGap at hi
    have eq := Nat.eq_of_beq_eq_true verified
    change (shortMask >>> (firstOdd a/2)) % (1 <<< len) = 0 at eq
    rw [Nat.shiftLeft_eq,one_mul] at eq
    let i := (q-firstOdd a)/2
    have pk : 1+2*(i+firstOdd a/2) = q := by unfold i; omega
    have il : i < len := by unfold i; omega
    have ml : i+firstOdd a/2 < 8192 := by omega
    have h : Nat.Prime (1+2*(i+firstOdd a/2)) := pk.symm ▸ hp
    have c : (cover params).testBit (i+firstOdd a/2) = false := cover_sound h (by decide +kernel)
    have hit : ((shortMask >>> (firstOdd a/2)) % 2^len).testBit i = true := by
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, shortMask_ok, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, il, ml, c, decide_true, Bool.true_and, Bool.xor_false,
        Nat.add_comm (firstOdd a/2) i]
    simp [eq] at hit
  next => exact slowGap_sound verified lo hi hp odd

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
    have qexp : primeRatio q 1 ≤ primeRatio q (f q) := primeRatio_mono hp.two_le (by have := first_two q; omega)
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
    (narrow lo l m v || composite v && restTest lo l m 11 (Nat.sub v 2))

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
  have test : 26*h < 27*b ∧ restTest lo l m 12 v = true := by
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

private def excluded (p e bits : ℕ) : Bool :=
  let i := (bits >>> (p*9/2)) % 512
  if h : i < banned.length then geom p e % banned[i].val == 0 else false

private theorem excluded_sound {p e bits a : ℕ} (ha : ValidExp p a)
    (ok : excluded p e bits = true) : a ≠ e := by
  rintro rfl
  simp only [excluded] at ok
  split at ok
  next h => exact ha.2 _ (banned[(bits >>> (p*9/2)) % 512]'h).property (Nat.dvd_of_mod_eq_zero (eq_of_beq ok))
  next => contradiction

private def testExp (p : ℕ) : Bool :=
  let x := extraExp p
  decide (x ≤ 10) &&
  (decide (x ≤ 2) || decide (2 < basicExp p) || excluded p 2 11804063157052492827659976211545337724867373299494995582357123323417827087329765179503262845843044914037355374168567468252975797871852442783822640747599235041063927910317384181604528871716477078441318708989826076617723690586049698401462400164343479408934011544641197876356125371215784051170313618049202949699915415761317957409548207884959753506927392769145206579530924284753751779328473512035509841412692193502220705981333209971658609661743661849824920607245881046854323194782804255487409465254590883357888090940758714217400750006156967574923325555496618115375642204171792970035727429563217905417950824835860295947348980399383323933723342659492079547139754010869421731105497294564005558908015134577459405313525248436087263747481284871573082580543009952724539700196059853083504106538275723442429074807344074833807257463467226497601848779338017377704879364100098224847946720186693589272699898014779439863193835129651677526158400092102797952401941506819101663003187976487010766246930219962248745684965791688677945973442198707388373589951475133234492355153296494420989215609443167777793053914823472831556904241124635208736023687309830613649524385127727539143277668873557983569838978759056153737287597130949553590823987754055539047356223043896607626672976051964598253943174623019711266833471090237569717023192531609214422649470606952042215211529908352373897270623981934978706416436701168060751097030077564260373726053843240040158492807475097723436511708948638380866755026137300380708214938880902466768411797721220956560567663149834947481574898566961943808618156824750800688373591190764233049839779489377807489714603000070144) &&
  (decide (x ≤ 4) || excluded p 4 47140801083055987602919619119542118592103170286493214777956321036735339286194088717179509231626711690854619442256989691329823188418830612567450496282261368522614735587398673291095347601330123034216803044003256465130968594810290723341872595410514271930625921372388608569485455778113027705039927224682595243887852048958908659317931582033665555021705298702486657914857728693583217236689018719026917558696945702440854292809926997207872927971881698995670301365413881073556375914304701419342154411483545598798286619072049717545977870821872430523424417921500167805480167695446310299291522225376046896109153663520685210948784581074971541411194891661221318525386964879748541488132247810348374941073937105270864904183053883535251720659622242315801110255595915856759192456899300661550094720080336954748909314181616118292457172874221813701713501027983064206559731035719538545994100313107840601973221204852784621536510796812445428044255539863302654866786182578118273981604305108887463237260474721964094232872379246647431625378103668092558699754283929108292514664276027295078377487762494234042387634076652465937379735374842422675234837641428404878525280036078517216570684734721852563504432585480774747328001378781657576702514830296270222813865235857417893668860775757401366483511056605467138380128470012027740284690394958280887986655237062420093159746875463221091397891492484610500166376860756081319724557565673616901791280145733751546818481062031826426444942763315368055566417665387295069527949581816961688995834197655157114200713498906977404109627320156288642357458903270161735179365625056139858868801481849438208) &&
  (decide (x ≤ 6) || excluded p 6 650543054946172360955860604038935204846115112730424390094668010408699535549675944849055194774639630553557968910862349156060941406302004232255152279591500193219959302341781880228747289248066720677529184076846535116014276897660537826348372101085419678803805479018970893662870149560200799051430247269968061180948347278016730361825731265326768081143096397634084823572906968949258436144397869564870415056301681973613149138808351275882139413786274290650452054969571051092778088555399049763628451176410424282854372803019692556153166218046487642825340265365330145386451322462564724219749885830345758281426389038530200950499863249004655710105384591536222603463577974820596532536451601653276583658733395059768484569506987579079734018057089386087952816733216491618589713896758237806839674608011488595733725004697814520993937627219282284014387959072022934280558127304209817329309610862182608979505456818624470044966018477341642900400232438265640511269934872856506418133526987853492234393778188207015766159334348482639785363414562809951554311307182684648687653866421302870094847744324819415669014333533431631521721929413493032287952849581820537886851473787891306620583754100703257843626315053270132390495157428127333851637257159564051549916785613135492786060778866522424680740016765088503947216347834154993451503525925744175066568357637324934717452326652786631378366661262230955521929187912118831397603361899001794628119854923459740084803010860737511597555569514928837561683840773603164769853181326778656516408924439807120777111864727942546408121433292614323381903373892375019926952896531591936728015334107452014592) &&
  (decide (x ≤ 8) || excluded p 8 329985607581382802429812580271429754940971010764048971970612917564583873755692115914357792768976778946099105636838691862623266219186233170154938669711803167847037389096612807252106997848708494972492524155452627772748882171160698371548744805321044466795613288063955272176384425112318776443809874238148814041233380526817614213642965780643030390259649693266351527996186095768275036155804511891281174765574622178380565473535956729126142638967720430269269877563231728296504568098591220455344059286855315541129761205628916322424209993246191696517838078252324077619291304085422622087687278966653712713156325618228565627132299130474927655622588322801034395348635557641684650962516184249816291606974160621332557916047226207376334285114731083294808714007396305288574146382910651806457001164406299462166994442628493812116756692245639901125947917765960232012871552270249560879499546398944329565516994851991141849919325531688935801624450498933322847053494977755152674399210411779499296539832952969927056822803218583242933163553476226639287221460961248438060196910157369884951128451854850006854956926242164737221546813484282712032045140695218280862894738876321005965883367975393839999005987455418325780198218226099783563649694522949852535260663577558598171734746347037443451199281891698845940141749836629699517358042531975096482827807939564168487613913552930627690158496813226194944999637649099167549672120186983264717203311956873030120264684778506666494169472144819712149688899205233524910380197265819697904986517512986182305142206682403905462084270765895128102811989567709224175924847206991903236956485466145685504)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table_ok : blocks testExp 10 1 600 = true := by decide +kernel

private theorem extraExp_le {p a : ℕ} (odd : p%2 = 1) (va : ValidExp p a)
    (ba : basicExp p ≤ a) : firstExp p ≤ a := by
  refine max_le ?_ ba
  by_cases le : p ≤ 1200
  · have ok := blocks_sound table_ok (show 1 ≤ p by omega) (by omega) odd
    have h := Nat.even_iff.mp va.1
    have t := base_two p
    simp only [testExp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨u,c2⟩,c4⟩,c6⟩,c8⟩ := ok
    have h2 := c2.imp_right (excluded_sound va)
    have h4 := c4.imp_right (excluded_sound va)
    have h6 := c6.imp_right (excluded_sound va)
    have h8 := c8.imp_right (excluded_sound va)
    omega
  · simp [extraExp,le]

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




private theorem last_one {rs : List Row} {lo skip : ℕ} (len : rs.length = 5)
    (ok : oneImpossible (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den lo = true) : Closed skip rs lo := by
  intro f ps m
  have sz : ps.length = 1 := by have := m.length; omega
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp sz
  obtain ⟨hq, odd, _, lb, he, _⟩ := m.remain q (by simp)
  have ge : 2 ≤ f q := by have := first_two q; omega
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
        (first_two p))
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



private def place (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * b^i

private def bin (b n k : ℕ) : ℕ := place b n (fun i => i.choose k)

private theorem bin_zero (b n : ℕ) (hb : 1 < b) :
    (b^n-1)/(b-1) = bin b n 0 := by
  simp only [bin, place, Nat.choose_zero_right, one_mul]
  rw [← geom_sum_mul_of_one_le hb.le, Nat.mul_div_cancel _ (by omega)]

private theorem bin_succ (b n k : ℕ) (hb : 1 < b) :
    (b^n * n.choose (k+1) - b * bin b n k)/(b-1) = bin b n (k+1) := by
  have eq : b^n * n.choose (k+1) + bin b n (k+1) =
      b * bin b n k + b * bin b n (k+1) := by
    induction n with
    | zero => simp [bin, place]
    | succ n ih =>
      have add (j : ℕ) : bin b (n+1) j = bin b n j + n.choose j * b^n := by
        rw [bin, place, sum_range_succ]; rfl
      rw [add,add, pow_succ, Nat.choose_succ_succ]
      linarith only [ih]
  have eq' : b^n * n.choose (k+1) - b * bin b n k = bin b n (k+1)*(b-1) := by
    have h : bin b n (k+1)*(b-1) + bin b n (k+1) = b * bin b n (k+1) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb.le,mul_comm]
    omega
  rw [eq', Nat.mul_div_cancel _ (by omega)]

private structure Series where
  packed : ℕ
  top : ℕ
  error : ℕ

private def build (a b r n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Series
  | 0, _, m, t, _ => ⟨0,0,m*t⟩
  | k+1, j, m, t, f =>
      let c := m/(a-b*j)
      let t' := t*(n-j)/(j+1)
      let f' := (r^n*t'-r*f)/(r-1)
      let next := build a b r n k (j+1) (c*b*(j+1)) t' f'
      ⟨c*f + next.packed, c*t + next.top, (m-c*(a-b*j))*t + next.error⟩

private theorem bin_ident (i j : ℕ) :
    i * i.choose j = j * i.choose j + (j+1)*i.choose (j+1) := by
  by_cases lt : i < j
  · simp [Nat.choose_eq_zero_of_lt lt,Nat.choose_eq_zero_of_lt (show i < j+1 by omega)]
  rw [mul_comm (j+1), Nat.choose_succ_right_eq, mul_comm _ (i-j), ← add_mul]
  rw [Nat.add_sub_of_le (by omega)]

private theorem term_eq {a b m c j i t : ℕ}
    (ht : t+b*i=a) (coef : c*(a-b*j) ≤ m) :
    m*i.choose j = t*(c*i.choose j) + (m-c*(a-b*j))*i.choose j +
      c*b*(j+1)*i.choose (j+1) := by
  by_cases lt : i < j
  · simp [Nat.choose_eq_zero_of_lt lt,Nat.choose_eq_zero_of_lt (show i < j+1 by omega)]
  have le : b*j ≤ a := (Nat.mul_le_mul_left b (by omega : j ≤ i)).trans (by omega)
  have eq := Nat.sub_add_cancel coef
  have eq' := Nat.sub_add_cancel le
  linarith only [congrArg (fun z => z * i.choose j) eq,
    congrArg (fun z => c*z*i.choose j) eq', congrArg (fun z => c*z*i.choose j) ht,
    congrArg (fun z => c*b*z) (bin_ident i j)]

private theorem series_sound {r : ℕ} (hr : 1 < r) (a b n k j m : ℕ) :
    let v := build a b r n k j m (n.choose j) (bin r n j)
    ∃ f : ℕ → ℕ, v.packed = place r n f ∧
      ∀ i t : ℕ, i < n → t+b*i = a →
        f i ≤ v.top ∧ t*f i ≤ m*i.choose j ∧ m*i.choose j ≤ t*f i+v.error := by
  induction k generalizing j m with
  | zero =>
    refine ⟨fun _ => 0, by simp [build,place], ?_⟩
    intro i t hi _
    simpa [build] using Nat.mul_le_mul_left m (Nat.choose_le_choose j hi.le)
  | succ k ih =>
    let c := m/(a-b*j)
    have ct : n.choose j * (n-j)/(j+1) = n.choose (j+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    let w := build a b r n k (j+1) (c*b*(j+1)) (n.choose (j+1)) (bin r n (j+1))
    obtain ⟨f,hf,ev⟩ := ih (j+1) (c*b*(j+1))
    have pw : w.packed = place r n f := hf
    have st : build a b r n (k+1) j m (n.choose j) (bin r n j) =
        ⟨c*bin r n j+w.packed, c*n.choose j+w.top, (m-c*(a-b*j))*n.choose j+w.error⟩ := by
      simp only [build, ct, bin_succ r n j hr]; rfl
    refine ⟨fun i => c*i.choose j + f i, ?_, ?_⟩
    · rw [st]
      change c*bin r n j+w.packed = _
      rw [pw]
      simp only [bin,place,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    intro i t hi he
    have sm := Nat.choose_le_choose j hi.le
    obtain ⟨h₁,h₂,h₃⟩ := ev i t hi he
    have top : f i ≤ w.top := h₁
    have bot : c*b*(j+1)*i.choose (j+1) ≤ t*f i+w.error := h₃
    have eq := term_eq he (show c*(a-b*j) ≤ m from Nat.div_mul_le_self _ _)
    rw [st]
    refine ⟨Nat.add_le_add (Nat.mul_le_mul_left c sm) top, ?_, ?_⟩
    · rw [eq, mul_add]
      exact Nat.add_le_add (Nat.le_add_right _ _) h₂
    · change _ ≤ t*(c*i.choose j+f i) + ((m-c*(a-b*j))*n.choose j+w.error)
      rw [eq,mul_add t]
      have e := Nat.mul_le_mul_left (m-c*(a-b*j)) sm
      omega


private theorem place_succ (r n : ℕ) (f : ℕ → ℕ) :
    place r (n+1) f = f 0 + r * place r n (fun i => f (i+1)) := by
  simp only [place, sum_range_succ', mul_sum, pow_succ', pow_zero, mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem fill (r n c : ℕ) : c*bin r n 0 = place r n (fun _ => c) := by
  simp [bin,place,mul_sum]

private theorem lift_place (r n c : ℕ) (f : ℕ → ℕ) :
    place r n f + c*bin r n 0 = place r n (fun i => f i + c) := by
  rw [fill]
  simp only [place,add_mul,sum_add_distrib]

private theorem chunks {w k n : ℕ} (hw : k < w) (f : ℕ → ℕ) (h : ∀ i < n, f i < 2^w) :
    place (2^w) n f &&& ((2^k-1)*bin (2^w) n 0) =
      place (2^w) n (fun i => f i % 2^k) := by
  have lt : 2^k < (2:ℕ)^w := Nat.pow_lt_pow_right (by omega) hw
  induction n generalizing f with
  | zero => simp [place]
  | succ n ih =>
    have small := h 0 (by omega)
    have sm := Nat.mod_lt (f 0) (by positivity : (0:ℕ) < 2^k)
    rw [fill, place_succ, place_succ, place_succ]
    let r := 2^w
    let x := place r n (fun i => f (i+1))
    let y := place r n (fun _ => 2^k-1)
    have hr : 0 < 2^w := by omega
    rw [← Nat.mod_add_div ((f 0 + 2^w*x) &&& (2^k-1+2^w*y)) (2^w),
      Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show 2^k-1 < (2:ℕ)^w by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_div_left _ _ hr, Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt small, Nat.div_eq_of_lt (show 2^k-1 < (2:ℕ)^w by omega),zero_add,zero_add]
    have eq := ih (fun i => f (i+1)) (fun i hi => h _ (by omega))
    rw [fill] at eq
    exact congrArg (fun t => f 0 % 2^k + 2^w*t) eq

private theorem lane_bit {w n k i : ℕ} (hk : k < w) (f : ℕ → ℕ)
    (h : ∀ j < n, f j < 2^w) (hi : i < n) :
    (place (2^w) n f).testBit (w*i+k) = (f i).testBit k := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [place_succ,add_comm, Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hk]
    | succ i =>
      rw [if_neg (by rw [Nat.mul_succ];omega), Nat.mul_succ,
        show w*i+w+k-w = w*i+k by omega]
      exact ih (fun i => f (i+1)) (fun j hj => h _ (by omega)) (by omega)

private def mark (unit v s B : ℕ) : ℕ :=
  let flag := B*unit
  flag ^^^ (((v &&& ((B-1)*unit)) + (B-s)*unit) &&& flag)

private theorem mark_sound {n w k i s : ℕ} (hk : k < w) (f : ℕ → ℕ)
    (h : ∀ j < n, f j < 2^w) (hi : i < n) (hs : s ≤ 2^k) (bad : f i % 2^k < s) :
    (mark (bin (2^w) n 0) (place (2^w) n f) s (2^k)).testBit (w*i+k) = true := by
  have B : 2^k < (2:ℕ)^w := Nat.pow_lt_pow_right (by omega) hk
  have le : 2^k+2^k ≤ (2:ℕ)^w := by
    rw [← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) hk
  have bound (j : ℕ) (_ : j < n) : f j % 2^k + (2^k-s) < 2^w := by
    have h' := Nat.mod_lt (f j) (by positivity : (0:ℕ) < 2^k)
    omega
  have high : (2^k * bin (2^w) n 0).testBit (w*i+k) = true := by
    rw [fill, lane_bit hk _ (fun _ _ => B) hi]
    simp
  unfold mark
  rw [chunks hk f h, lift_place, Nat.testBit_xor, Nat.testBit_and, high, lane_bit hk _ bound hi]
  rw [Nat.testBit_lt_two_pow (show f i % 2^k + (2^k-s) < 2^k by omega)]
  rfl

private def probes (g : ℕ → Bool) (w k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, z, _, v => Nat.beq v 0 || g z
  | j+1, z, n, v =>
    Nat.beq v 0 ||
      (let h := Nat.div n 2
       let r := Nat.mul w h
       probes g w k j z h (Nat.mod v (Nat.shiftLeft 1 r)) &&
       probes g w k j (Nat.sub z (Nat.mul 2 h)) (Nat.sub n h) (Nat.shiftRight v r))

private theorem probes_sound {g : ℕ → Bool} {w k j n i z v : ℕ}
    (ok : probes g w k j z n v = true) (hk : k < w)
    (hi : i < n) (sz : n ≤ 2^j) (hit : v.testBit (w*i+k) = true) : g (z-2*i) = true := by
  induction j generalizing n i z v with
  | zero =>
    simp only [probes,Bool.or_eq_true,Nat.beq_eq] at ok
    have ix : i = 0 := by simp only [pow_zero] at sz; omega
    rcases ok with rfl | ok
    · simp at hit
    · simpa [ix]
  | succ j ih =>
    rw [probes] at ok
    simp only [Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at ok
    rcases ok with rfl | ⟨a,b⟩
    · simp at hit
    let h := n/2
    change probes g w k j z h (v % (1 <<< (w*h))) = true at a
    change probes g w k j (z-2*h) (n-h) (v >>> (w*h)) = true at b
    rw [Nat.shiftLeft_eq,one_mul] at a
    rw [pow_succ] at sz
    by_cases lt : i < h
    · have d := Nat.mul_le_mul_left w lt
      rw [Nat.mul_succ] at d
      have small : w*i+k < w*h := by omega
      exact ih a lt (by unfold h; omega) (by simp [Nat.testBit_mod_two_pow,small,hit])
    · have eq : w*h+(w*(i-h)+k) = w*i+k := by
        rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left w (by omega : h ≤ i)
        omega
      have h' := ih b (i := i-h) (by omega) (by unfold h; omega)
        (by rw [Nat.testBit_shiftRight,eq]; exact hit)
      rwa [show z-2*i = z-2*h-2*(i-h) by omega]
/- K is the scale. The series approximates K*s*u/(d*t) from below,
   with absolute error bounded uniformly on the inspected interval. -/
set_option maxHeartbeats 900000 in
private theorem estimate {K d s u t v A m E W D j F : ℕ}
    (hd : 0 < d) (hv : 0 < v) (vt : v ≤ t)
    (lower : d*t*F ≤ K*s*u) (upper : K*s*u ≤ d*t*F+A)
    (bound : D*t ≤ W) (eq : d*(t*(2*j)+D) = s*t+s*u)
    (em : E = A/(d*v)+2) (mm : m = F+K*s/d+E) :
    m % (2*K) < K*W/(v*v)+E+1 := by
  have tp := hv.trans_le vt
  have kp : K*s/d*d ≤ K*s := Nat.div_mul_le_self _ _
  have kt : K*s < (K*s/d + 1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h₁ : d*t*(F+K*s/d) ≤ K*d*(t*(2*j)+D) := by
    linarith only [lower, Nat.mul_le_mul_left t kp, congrArg (fun v => K*v) eq]
  have h₂ : K*d*(t*(2*j)+D) ≤ d*t*(F+K*s/d+E) := by
    have tr : A < (A/(d*v)+1)*(d*v) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    have h := Nat.mul_le_mul_left (A/(d*v)+1) (Nat.mul_le_mul_left d vt)
    rw [em]
    linarith only [upper,h,tr,Nat.mul_lt_mul_of_pos_left kt tp,congrArg (fun v => K*v) eq]
  have lo : 2*K*j ≤ m := by
    rw [mm]
    apply le_of_mul_le_mul_left _ (show 0 < d*t by positivity)
    linarith only [h₂,Nat.zero_le (K*d*D)]
  have hp : t*(F+K*s/d) ≤ t*(2*K*j)+K*D := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [h₁]
  have rem : (m - 2*K*j) ≤ K*W/(v*v)+E := by
    have hp' : (m-2*K*j-E)*(v*v) ≤ K*W := by
      by_cases xx : m ≤ 2*K*j+E
      · rw [show m-2*K*j-E=0 by omega, zero_mul];omega
      let y := m-2*K*j-E
      have ey : y+2*K*j = F+K*s/d := by unfold y;omega
      have ty : t*y ≤ K*D := by
        rw [← ey,mul_add] at hp
        omega
      have h₃ := Nat.mul_le_mul_left y (Nat.mul_le_mul vt vt)
      change y*(v*v) ≤ K*W
      linarith only [h₃, Nat.mul_le_mul_left t ty, Nat.mul_le_mul_left K bound]
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < v*v)).mpr hp'
    omega
  rw [← Nat.sub_add_cancel lo, Nat.add_mul_mod_self_left]
  exact Nat.lt_succ_of_le ((Nat.mod_le _ _).trans rem)

private def buildFast (a b r n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Series
  | 0, _, m, t, _ => ⟨0,0,Nat.mul m t⟩
  | k+1, j, m, t, f =>
      let den := Nat.sub a (Nat.mul b j)
      let c := Nat.div m den
      let t' := Nat.div (Nat.mul t (Nat.sub n j)) (Nat.add j 1)
      let f' := Nat.div (Nat.sub (Nat.mul (Nat.pow r n) t') (Nat.mul r f)) (Nat.sub r 1)
      let y := buildFast a b r n k (Nat.add j 1) (Nat.mul (Nat.mul c b) (Nat.add j 1)) t' f'
      ⟨Nat.add (Nat.mul c f) y.packed, Nat.add (Nat.mul c t) y.top,
        Nat.add (Nat.mul (Nat.sub m (Nat.mul c den)) t) y.error⟩

private theorem buildFast_eq (a b r n k j m t f : ℕ) :
    buildFast a b r n k j m t f = build a b r n k j m t f := by
  induction k generalizing j m t f with
  | zero => rfl
  | succ k ih =>
    simp only [buildFast, ih, build];rfl

private def paramR : ℕ := 2^184
private def scaleK : ℕ := 2^136
private def weightB : ℕ := 2^137

private def bulk (g : ℕ → Bool) (s u W a n k : ℕ) : Bool :=
  let d := u-s
  let z := a+2*n
  let t := d*a-u
  let unit := (paramR^(n+1)-1)/(paramR-1)
  let b := buildFast (d*(d*z-u)) (2*d*d) paramR (n+1) k 0 (scaleK*s*u) 1 unit
  let e := b.error/(d*t)+2
  let h := scaleK*s/d+e
  let y := scaleK*W/(t*t)+e+1
  decide (0 < t ∧ n+1 ≤ 8192 ∧ b.top+h < paramR ∧ y ≤ weightB) &&
    probes g 184 137 13 z (n+1) (mark unit (b.packed+h*unit) y weightB)

private theorem bridge {w k r B K L i n z y : ℕ} {g : ℕ → Bool}
    (rw' : r = 2^w) (bw : B = 2^k) (bk : 2*K = B) (lt : k < w)
    (f : ℕ → ℕ) (bound : ∀ j < n, f j < r) (lim : i < n) (sz : n ≤ 2^L)
    (hb : y ≤ B) (state : f i % (2*K) < y)
    (pr : probes g w k L z n (mark (bin r n 0) (place r n f) y B) = true) :
    g (z-2*i) = true := by
  rw [bk] at state
  subst B
  subst r
  exact probes_sound pr lt lim sz (mark_sound lt f bound lim hb state)
set_option maxHeartbeats 1400000 in
private theorem bulk_sound {g : ℕ → Bool} {s u W a n k p j D : ℕ} (ok : bulk g s u W a n k = true)
    (lb : a ≤ p) (ub : p < a+2*n) (odd : p%2 = a%2)
    (eq : ((u-s)*p-u)*(2*j)+D = s*p)
    (small : D*((u-s)*p-u) ≤ W) : g p = true := by
  let d := u-s
  let z := a+2*n
  let v := d*a-u
  let t := d*p-u
  let R := paramR
  let K := scaleK
  let A := d*(d*z-u)
  let b := build A (2*d*d) R (n+1) k 0 (K*s*u) 1 (bin R (n+1) 0)
  let e := b.error/(d*v)+2
  let h := K*s/d+e
  let y := K*W/(v*v)+e+1
  have hr : 1 < R := by unfold R paramR; decide +kernel
  unfold bulk at ok
  simp only [buildFast_eq, bin_zero paramR (n+1) hr, Bool.and_eq_true,decide_eq_true_eq] at ok
  change (0 < v ∧ n+1 ≤ 8192 ∧ b.top+h < R ∧ y ≤ weightB) ∧
    probes g 184 137 13 z (n+1) (mark (bin R (n+1) 0) (b.packed+h*bin R (n+1) 0) y weightB) = true at ok
  obtain ⟨⟨hv,sz,top,hb⟩,probed⟩ := ok
  have hd : 0 < d := by by_contra! ht; simp [v,show d=0 by omega] at hv
  have start : u < d*a := by unfold v at hv; omega
  have starts (i : ℕ) (hi : i < n+1) : u ≤ d*(z-2*i) :=
    start.le.trans (Nat.mul_le_mul_left _ (by unfold z; omega))
  have rel (i : ℕ) (hi : i < n+1) : d*(d*(z-2*i)-u)+2*d*d*i = A := by
    have ma := Nat.sub_add_cancel (starts i hi)
    have nb : u ≤ d*z := (starts i hi).trans (Nat.mul_le_mul_left _ (by omega))
    have mb := Nat.sub_add_cancel nb
    have mi : z-2*i+2*i = z := by unfold z; omega
    unfold A
    linarith only [congrArg (fun j => d*j) ma,congrArg (fun j => d*j) mb,congrArg (fun j => d*d*j) mi]
  obtain ⟨f,pack,hf⟩ := series_sound hr A (2*d*d) (n+1) k 0 (K*s*u)
  have bound (i : ℕ) (hi : i < n+1) : f i+h < R :=
    (Nat.add_le_add_right (hf i _ hi (rel i hi)).1 h).trans_lt top
  let i := (z-p)/2
  have iz : z-2*i = p := by unfold i z;omega
  have lim : i < n+1 := by unfold i z;omega
  have ev := (hf i _ lim (rel i lim)).2
  rw [iz,Nat.choose_zero_right,mul_one] at ev
  have vt : v ≤ t := Nat.sub_le_sub_right (Nat.mul_le_mul_left d lb) u
  have eq' : d*(t*(2*j)+D) = s*t+s*u := by
    have ll := start.le.trans (Nat.mul_le_mul_left d lb)
    have tt : t+u=d*p := Nat.sub_add_cancel ll
    rw [show t*(2*j)+D = s*p from eq,← mul_add,tt];ring
  have state : (f i+h)%(2*K) < y :=
    estimate (E := e) (m := f i+h) hd hv vt ev.1 ev.2 small eq' rfl (Nat.add_assoc _ _ _).symm
  have pk : b.packed = place R (n+1) f := pack
  rw [pk,lift_place] at probed
  have pass := bridge (w := 184) (k := 137) (L := 13) (r := R) (B := weightB)
    (K := K) (n := n+1) (z := z) (i := i) (y := y) (g := g)
    rfl rfl (by unfold K scaleK weightB; decide +kernel) (by decide)
    (fun j => f j+h) bound lim sz hb state probed
  rwa [iz] at pass
set_option maxHeartbeats 1200000 in
private theorem through {g : ℕ → Bool} {s u w V a p q n k : ℕ}
    (verified : bulk g s u (ceilingBound s u w V a (a+2*n)) a n k = true)
    (up : 0 < u) (vp : 0 < V) (pp : 1 < p) (pq : p < q) (odd : q%2 = 1)
    (ap : 0 < a) (lb : a ≤ p) (ub : p < a+2*n) (po : p%2 = a%2)
    (low : w*(p*p+p+1)*(q*q+q+1) < V*p*p*q*q)
    (hi : u*(p-1)*(q-1) < s*p*q) : g p = true := by
  let t := (u-s)*p-u
  let D := s*p*q-u*(p-1)*(q-1)
  let z := a+2*n
  change p < z at ub
  have guard : 0 < (u-s)*a-u := by
    have v := verified
    simp only [bulk,Bool.and_eq_true,decide_eq_true_eq] at v
    exact v.1.1
  have lt : s ≤ u := by
    by_contra! h
    simp [Nat.sub_eq_zero_of_le h.le] at guard
  have expr : t+s*p=u*(p-1) := by
    have le := Nat.mul_le_mul_left (u-s) lb
    have ht : t+u=(u-s)*p := Nat.sub_add_cancel (by omega)
    rw [Nat.mul_sub,Nat.mul_one]
    have hu := congrArg (fun z => z*p) (Nat.sub_add_cancel lt)
    simp only [add_mul] at hu
    omega
  have dc : D + u*(p-1)*(q-1) = s*p*q := Nat.sub_add_cancel hi.le
  have residual : D + t*(q-1) = s*p := by
    rw [← expr] at dc
    have q1 : q-1+1 = q := by omega
    linarith only [dc, congrArg (fun x : ℕ => s*p*x) q1]
  have H := deficit_small up pp pq lb dc low
  have H' := Nat.mul_le_mul_left t H
  have mx : t*q ≤ u*z := by
    have f : t*(q-1)+t = t*q := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have g := Nat.mul_le_mul_left u (show p-1 ≤ z by omega)
    omega
  have h : D*t ≤ ceilingBound s u w V a z := by
    apply (Nat.le_div_iff_mul_le (show 0 < V*a^3 by positivity)).mpr
    let T := (s*V-u*w)*a^3+2*u*w
    have r := Nat.mul_le_mul_left T (Nat.mul_le_mul ub.le mx)
    unfold T at r
    linarith only [H',r]
  refine bulk_sound (j := q/2) verified lb ub po ?_ h
  rw [show 2*(q/2)=q-1 by omega, add_comm]
  exact residual

private def route (l m h b k a n : ℕ) : Bool :=
  let z := a+2*n
  if k ≤ 13 then scan (fastTest l m h b a z) k a n
  else
    let s := 26*h
    let u := 27*b
    let W := ceilingBound s u (26*l) (27*m) a z
    bulk (fun p => p == z || fastTest l m h b a z p) s u W a n (k-14)

private theorem routes_sound {l m h b p q a k n : ℕ}
    (mp : 0 < m) (bp : 0 < b) (hp : p.Prime) (hq : q.Prime) (odd : q%2 = 1) (lt : p+2 ≤ q)
    (olo : a%2 = 1) (po : p%2 = 1) (lb : a ≤ p) (ub : p < a+2*n)
    (low : (l : ℚ)/m * primeRatio p (firstExp p) * primeRatio q 2 < C)
    (hi : C < (h : ℚ)/b * primeLimit p * primeLimit q)
    (verified : route l m h b k a n = true) : False := by
  refine fastTest_sound mp bp hp hq odd lt olo lb ub low hi ?_
  unfold route at verified
  split at verified
  · exact scan_sound verified hp lb ub (po.trans olo.symm)
  have ln := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (primeRatio_mono hp.two_le
      (first_two p))
      (by positivity : (0:ℚ) ≤ l/m)) (primeRatio_nonneg hq.two_le)).trans_lt low
  have pp := hp.one_lt
  have qp := hq.one_lt
  have pos : (1 : ℚ) < p := by exact_mod_cast pp
  have pos' : (1 : ℚ) < q := by exact_mod_cast qp
  have B : (0 : ℚ) < b := by exact_mod_cast bp
  have M : (0 : ℚ) < m := by exact_mod_cast mp
  rw [twoFrac hp.two_le, twoFrac hq.two_le, div_mul_div_comm, div_mul_div_comm, C,
    div_lt_div_iff₀ (by positivity) (by norm_num)] at ln
  rw [C, primeLimit, primeLimit, div_mul_div_comm, div_mul_div_comm,
    div_lt_div_iff₀ (by norm_num) (by positivity)] at hi
  have ll : 26*l*(p*p+p+1)*(q*q+q+1) < 27*m*p*p*q*q := by
    rw [mul_comm _ (26 : ℚ)] at ln
    simp only [mul_assoc] at ln
    simp only [mul_assoc]
    exact_mod_cast ln
  have hh : 27*b*(p-1)*(q-1) < 26*h*p*q := by
    rw [mul_comm _ (26 : ℚ)] at hi
    have x : 27*(b : ℚ)*((p-1 : ℕ) : ℚ)*((q-1 : ℕ) : ℚ) < 26*h*p*q := by
      rw [Nat.cast_sub pp.le, Nat.cast_sub qp.le, Nat.cast_one]
      simpa only [mul_assoc] using hi
    exact_mod_cast x
  have pass := through verified (by positivity) (by positivity) pp (by omega) odd
    (by omega) lb ub (po.trans olo.symm) ll hh
  simpa only [beq_eq_false_iff_ne.mpr ub.ne, Bool.false_or] using pass

private theorem last_two {rs : List Row} {lo skip k n : ℕ} (len : rs.length = 4)
    (odd : lo%2 = 1) (ok : route (boundsFrac false rs).num (boundsFrac false rs).den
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
    refine routes_sound mp bp pp qp qo (by omega) odd po lb h ?_ ?_ ok
    · change (boundsFrac false rs).val * primeRatio p (firstExp p) * primeRatio q 2 < C
      rw [ml]
      have gp : firstExp p ≤ f p := pe
      have gq : 2 ≤ f q := by have := first_two q; omega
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
      decide (rs.length = 5) && oneImpossible l.num l.den h.num h.den p
  | .sweep k n later, rs, p =>
      let l := boundsFrac false rs
      let h := boundsFrac true rs
      decide (rs.length = 4 ∧ p%2 = 1) &&
        route l.num l.den h.num h.den k p n &&
        check skip hyp later rs (p+2*n)
  | .high, rs, _ => decide (27 * (boundsFrac false rs).den < 26 * (boundsFrac false rs).num)
  | .low, rs, p =>
      let b := (boundsFrac true rs).mul (tailFrac p (6-rs.length))
      decide (2 ≤ p ∧ p % 2 = 1 ∧ (rs.length < 6 ∨ rs.any (fun r => !r.fixed) = true) ∧ 26*b.num < 27*b.den)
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
    let b := (boundsFrac true rs).mul (tailFrac p (6-rs.length))
    obtain ⟨hl, ho, free, h⟩ : 2 ≤ p ∧ p % 2 = 1 ∧ (rs.length < 6 ∨ rs.any (fun r => !r.fixed) = true) ∧ 26*b.num < 27*b.den :=
      of_decide_eq_true verified
    obtain ⟨pos1, val1⟩ := boundsFrac_sound m.rows true
    obtain ⟨pos2, val2⟩ := tailFrac_sound hl (6-rs.length)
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
    else (Nat.div a 8388608, .sweep (14+Nat.mod (Nat.div a 64) 16) (Nat.mod (Nat.div a 1024) 8192) x :: s.tail)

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

private theorem initial {m p len : ℕ} (odd : Odd m) (card : m.primeFactors.card = 6)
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
    have va : ValidExp q (n.factorization q) := by
      refine ⟨Nat.even_iff.mpr (by omega), ?_⟩
      intro r bad dvd
      apply avoid r bad
      change r ∣ sigma 1 n
      rw [sigma_one_apply, sigma_geom pos]
      exact dvd.trans (Finset.dvd_prod_of_mem (fun j => geom j (n.factorization j))
        (show q ∈ n.primeFactors by rwa [pf]))
    refine ⟨qp, Nat.odd_iff.mp (qp.odd_of_ne_two (by omega)), by omega, qlow, ?_, va⟩
    · apply extraExp_le (Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))) va
      unfold basicExp
      split
      next h =>
        have hd : q^2 ∣ m := h.elim (a q qp qd) (b q qp qd)
        have := (qp.pow_dvd_iff_le_factorization m0).mp hd
        omega
      next =>
        have := qp.factorization_pos_of_dvd m0 qd
        omega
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
  · have sz : s.card = 5 := by unfold s; rw [Finset.card_erase_of_mem mem, pf, card]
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
private def f0 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,true⟩,⟨89,10,false⟩,⟨641,10,false⟩],52361), certifyBlock [] 38 702001604626752142227383267397043620308887347728482416465420396977769501749621539535296197224428317655857402329156808498923363639447686869432909512483374606839804 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f1 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,true⟩,⟨89,10,false⟩],1213), certifyBlock [] 529 52845743944169121065127391502880421602462861013876901757244534181777503733790793926027111529323370325913166462394904889958685082258469538017304846137835806241415637286248549698922199837651239517029184244866540021579771163017237956801573785957927184283780758861822567030610781729169622695380399378092571620522555823785687073537915942993312769763922424656512778172498242993058368944960479035475402882840504102701002828898177575344757793810917520546128038490758223956779194423667894504321872706832397778415708505794596087245451003424428433633572096134772780427748795953226046876884187348199407053113344249855810121477668369416225143265192827691680711210611834142892018443119946008596243634261180809833139308665582408347828219160670395501162292997848368039462382902635506801865916478893112788169497556757874576117629131307977053133324902087536271195008410455652793682467715359269007092637898586535231237306473433440122356231625322966893682225166763821226392985047018517722225225806769229642736752401463443725564279640673440882133883394766924792797651725216201716577185162445604882166435093977742550196353898996201390018314939009212114816100009585473322117033655233417158729215978236326545417542877723303999126656873252228237632286189070206575551259191380640282808325031335948475170652239728810211537222563474107782813712714763009728808984378821996283888915907839613645005257726254907969798392349328886314094110273335513518581544942649233927347066337159016019156454327876869955489880360907293993370752240939165201362511265066377002418382815516591193368428910534895199409998187033270979251839530141964075018137230429781689113263849450029591633246868739646403862896 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f2 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,6,false⟩,⟨89,10,false⟩],1193), certifyBlock [] 522 8402490226232616055336003625079468982828695836193855958011396613619913951911886215319242910251877767948197890119127927549523453018443508468997902033869024431564234626346393504679335350110050517961110810194465136085221443232122786816983593951284361691414126924188300418660920991862057332293914425097396345058203487524971118465965297965128077638287129126259720470179179376716130520431414303382640346287052705627788483960698423742949039715550068242059735398364971865783723716631516942965110915725293446503162899759148147509141974818329007638215244577369367770458461690976565315638178019055725149821476215245194562011819702139029316181766428590302690029945581679801985211654920365922756117564349498320469315551050337592651195902184561532491262624164907843688292462690250097537773633186547707140286255514561127801332199036141115851281668446726912457602187176805403703405646812453793739937661612936436128432571969561441178340576645981656548476916401985172549817258300404425660747840537753446736627156894482909183598585334927830634387922638220651137160128832055525364026259996328236174081399869490966991468249329062286973613850863452480373727206431930216649195061620437116204359329027307332379550272330605932348703030034233976786493009427048139321883315962077036815801355463945240034736065444212503679099594299174032265005183394834374290253396263371613056691015662023677502707210750924447756184706581530914665177542558486605083193063131643098761279656725800549462584356947755709095703310199540639499345741374504222657846591415263845485537324988419120887814449143909278283869946052170758463246589094606946826910560526225987420719846955151899611302029295123165574826853287616146410529136 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f3 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],1039), certifyBlock [f1,f2] 527 1180117611506231327792349524274120227870622944278410743189424127181536503787642864145605844467201631623880546707809321998982260839592013955373517696090551533412548842575950265095492502121255011164562842418584035039581523857123086259042356669305734447758651294255614841283045714638003685469346381609266060246800430913110428249681596864005619918240702445928490576656274282635919261256622086011371502103020702162924897665805433177641977075215295411282976250040046126645892116833146487566364066610496567163458955774452935675195692092040379613341158079702437405123739100910507933736523601883634381566375368962068349057851451121715536585740677764604743958842053039700669409704869549342346845405016217459222267615292049858958788804310550771101315995905093711313797846495244293123212010045827324527808217796480219867215646209301779397103645277413853406069024138207719556027613915738294402347562217689934857841578991123118804444315842427626109054064184160293712085470377861836611033594928286394810781569139434950968475096838230315916434363812575208676143412845141175077914431039313833751698296185640154281544082389808229538774695908051236829125340033624408750422725276953252719922178790335235317068014708896663217961300127469343061780632111058660629397064025367439094993889113170899944531697645762732984537562334693657326230285610592047970363752873708242548261494510586296716870645027502187017890279322496002155043770750495079265534792852325744575034063357509312597179813603303415692161199224758245980250593547641494177241150467760260017070791515701743034718313128593645987562779412292707316663371874890063734631916206848249932584465451654044301716233322372805156738426962935 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f4 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],907), certifyBlock [f3] 495 133951315953409725955670418008604087031048665648448316802471507079934953707923555759613828587057403476469437397347725931429163002762921391856841854568098821743498231302358084467998891852967011356079749491157567470898109096363418486291156110737034137788503731488493803230136191525345005874386605578535860567102112186205386610300448356395357621603115351666993362276985573727238027661183981374746988025861932636471093636904177274453725041322876168147732174952781634485279690492663654617636365402592387980025752120146909162400102856670482165820981723256190121890459406840891874739748611315201602428906109150227784149581523705483973149460912102914991623645610890280719258309994227164723441019422077423019679919782214799482773940335803071183905885986329705147821086758361046853984339691859889863201546299060206453962874156990102097108612286441855591634854950994616370880959208981535603757690774979711303001215141789417382819733739009523303652828621104845491697605792841301697786610045409031422561098378894536029390809176048953083650182244379779520118420904818282981665533402309558962715171628497135851612393742503198118537538199490338301408578851904747238314228814876357913403087307859875842804662271922454773113413055962410420443593996212407543285863221994025608570301527481382037393018456512797719877946687923125541782527673795010558293942238934975251948326876594119507101028693605650821601058974202983686442163417080896821120261719756379090719158391682984602702906380851670616778922058069376669569740033258125165215761057156636887254899027596982296968125295289305236767354102670091411277835886393136522626377072467187648704293187295429391115016851968774587892130038596347744724463587632054775 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f5 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],821), certifyBlock [f4] 512 28049566154731834284400713638140811160532187867542594655184949816108431605062580552962851002580470640926190453507506709073442993485705501488960461512717491965140287593525018285930344994890496774039324994019010158274263035026173007654414010889399473979475878306832513205054116774558869764257896041815266897145856434757064618477827998334296762119310667968125989781403721826683071337256044938308825817779152125965667024299957136272537953942358199515535936197629074390357784831323619798007847778714596016353114571766601139400336271979364913708995511090450140022338967671213285174931366067918881259797146753552906347325742201991690123437810016059929797334256511386866888178840377309677751659750844410126147228044301061616645827528257881123074484076994882301982715604359873061804106701505294358702738149208425115618667484039267855637731143627390875604550427789456702901266110375167053388395347377972982189958003301568733807849141725153558490457887318197991840858699871935618016335316906865585240083392254239817741683330024086897746890742901891299684488171863751920319558739098245177752646918360590536386182010498194030812601308309551592608993799299810113168612808752718001590845717491712772144977847405691923557622076645522472379699318046485469101053494368822366256907813098044199253881323067859045641651082050110860201251629525643449850173265558283968956341176391078818652903119112505641653929699019436480478857997480401417921492035153743063144078812498358940430943765830314604336682818684598478343134207346064761807382200480482719300377299432287838856229236067257714794127038499102831466308076457824975253309313773621766658326313123059282755499977941085981899763421007349408116083710316838311109548239406649398765627533962913930082744266188328767936522494176789358199932158455 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f6 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],743), certifyBlock [f5] 420 17450512443901280506033901093512338706448131569001114585958428508733038635758905564379701106845929450813399556888282697000861239889980009817642035242910092640977202642900388053911367429290281611901431981394200718906805095159969218945110984170963277512219947312811353997102883245715965456995634027500573875121519063293961135744263262232251634810698666561364056765894409345976590023432202229074237201286265651333730204138506962464957462673213491281905560745279885193934178020346825505703357340030907120861319586454714815645478344368890060576049054735321200671098709556083291678790674797133160674898072343714099229388611326184023386388598884453628234469721542487861280734407172842027391850395812705435393569162201815701796999735441286537234036264454897476731178286105182064305575059463300367740561346422994425562561212154119399847330140272730488578467839601530629127014599319880723862435744426902123695560150129685549327849513717552616882830557868062663543017641686491418828026801160922876933665093247320068382264401299003712582393276788310154791796156966723459534929578136726365409394924396660049124747731752632499508142023138702870789993162546524667666839912636889009282820481740060864513948755612480014396904428382016973911368110580857607346753830213689221662480100299378594064893231179236412968172945925433163178951263458496279710380103938062969393432250190302964824599635611435883376641039041525406038557950422054746555604751963294691623953026537163011205573446460454914521131538657363233702527532384676708855 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f7 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],691), certifyBlock [f6] 332 41076360711198189250524856281665352737098847429688546114240231434717265297836126486974665420300174534282639909919612100573017770556640790153136568519869009015184896640857600636896732623050942612798269152403430717683971008433826248085277747763323634681861392563001309737733121939360282840986660874060944411381871905878495597246203755244577052386595615621970253050264783391336089312493920830100670855710276988351508463087883311263022319410916063649051504379836189443273820310333946454183156699015425367984291639097870518965398395431580103069963495204452245310736880110090074212572548670262435360700682436712689789835152735259805407398150546897474135330170405800784897787881579425208095091789611319066138218663877045068860651128182369541964413159377016522925209084284468156842139077105824623503578586529944741903521785704530723099044426656904997468610726359438584441046673369067867218834522486456347295037818485753508380777128444270232272348820290401476715861903743244859133106501664402675552160905813708062628971816936446371935416331108627552236049691959354037766846888706351793574142045310368508204599559097362658787885090138327805340294381539176627744323865164169553195840037332446760719615312661129558821993277150106434026080852407976439 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f8 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],673), certifyBlock [f7] 183 20898014338089736392503841308959556094421495898702933163996074017187831072121728377949103093751944311181094824949468341787967622034493984718911970773357427620806606131893500024924218011694001686524605034799939607736409121996738239988742765165216326554751494566621172174140274254265237914191846984302895756198408351066909382669437911732622150517643978454668640365493844066815213703503057796622002968529539700897635872173235903278460525325667127771119919857069793844816951352043432603678318667213002138174753842157329988637902754957196736685812890895499620886694734609977589038529219802573086250174574790136127009770018170693445301941435921070238311492258457580700151 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f9 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩,⟨659,2,false⟩],661), certifyBlock [] 208 101688699274183274907674486392523017548852580388869300235642111106653116726369998461892008555765530204111248997376560288462761605899066787907472279349645915161262623499658289500161225565253748833166412098622979414135362852221870291346632215355690331208830705160014200971240958018295275779028748058517289549530025962564397917758591478676411939699847169769510660786225270811129699720254030500860221113140538399662655561935745324820426887764309277255349764377685753748240323911189173067611190850586154164902282869580529675965770153311795471123722549529806055321576102208570934094672541072149836577667181370150483999130183827890635498806524921852 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f10 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],653), certifyBlock [f9,f8] 138 1211238016660852388263813893758459701726455415656214928039985162908591601322912134332506473999668441531816660777407304694644865037560691717346508572309047210739153793060971505312275711543926547518199228614817465622543189149177420951020511030678423954803499321470704262285979437005385707370643470394890960058059471763079139445934702728943661892459613187492055495815459990523826242444128750026506850023819040870155995795086175520564145744315241556892775846641889252349689760862097322900916039878647912534606839 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f11 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩,⟨643,10,false⟩],647), certifyBlock [] 52 4885724602324999065075636874846576110202039501826245083597788261008196187698867710697402317388838568532284792965432151021254705090437513798654783376294197592168680837432042722229119843078611474240556521676870585072086236743902706477374272385248658947066292220 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f12 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],643), certifyBlock [f11,f10] 76 17129147820974238027159896313718000368891150234466530698883974858492837680443621500737017098735884357621082766963470641920445752153600853811181473190655658810606845749721255171706053823345212933606546812326463024207786815519634110501617958534293467877189847145235101379272221312937449456631 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f13 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,true⟩,⟨97,10,false⟩,⟨401,10,false⟩],49331), certifyBlock [] 38 265532071387197568409247663739695973174283302220778430755299475471839986122631714273370748857746058376106984650901589828712162872384737141513307299565248032821244 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f14 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨97,10,false⟩],683), certifyBlock [] 524 310375805798443488749857363175769951405971960485134075957054565664240374013819164198192156390440724531968057740108906756113192048966944946725089481227574772635175042866601872633378763048078893992875510418619661476231471240542343101403033167521536550201355192289857470752620201865274820963319566777269110793020956303901813291034154805141602323765248751330665304140275044239505293739293549489115106730105999265396144214463063971453962852013463000518640383923517765799975845013329188522807935087303083287787482407963781758260279121479474978415748012484765645640443644505670467734895270433805187024854603160314828535468150580798405253072948797624561461588879542015137676501277476954066625201852068855733402857091666616398164389657664234545377653938263931324579982676646872004908246074376188514557323996990724445060313957415731965586948152634014487126028240641376633363585485715427450011358011637019945327977042557187559093501450137286702121401308057770476911495253358626355906024884287795071377301565004371323483771922424621086491179042218280026571973929045595165095788451477002780392849339451245793181896608978670092137204944186207210825119041444111422193576053173842801711323365918508336019159732486855518521561819891962660266375915387429574373616611618693337290923882620454332863538595272845385668435696891926682595237781535067772279184782504734409072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f15 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨97,10,false⟩],509), certifyBlock [f14] 496 455325719025825164833121362646527512126022753006980615354230525247089485979111801111423154895214680080842511370547688671211554779355346637560470585383486994446884307585165914853026900981309822283766631873601820029518808737513173101894823566165385794228132430617341141897934745581574790470583504064861141221155859551718100685505924328972390427156029970934488308464670224720577232410832913448358405909453671028421224192675775286793186356820934417949136653588161361344713328490872837997025701407092169647154423912497925693065248357761191104795820677583720249155025580703597584426997068279625097647172667368676681774594277968090022132702368804939300450975662202268017789022330452598516350050186379726400533775619726137085301361708941090396667124663450085805888462893590218191360705137071966955118630393244278882338307592040615590117903152764198547752634472479161840605102175484135926217268086218710788913440013510026055649439728262055996590746063972448144349231303666671816894652120908413766830605571105569140327516686983661668740044456560036452226646485803130212561937292626895621799790151627408646950164431146072554446441398969035278188117463288760292954008675404612648337886603609979100981297596170478953168201007327198298490003180984392634771408927461297600331770460622382815581745320750127717391279526455319706762779266574513542984675503604215 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f16 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨97,10,false⟩],433), certifyBlock [f15] 481 36153294627782836573428836842362364815780854680002340379468510109570934603822317132758716214232561077403972386809656370066748823482715254096640498894966833573289230687930146619150655484671384110377385026415333173362089393381947857086708731225737617686181544406090350934143599195736328951279297020320573958932395800898337473509400535016901077060828248697120270440480901767265806216156267614552602756194910109901928074236012655543359250150307800043491600803577490021213354500970430603274724885981200018198284269895232497530237339581961864993573335184601068724767377502165886404594058065468572283112196121480623030190373534524278031149752010482051716199995115213746289439084525667450548274092623861071925158936051997144026255733244248727788345746171831619137176612154354222724276823191345873181506470183047774660487124369810767002804483612572331937548104296271526794338093636997838467334581051094602665863589769678448157053448418157469843262523285847851303523475794423254548964463571522195721679464142784638694122320587555208213140844935016257203693110604863286983111685061223089832553963036951162062497048223825398579882283946677532219991955476723329464500933502732192828911634623737093059845216863743210131730598068417092398601746879480847278772960408496075806123903059344157834003145074454278694077164167678844090319013327901886736216626784771414419872124296786774495796055834263356399048409990433249413356176297704683875339812086725466113920485075620190434645178909188597539353781132138024227267807325129072480433297787874708060575668875744381504315677060058166037488545447041797351853289803299146663744081756095151022419243946467667440331415604244848685570071195183238208601140143478218090567762216009824678837078627666854391 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f17 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨97,10,false⟩],409), certifyBlock [f16] 277 136930484302347285309393855649024460540942317226131500240869423021154110150634219588201030675256126749221255997810870130768827993046083147858677551601276628657669346950238059598045559433086610878481917898838354546437562179953045086662988722532437874456630357784993668678504538569613843845282164555409874403058779814004156338384257390591135020703171041266436910001136665192574814281458555213239751262343724976389358195888620561193165710686025841375347289658204755410872463136128984713882612274454618259336838564535988776406352357273640727645235939136566207789417930703827938246289430988186643600758061328695402702570726496092107818412007547845212056042777232102690871730650780524375809588676877109435071052226264793965507297157661822446213637218676091435611975364368267895416342240575912610382712489701940203889635982692684002261203369290375218293613986657954591171542736947304873567014539039765767407548439612250300236618069587909848750200735647477211139024275666509917472329785265478310033319445252248603470260853799420352772436233409495543 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f18 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,true⟩,⟨101,10,false⟩,⟨347,4,false⟩],22937), certifyBlock [] 81 1040587448948148848017114809021523891663732569068300608386663043432052455063883654965117941027691491550480229940076832697848535021250630783399103018660211973227738688387913365946733803549735495361881268800232254853756605929086432108707663191184959538824889916707617084206863712641842039767036 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f19 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨101,10,false⟩],509), certifyBlock [] 513 100300142624969516973818152844226862171308688325036695336512844555981507888381587495711827120801061734286988643949820259114122126247963817009182720118354392959797561530920192746891086276196786213930748624781889438415985377599636626480766595292948679870957501711492659075516588295553601911967052365138441012538277162762682694209432353889372374896306676514030242287981015176860277574902473096069731191884568714357616727157861452776169219123021932449737895627955312371643492511580418338067153721270150986588515206247518440463230801112400319154381592896254206948573443322221943344585773675518931935350020048165112265451273623692154969058022383949670146646109717768858550134030932414194809041396590436140349591077398788358650216565798370465636630985526876655379535491608224856131339628591269318634267071539328790046563222467765188847896665913767093579751328783209939923564603643618671488374462661488529601427248142599363300286345957069883416638579412453540034380068356031094760881292846580584252938532545641621332418170639275077258811020232047856613478479592789350687635811602008777241656696672802755708087609649642458431918213637619333512336776471813045189806553595467079764767164747881569652513399663696607208328888172393182767902505498297677962785853409158102953146679313772648151612097071454458626621662391829677825197672354706016 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f20 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨101,10,false⟩],389), certifyBlock [f19] 527 948617051810468965808022549803211893290334837663676101047315633315383557967633595393840003014623400349776281070153431314566076413731330768543689512247953420633914067326922877541662711471535000546706321263539996126165180826665277737212439990252741226845120810084516998429722976778820635562925298578644116008058271409641502794450811189537696025370180463342426800823717787968609361635439814018414334790588177251313035627526982998631939067449030230631397721658667647787659084158730261649143267109165489467869937162920186098744598280300332829377877427442317902365873749164844919874446829986188350572685598302042581493322463138193416991174003469629484483953678334799626114268173666976273079620327202299449187027481049232553827788627528238728686983305531194924698122460226126296467907128196447565838200726135965539061761212193253581563969384095150940650382916807718120324709159564413616943494178191179377997860559987142875392247192605075316487019420734029911027238771701276559612104255892009269032808084150817079888047093434838627145242841125862670435153705907048677734434566811347009097642125480373396540446578642643587797631613844177755121895037594846358144112324433394041135014935009543281116991875690976379304564689835723368562604251060928302060332764575506889134657465066627865307826453004678105996442746258221270208118667209330021326416426183021603281426762007920232789881912295711969047236220128721104806560565862974487046050578568072608942632911523735996338331954502738928183852548855055882949181861734147453539613161441628070011662493491900902823908517659399551522373787943415 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f21 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨101,10,false⟩],353), certifyBlock [f20] 272 171162137468670396693258707117015868920030599950432722856677237205051454142183861282706708764394858809584240471299470881969702450502206511395418143561555943534562172755372858011912188290518244867414387530548693112500655003661423652383530782928992114457258029957316589483354009417748035478341937918724565298468803564790588000284992478226625055175900574561875773386682703103659310722148786057621909206876395854727211592770285264492054085860665484858490387814882681242571864099194414957891019225393365455037362823012146438092053194810586628148648447770324144684701314908953693874195387480835816442453228577704093986038589286909796528019315103324515621731962363458213316639254076519878055289750678076103586439837690989264509408885487735674253862723176419574764151791893141336704712871864533021956462904127292390426879645188507212460313084024741971598452508001091687706193101254559332458533830822125528219775311906428104086820915880065836258404689682165064552345732876070733980834255799403319345654072858471061957455145798881372705276444001192260675797495 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f22 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨103,10,false⟩],443), certifyBlock [] 524 18603008939869681495878474582569532119860837857134660652833805730330804799655754445790401395754363300874128895931129732333434258430573562719723146313141484955429178551703027739590102613252402879219286703553778634434695863046710683147802354669434152537194827262974902712508521140330751518121716813971841019325951231337310239312368854183732076952936735593167116821094420672603791401701974312362785188762186712035899475273327650883633755141802772046841075204772039389352932298684740317192025693618949466004187867477118523049231804045908696721780147273911971510450385185880736216987771771196571483865776828101890413924720560595012697448292221982504609038467956380479148541083622467422888138220863371293483169930517930004816308282944400282286379240938161601262092852777470031901355417885826329327782100835624227333697730209084004062536383805579320224081721643756116182706743216344760528891517093422434591646631856905998273137649628645149376814103617142828660134895556157548868904237988066860944701043704537868145167089287525859346873431903110283669676836515130251276195365980417731504668107110757977507063168720112714564115946356176334149861790435710708418413168106428990886805935920084021749586369172830506257739876576475524270144049623624077691333317397426398948194928213178157987004983147671707456506971459191294810124039700983188530990615736122950400723115174309522771817522092340064 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f23 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨103,10,false⟩],349), certifyBlock [f22] 498 44034503562930489325331149357522429980129398822943141622107101106223790139531044890556546885393262181702256087079754169953886413650325858737886838131052665863372333385332008890603124017831364117329852522527492219605454890840947065174630355523500769789018447987156889284918963004327820335588222289825826645359294051561000219464149307467949926276570164062662927590844276396372058932664400094184831653845668626841986432181209043507665766289857163407253404810413699350432887363572167725992352506510544674456000538042017501836587677269339365588399398434267678308421876740204963506625815931959046432762998743236397794642509948151384239844844103512284746569943430365908316308589232886387744079423266403847839467985567274850593007433109456096044744661773475085433378063051546210477530409657906672939199492183445615565727365348920155290207058637705101224172418748333535434247174386694815742644563130767189545011880806310367445898124936715955898886068151822151367874207218438493476176537861184050317126222333217335671995024167858808909252352759304465946323627845839012391738859547467130269798247875812569078382589557224659386018188115927621360079671131002406648001388626559282343487978508008807655688573108773089600489964364461905068352442596063433105021330276057478840790843914632770064811174041356907533091818341610855314732495186162302110607382611386870820258662208026145284969833485969675641269325834159482419915088691220316535983462880268853747328161158759912739832322148245167885526679182937119675889478746867982030989966336514435906764755249627639 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f24 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨107,10,false⟩],383), certifyBlock [] 526 12569233116854598594040385853436626791285121427727512077178719962452416309327839463530168670770233920844881411054180390258016959443068422891979228835918929047326186170546875893641590322282269317776999895386553211125628725095913403294559756234815859986080107609056811871790621088713178023729564933370525836422677691058197140590499366995886823820816086487981053517311578472014711352521061977155617553623276678789294577204470040075557196277067987705889347373898728777048659372715430742608246383545954319080284569901183163678351878902186994070397731067198829824876225675179269786604732466073230289731218974105062563289234020966009094830550448568670681637470389428318615485566104362221414587971462324461412233813560868681207841974927285216687758739126134491686612804877382805176819067198737369764893939859772074379405535001670073513181243831797061269138232889622760209238365121416719494821716610010893877875341340096830996628602928707921679336522777389314667973604789614196773341747719098524420488711080296491016927994389247186292564770322749095346585042781389150473107519440353188474888035682104269462148527259375823049380560908647872988946907425258760384942720423859368269545651249953549615203214854937835661520874901255741410776110712940378682345118951859504154640326110863486465670363986636529738797166938414637362302972911245377904 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f25 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨109,10,false⟩],353), certifyBlock [] 524 41872256001695058766815132520186045649677992019741530170705267994837948435284869873192810154552761079341368137431709568974663316543884422960512413799459456750982130654172052649779081018352430973223706515480450848009067926425358110103077420738127661801535185814306180179206125748276703475113177285018200390103502979740483388042680084991530645683195261319064798345738875419700857079083867038357250236680865473278299404306736468928168010885171268905479403278472787189706259206448315961858867088563967735626234624008945144712414962854335009582913674783689255398489733086612684496477225038922858081825412865133618282405143897565747715518553390831867160992935381651011976805229490597239160020600765257331955606154685317863023514724162518592176685275880640735493078069742639634303022391010717468290628247115821532528293899568914220340179551673486433382505557243531161291068667007979636460539002834143377307674128555731572509580983004069704014541234644770626358215466870344767096350994286919483515411722310587691444750220757076364495577065470637488234426191332219218720005384649544198480470039100378697351815043953294607842055174554673914449415439878266079995506888996869953227754722026316919718507630120865129427596509482185562296215716576265950565380839817550510526195843779272614607681451092608932688443634610389360 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f26 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨109,10,false⟩],281), certifyBlock [f25] 356 18964073804199939948720208403259973727075808837911561885275528988654391904552703922002568620897033277284769224249375162210109038017773538047968123991495372946477711690723984397315225804058401486081951507697784991277092978449642961064806290672325862418470798974878284182920005125547799284529665019282594577663678705307949564877196100514687143764501752025964704380174189308359215964433786360517756306415025960691260847339110678315546283811026890230655261830186345133599307054819412528320835704633281992627087626917641869705068535477875806718229161031577551340621851788455551135224334438733548701445530712395081738693514859309877555019268683590228739097525584964797132129297423128386224692303561495015298845095373252892752226616752932620716151416326597145028165634704855112108339293561943218299318333259514315458724179042670640773421598021516275531982643693306088451300870155570996440621399486065652151992436636865798120392043304569581601837038805667079879397391745156820019659265353184634940382265945460471885082945770172797371126423757246427028860269465993795738490425154540654646630084534161795499927235397814758778960888655182608297465461658022208745806417474676726934627298780263442390023632290295 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f27 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,true⟩,⟨113,4,false⟩,⟨257,4,false⟩],10831), certifyBlock [] 84 89163595172940735000826296158761304460882039196051456754543308398000260943326815493555178271183062208073632481092165768097012077334350250968935358625467371627019421005700294570633927294068400221886604822076747243575484609952109507692709026301887390975120804895758090569716056820616833674532136531130011360310815873194666571609934180842428665195516861996284421405944203067388 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f28 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨113,4,false⟩],331), certifyBlock [] 520 361710481362389613448245803052743580550755486321406695913402818535976883405392925412817008550549630500734592944437457523533052448540301500733301065657156117611796987734233528651368311049745129550345732208130841939269174656675122915175290098514146762886110017166180525592289689802088537149729799015253213306099129060811793058250335364364427712901666914835961663537511206096109600236238294740035468588384590362062414550710704825782543660016311970598985063283229887368812750276097197236979420013395707154247658658572824735103016295307582438035545518708845663093548953685057239772684166712353771636326735178680285340614839342200405878123553018998079017769226080290502160144038134633682146781892850978681484032304972166103909897453992288411977766128973553606053574410594852871133478872853644790347433041345637617896938784950910945822264741086598388978781062032731585880718317444038032544641837738453825266034632898806096712822788027714670343479338868332684374765396094271965604013468358029011115188126369868187545739705946537953633427243427516345942753502260183065337571035647178551699248679584470836577693167438358461588817343987746452729886040691671295302173219092281522159985500993200952673201435806206494717711297931317615336944271984 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f29 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨113,4,false⟩],269), certifyBlock [f28] 461 370976968067267108315142168839436117608773202320093873038460799537822302258135817867273356914364093692910965204554229914115782818925151663371749341454046090317390719486833033508533982589679409698646035439420620466320864788961583472672638718171511169532309991932900035525335866915568576446832903586743069187923811428281589405617291629294693033211236843135594401439635475566674528632066406474674368866465520874086883188404588158556680427918013567109139872697740266925009278418166568530413213163458199966390990834548682795277182603892297729338175725970776862058666000751830196436477103784132339367266925505072313002313773785295937757351400548175081946511143675670523287144221705583143954764838294668728431408026344789267755781512489241123189895536275804707304303132270072902658146156451915282171822868135095336704709232567573276784058665211923879408056105998719185069798843490024782586552673500146296576925530748050673309314817630759006636205511576542144698404923934213286799206080023601643562435120838695949675124866289536658204338068243328662902059855514792670784120517774186574551831549767984673766745458623062172390452892381068056858912632234921953984099870041244774503947783898053975558478382053681314298462308310843291130746486734251666181093365057928662985429871542096926882816789408654089538352236823346961343415142194395395693523051359819175726589829231742180219195569477956538015784410603547560561223575673725589031788264170320720238393170411994165727673405703199097335 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f30 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨127,10,false⟩],223), certifyBlock [] 492 238849056548642248485418232188477561772993391198188535329836161096678074976251990851145872331734561188092537454175061081680535058036972694885661287577386884364686524473040887421473026480548832509258475284931030537502240128992700959979958808650401594249268585689992200321354689391089977772878472079925875482056433895234713616142799754699048644695929111387836965536639761638477172845389476013702075477909098969261169278961920568962338828580598560474767966732609551287807254294213651867542241025060624929220020879624977613583869199272176017060954284605998187581560137344890547882157835546359814819162384582161457498879327624825394457367537423158491386731364701796035588763219899324908158899334770742625241347263657023973534084339948980646647648797396550966927874930321438487633743187025739277054020030728455005734602050602657991081338314105871953643016453889867667644432226289246845666905495966759805480136253265275062862366555158053641926274400201151030441597342488081884738034873538659535490261211294129877954404533829406446829962132567305697397385769514811026347930830322411934599590839928682153070811057597706483950860142459628417147095575824271432257989803889462169819753631253958440850976491984774426792417090505965505885131448478584352262932749054141140738239166482648814985783456401343306875473749459286756451588547670368 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f31 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,true⟩,⟨131,2,true⟩,⟨193,10,false⟩],44059), certifyBlock [] 38 1149598998536945713764824863631120117774882837703758933801482268460214359295135434242823231322192838411445045278931596709283952366474229364822827004 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f32 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨131,2,true⟩],199), certifyBlock [] 488 282585410859618023540096604878317236121662482466734683194607505261369238925407390106056747784947673858374793892631232051224918528161403269598868052309932296368379065431922270572842872300705977913644904453595184185713451364456342631202556790556858146265047959330622936836840184712875343952515054712892261861249171223093729465564249364050680008422133507172386046089584083247969865846462907861706131370469528137523301575842086742706234979047649957626526327845501346429157171188483374284781026702740310101682847835056877947310062853472197084417011746076084209026950052214376295200578423783954412067650620873965693899990144780336293360288356673288379036097165287543237303150482823587509125720182312833273476382562637198298886043951019285063196195625521863441437232122862317700456455207930741257570121565441588479210608592531530744064001740082484713257064291114140813785367887231241212042087208398166782677364392491442436758527300365184288027605670684192047702946359067330719696764785340252131481778756327223456552891386524492791120692005146172373044341712353978944201731410004339247820546114074374295669949272030195585228422688544211112698102953368887176672775444906698986100119508186501790606626973645282776959012804754900553392414358499026572801270316013777353927610761490471567080223072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f33 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,true⟩,⟨131,4,false⟩,⟨193,10,false⟩],44939), certifyBlock [] 48 139434636149786122352770010784918653528174960017154642112585552210805612118931256107399786125628056235486174487529648699364933363701164423511576386889857970615945458400585724 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f34 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨131,4,false⟩],211), certifyBlock [] 511 940051263230666571827212588936668053030632115903522532393634346627181863004886410844773836956128882765096866605784524490775140100553808868479865147341227100702357305460542647672343821393040629079166710158977363835242097518517626021761264979605343829010177828692649991402399583663913588027338950807367699397318968136183211405228689266994442240572539678197013894241648957234970111098375226471431911152796315949201041943969218413868515617625041905380741579031938017013738835410829511965904600947992503380486238700396663507987366527735154389245142153456754651893179322412175476756832913291872018017120596599370471229008655118769834449562367058673532691032706614515320569655958392613138398237522562719200452516430040447863697379226024363516327939152961256482310947995159674445846621556577272798087905549332439569265091552375400358969979218281709029749316288469961796257964870298302095074958968239720160250379115223902548300405196319045522931597456403283803859639035061101021368394978157825579769930275923473122555852986073438802332174769799096482932809555844178412515918141438108256191772728211577564275189175817062467362247657720271429890074721668090308396977302720241880978039486037737874331890111394857401036819607991282627281749395798999356671213740169883742560 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f35 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨131,4,false⟩],193), certifyBlock [f33,f34] 164 6293963417011891662560140507558802758826432378474769025582841949618065697783189394245803343010830851167823271925441202537338738292092420882766343381298871108940906452595806653284332924014314357725243414647429971811478960382965050295158572286257905697544985823304536247096688623308508998972764548919736469953571797921609568338035073382803750848896695767341627727952902926771697726051358924137233588047123676260749663412401609390242003597262712867502497737772962458907333447412112722584190557480299555402946341459474213911946213079051457703412658096540400664686310265394002215630881212371353081693045751 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f36 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,6,false⟩,⟨137,10,false⟩,⟨181,10,false⟩],72883), certifyBlock [] 39 39776560670553072543325154376080851770298542925120520105285187123821353158536480690486749471557362879766518183707970661043670961850964929083579527585949391084389550348069130236 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f37 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨137,10,false⟩,⟨181,10,false⟩],191), certifyBlock [f36] 41 1205919422757888150430665741034832396506528378026992367357931250606756236742831796255024652963551573897868363547161571961781784760349787952489056628151822092551743969307276817354162679 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f38 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨139,10,false⟩,⟨179,4,false⟩],181), certifyBlock [] 150 395931712239930888246426800692474578366730809587629669292312502018767678984178783449834874166143861915536934963243313383297864046891055759698379715631705456033097601231868616715122302219959630542186070865404201979763121623882406854709926545095793773982043716312964819509011839499654039578567759993154756530394256539445553537331573066329955598959781175078718629474872905121086840258997883481331020414353531853982031141904702666948827251529536592403259745413520020397903208959969743677238992926464338032656008876566116939772 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f39 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨151,6,false⟩],167), certifyBlock [] 492 3072604516274906027855632126719172087606352898173944473076364041004231763096953440964416056844703636010406696487455288208073133480826341983294680805002508471783003371500085840068471311079543470023028809563206021984592168263066201994914193587357409342665792418970866659365862945746451130878966293646518101596923319078989780256208355215608730507243813831215282284362414813108487176112961631173363716267852252103394897361245215413120757581727402270936115775591424265746978145522362771567252981652211254859868992212817675578455535471444009564354615950652775819773301580553132664046860363483458313524116083066896741931645703013424370495912639923842689153302165338895561641221200997956351199574567649089391958366841039145201533759845513406877502099014791497724054706937991775057215547393879178953844668951074963057180156609026566696593536885634680644773094703687729880296980413534512852717707208307103695753365316154196536723877465798371754076291054136195939882027511451441337059381068210272286889115519394564623296512641940440362717898261500887908271536529028936367127069749687412548849056502478450452959900944781802275948044032564388196674885417710517036423644682710212423826383814374817793241228579951237783491478519538517553744848954949750296482214538435234179798186451912907112001639269687418967446067364453217725615065467181036000 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f40 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨167,2,true⟩],173), certifyBlock [] 287 236676241027250219423760678827992089264912098027177787021273768906779914592816094619770988349676484977044613604725460354833567134105948423955815431349558401465565519281625095547436575136376297733288406628063516561127969701897576431232026567603750913886678725822435876377554000016564353848631064204436226678980864960774684538882127983426234786403888538781430618932360452877766248957847872065486367031017662133061258496417377415449308832078341265032190123206652778524384043935457258248060822623616548743887846889847931073386822937057525218598857297860109558081519953308100267984835744511949347675187625643667831029296269183310021266667203765094067877343584 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f41 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],229), certifyBlock [] 451 55682278362096606440562241108013577962338419156755483768435383203724717363947064500951105005826284453842625796386378166502124025985971454968628552868128338013174725430851734383011390418960611737483803128979033728429305388116526964287892572267398356590263779323636382926280765940947847631919815535624668380072081600250506816768228000112269360176105750234614468611403422007403563134263986457761107828752761080265113823637280002037161085790527494516459605711324570301805479442167627529771622804043846907657267393602955842218091156105039687298889677040243385953544742226241623305507469586941761604379388568462744413183012949001358455418162396871745846106893860398790795443575282118154219415937049526369311488888348860159375567463714728225528921135863811928402249499558503214787081707571234357539103176210271850269265135345685874066371106422968632915312203056014504625120053936352 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f42 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],199), certifyBlock [f41] 431 67503120613593875043565550390798476397528028006111560017373484132296213016935364602882998913306189236542411716364215010703872500262275732343557254746142406861726459107183972496708152908859688647155789022320211237486170869183431857131486435088510009999111504470957778848738642705263647341639920881460167180075648706333839542719113920464714664509341882978233385220961450012921893716427036951054310039663637135828241956879049347332164029108106920903905948266658679498208278561468374997365583763732549502251796301432403651308589255325010650800457711819243609164052352278097232632555834033006305852188478178682394545130426999166342806684992807136012570456337815416576984893407797234526777635809411950645925069804790006981692628955834241721217892545450080919276006676494581092553674940990530887249540721853588141131768169197202135360780980378456306059216753252907195346936505705897925595660774393653666426475544162472624805319997714933976969664693325232857102014832849290940795788096442592695389709732935102480993092087 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f43 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],191), certifyBlock [f42] 413 196965481297153101633895051921711752984176291867218529531052317026876929713141946781539058159368623181089278426180519892035001813313181700227433769535328509609084526431677889850305469211103403765743313076137193816391312361284313989627709133119133518704337334554233110271891009896543144567237271168078006104095244621925295420212374759626447323263861803224549927716040263519243994528156395526090988908929490179468002925731141161137786076826776873640242886384324441223602795250148644074928585765273964807110852804862020561550163862969429671706305854863007542634484262907003799356739010005251597222784433612442585639568562961512116856273376193018277681906716916972282037719734936934228486412832054091830412295432581782143556770615688641031615607583632538309076291511819618236326020532452370944498556034762228802606599468346895915041755557080518372198636811056051866553212336138401331601303946562855823379122592551922688941289496109106359259842365320208526054344624964087 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f44 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],179), certifyBlock [f43] 338 1899033415780995942710325095929701093963302130531286049262581546300008268886192657506537814391897602203031192469068711145955017214693201989947835373843284588892399682235677642069528822615165784369299376523356380390645240299513342063384288401503875241994557214867133745607258893604536858179090511938158545567325259850081581686681714034173225538025646582718705804663211442914698765267375300483902743211340619305470469847218707246025117469642429092283100836168246543122718708364545860612212032393791997564605974339262479168773745094768725193825993102638127982408932610995964118772980489984860858071649565076979310441621960930679975464813737635653520601000544756058996545321377435122818803885284183109138718069371714520505567903361524958063957368606235845139922907074651968106714119908696482169255906355477086711 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f45 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],167), certifyBlock [f40,f44] 505 55245913684375383882390317717457631053483344133679298931812252528859446884198251777442926973892035822106510413864524523117429368558468426350958434566439108925501789840296491726962780199153110130065258458046515639048281313508771506250137339499725077269603834985490600181073447381010641347163153850443945865338490725622221086954170883835372565354518880339294079929656514190843468146346907768508442917075435659367900656940505138608312630068724501397674515906604805914345852177554112942244034257450963106761825462855213923989906187828883209440137629398195249009514441580454952621702409324518497094481368418152895174895278393599159350088358198838929462703754567223842612886474718608285351940202527055126598881848463046211909001758967770174070255711366617767397007286841398137683051881427823663145839861170491556551980411034736819265915993258404738849371437086421849156029390256103567958087994766893227823879412914898834819330868007401307185374455265715824797245585496452965929821132154176228287011321534263600984345587638714138108311155282824677276130747754599605600263698662870017652114109115055729094415965484037455856631894336775138642164188513539863236065907864941364215 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f46 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨157,10,false⟩],163), certifyBlock [] 395 433231641248603795061489894863311009641136774140158985679968391460615466010701298842183507249484521170148252239745119956164836517135168706898665228586159999445029239189279451978191170287713915159376055121938890302504568438535686584304027120208417124978022737253240730287306198115173354243234053065656876640997811962511953201329518980579084357587154040143143549699274795213300465041214226928417723400187845979876211629742191148927747620348178234282820842781298047103897012141889357730150932165356514826726104413430872866559743307132465255674867888920497894866675920525487401561512764855001562895488665801915738222554696873192508606051127620311142521927618773872467327868469140378085513213868861515148823156986006857616018046264857396350727512679172378932939467082220187449989053820267908217971570885179735417722149121919735027994220304420950545940827359509854564591829193105473446739941529826855366758720715561562112761208939022973764188838228556815092949904613741724765406555203920420186565400771470697853123576243001864191379708559970216966831063536 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f47 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨149,10,false⟩],151), certifyBlock [] 454 35408569485535538362533071139196844637781992748183423654011745425896054867954574010097716087648419248315787879355338153557926099885557061800666975510068439690308670821619476008920082358384269435588429095346363144824393821803423096502059910084726577127655478590851454129597490684875844282481439398280053174249200209688235595865394545047876011443126235941670735496749321098916136358735735873830312228889500070028914165626663226086414787559631781808214110092324350621350103258923176345180566657935631396488810305351621128323044681056270684037946518681379785235940717738908711786739420402582399862255186373771975448503752244232711537547291214412908153907207333902442595154472538510887699818892489148142575234096013869995754829863688422895020350616286612818244924343353124143350729683199130788377044282083783317051666743094128068635614417789475285251994432315231316456719431913132312843877711074838956679577080177462506268651842941310308705972719217569215915489564986833849735825052555336966380142601762448657057250728562434063202640656548633864234275260405619256311098753207445369944150841938857681568464046340485742317086380585471291762083894501481118992680362917856785135412933460686321853722237564883744660666713110631390561911209345428673361144877303534332716386946128007806835231369849337548712672075332827320926832 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f48 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨139,10,false⟩],149), certifyBlock [f38] 519 4856951177213896557057112025483988668381913517892603180259003311072506493391986854594008558843895590222727313977294168624639009128553363452603164860308615660235698784043910736432871080605493877056038965484797214915425402670170306799692806833252354805514339118230756665294358884449016478770436375834205939319735030476559708617358612085554896505597013985184547970180295824689150221416309700910025979262365146237335794463186527372238513165802445999634413464677022912058931489213429664658823272969089528302011603552325140270851107581785699267045879950063520437229083141892664983628867705134983468618981448861481154956808914441004697655679184416553658351296053399762534889918231616938662157590988797208075119254085026629057260646334923848329519072320065283305632884487890576275667547553389719418509529545542620077681438214293685728421365464905065373715889772669515725684395389428586604464882767678755889216379433512763273412823175837207101126435483552439059876343242059316862030242654192622313493672282658098036737661439974369604746116152727804746678714525232328524827602560713241854513264897453247131383578200597146259860259418492051741786422847668726199339228227901814872210995609707047075286143256632876249439776760389100685543409199437201312899808979559015731651241083302783520193479666785821395699425592858826616533984099453144648739616916658179599384105192223817558451640355494696214418892193801184 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f49 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],139), certifyBlock [f48,f47,f39,f46,f45] 357 1262382392122945669623523745352156199677529426946293625598208633901548294731533095132597364941797240182537078410238850223707994883152452375147213016791491679105400991158582382890217242360898579695122733068615602786905024830962663931906210850505292139651595132637818489920823921590460329655709465486125488940781581948990736198118570930736013381786760081637175446632712035577359151197936647616024316631765205843882110648225026793406649001427014588964539393806095637197257444374029783303983208495970607905740563659561485455064088464599628040504094699544375319312368189452857473946035876771909606083605848601260818715538700660209188237602106015173118789348397554792795412614778341600989746177228816748170451472011035981935244407849000620942061597770374974398357687368228804914498145852337625946857513790294208133983640700468982404988719750926836863732625989618149738428006562764435876972810394436840094533653130704100108067819741655268171469462847103458096794603299034488375799 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f50 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨131,2,false⟩],137), certifyBlock [f31,f32,f35] 95 10085796920475095625547422185967136568031509002830548593782835495044426052564581777721853879504754076468458766704013648102831361332495126031530540092325131969210813422686654201879163250841434696561419858497634101132829976465659018435538723426960761562954810396177283370479830541365300818288093524157153431313168907676968375522491254087299283536871242028212929095159 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f51 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨113,4,false⟩],127), certifyBlock [f27,f29] 246 30297805062039887063939469530596789316403839564982355278114008935841203786431518764324305730378254554599325363358493770371508534105127909055487855031916079150095873388750735202299438871052420121908790490884771042824433058203621551236845666484768839888592638156445176376316872953131749247928326855113362371008171196996948598756090275438005868748502792157443625921917086384290126995115971566270015473673448864069859176853639897420653175757874711025658017771679843865364989923734564401568805100196417063915025152107677889595446334409440391752401599160757670659078578019230599800269963445226020253664985706906349454351210811374429558210812526494692081745784989520069232435197322186600568470476720713693690823296102626916445958088727231207743823812504020514121176145111835731369424147323045620203950008289159447006871863676719225584395959732230121142060023 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f52 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],113), certifyBlock [f51,f30,f50,f37,f49] 519 18562084515159310309040058148187844071049429247540651151017069599244263464581328802114300359068012839038351051845696707136297306676753233032126276063477344719434746696657901381844920969946412626197501277296345179768090179767605127500061841787351909639882546899884499016009632897649441375176165130620184967624792268571178129859495389013675944715482268998413616531612605477406164075922424258631213585485130787988407868405559545232467418107895190956771565313303477702249456639652615445120833744246549927165237280279311057050485287244842786038666339713329312231258664951288538674667474395264702260478014465490279241466811377277912322721059260140432191416022246329514571959409018937097142731752020460841704045305837863051202108554842899186453756370851810748964158206237513329995679129318784724597571858414929218632222581034324975339223398260656762728805731895852263385605340931924997052694081748628260162223209464587767091468043199933135468402210352359771056082127264576758861414627355614655273474750641894024430253592245539822296257937752106380005345267243901014431743799854210424743407931629204407013217070311432428242495605517428249585961290958267865092226235768857237987065050617361014191938959262907056934970876244661766224402583492972547732078590620026356342115292517008629007666871627643709132447859154123689058500136002956101950637400362585422440901762605475648154124411149550504900242585345301140433413357150379755316995212057434941363718647 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f53 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨107,10,false⟩],109), certifyBlock [f24] 380 7486075267993891762715191308266320118170674830656267726500491445689324695738219295329581812494527156869749086069802973248626205273316981290051313872060534894950651165896620261213825242585332654500821727407999370917596993718940574978791769306254689763859270117478690747412986128206616989555600376095957392505341296910055114366582225696962702469729219626182426096091087776484361347631309062534866213673202913841315043382303119925244742712000015212956150152925713560262833150616515734993543156812599587644774070053871101715343844843195820051088845405479033232800184805763079392098420207279868398112742187989967840685440256899238856391653052618779226599584854081913241132984582765027194929455293489269133978501623021030750495154758395287709850232976912378624992984109639164607386430672072695096829671180093400927697861170477424384946665124060086598604796123982062228778041036011426540265503729484574916284877107917733125665791952919038767281403762079199201959566585102698330694311373384176647620964426622386068016806891945099671207389116481444254263621851045066495340177884697765221904139570231676477664450833795852462936899695131495882421412023376790175602120520750444884590917228822300512295578142117569000701102585346269773515002967840314170034763103172556173082080627868152107463309696295435285382347816787562968705530129426121207 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f54 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],103), certifyBlock [f23,f53,f26,f52] 224 20907670471662645644504758995833205841069269951122034649372652186532808736027537823338088653776418036330243284908737648832632890515033502494048862070598599251289451929283782734150013755536425899844073038689569113679236256656020295244031753925448841828184583039360643102879040592207210909670308456619435346237090527352041800985564779354260322344430282673821115009067099621091914503810105276500962639546611187144865738009142395367423786663834406122079733956126990610057572303848367888046570512275570023753952610772742357588419393981137153026072510727547783833677203369128404972390358339708593818162286366479592994786967566370241004505043483879356513329408022799056693173194337828620560518606042033482482922285717060493385634718950586947708330864088396713034371335880899349452675849168109139967921718722151552165409751536965976188063246327 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f55 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩],101), certifyBlock [f18,f21,f54] 231 11989135964607119034467029682239590150561438315615273512750482221286252523688706149519589088099598536395480099103665471572810551371983182229631428036618284896188653501378752025108081142532441088699869431231804939593402747012385132744159255159860101503105121465775302142172332303895935463102051473454737646290706878685300191580108294693437021624321675196585491682325667767134218551997499123833861842830352648461552817696251324203365080789038010675635442369766789413551015565733439658485427652700857655179594896988608193187531273654934920293639100316619112624076533774005244654477978829154262920984407042683246654214019651610088913886359738379039272462371220557760060564294328185984096071359325687 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f56 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨83,4,false⟩,⟨89,10,false⟩],97), certifyBlock [f0,f12] 50 148351042016131466135406742908417787893355125342821222396335797869854792233530125759859666927603831881525350138073313849695438011241074896927778983000779171819772800643379547529099335402487 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f57 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨97,10,false⟩],331), certifyBlock [] 521 2633018137320717665736209861836296405153533565025410908408676422583597128799093558306396859910284618396452968670693969695554674554410112893236725644145981694209143168175764016730551794172704767512413500379215479449061602434087595965744958076047114972559166791606206562485595790345135873376810104391586353930534553811233870714865238821774783620738513637019694522901343478344840769753251845054861752985580697930840830534804687513260367974744606039131565313631141740951355485676179451310623726632398830724216592927235079680004923010150951478367214770839441584675704626577260119094929214971614076108478394618800270749917288473272965883960518852057234821632317894635289951480955590667721926660361610500768503326087062574033511338403143137085186355122602525697404171468989929353132485396495988245440392735132311565627483590330533654018109488005021547662283201078087664323593425805290987369121310205341404483536530976164152725327354721892260542363882475610727777900259664242474549463402129899055173088768244472952329798225551677233426284929692421663880498206621774789099619476854601345502028315349746075177128330145765898501168009212721943102426855831642646897885651202220368852241373628773024179318747951439051026916516646657946638331954827961890557527723126940847273374205163551232855490330399428058698439491817093557019056495025913264105896395745114637052683685947781634163399812343554176051633872791377865033491226156535529002761278585687113334323432260655662666255988598003037607615127695321371936306546475039608989626149788130893834952497537993481940787931928541598853088 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f58 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨101,10,false⟩],281), certifyBlock [] 515 129386921785103301006555989454172588990281950661414242573343622100765368241774540817721125339839461626742544237043709996785330085187455948560776403002395142531069851214529660006064362334833185926324026362403432671717714269055727399332030513291194639265137842870984044954087818398764054881461728329091773747629971892689926066291484711558797400607833015569665958476643367248255650305134767228881656990708600237805058676649154418830419790166816509685497476486842238031733661281649015464580698656953215314098505234954053711231696101258840674769532427247316808859738805215552418316121677886491428109728535458127485642323696961061925450839892926151716230165162677684867587527730559556037626458870117980482274541478488581651471576654786310581387796429671513065402113122962854039541243850472137773524008221179317357813310514741792180442330348593448423052653468347384579294057562782266966951195031342488150144461584194975415280092901072775580589471216714252422871462373477661067163691744441991045570182799598975307366469498340024511136106175738462063832273632855720367755341373658322927638933028261814920069935710292415822210116566600276848133662606988121299503162336940798569351010621160661696840621036755259062428284862152982758875122503525778436178761869226258879287510524483154192779428254169411905360209442099905988076225391964228035887853454020900977830309810437069399752146505092968331571974867247173853003170159439608721710782318205819446096741269691953881611667178949574105955647471686947564360708805338620301541469056680828564192 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f59 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨101,10,false⟩,⟨269,4,false⟩],271), certifyBlock [] 67 1368740318130976680620931193870867853450329238285614159551079715983590162783152784881464558213527858541680586457853359676304341441831274508092473063121906930418872514235956289760954497197275639257154191365288523242388972648146645415201960122505972438217767912919182365904741074846924796 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f60 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨103,10,false⟩],263), certifyBlock [] 530 320050258976005795603635150582687513543163238807440310525270187974942015040377289048457940827549343961308113761042308168240683916640947660047124386896229404114611115755726995684457244484564172045130669657733827046713422345696245333509618470397946728099671276826169429320523636879295470935220150284081882977857270627400421551775202848932036447475364691461253262583583283709940506872865528982902299780205555992347682721451335621753216168799729473687457813410896012996834502454831054707314079438369302712246612014834314699079747469673868167691673288480896841365115852190435352327421912419734565236524526358309556346558265510104017530371067826944204000388851747176879275415587319807294054670662951976023873788863712881638571122245110598931784423738140975666572242799209756224271727886958209870098700746325989234613644849296303967948127102599473768988927527998579895702024456508720841307894704032019991049980816703710447853641829617240212497079031624894839753444876549547317563235268092619387848686282111219419693019276769419808918359140152576129800680358958752395774641002979294319170680416468702223810290735935221057999542448527101912041381392287208728140815998915286097370194079384101767190111144195818612853228373047658352159672609262216687372613016901646651138236367694808657484592885355544469578778314694612763900540471790025600351549090858711585800752384359970258044896079583603640149213176912765758286285644215977841470558589777232876942127120218403602904753321401490383499425955896605383630653727148077697114339837815084748583664280917531004394699326100442185843056 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f61 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨107,10,false⟩,⟨233,10,false⟩],99325), certifyBlock [] 13 4049372469771549838897697745849756357559102676574408227054552776985490400798747158556092391420 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f62 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨109,10,false⟩],229), certifyBlock [] 458 119409628334004390370573852815102559295159733587970523336128678090696654889702737670397998001729521261223568201262565805163651341889527285682893140293262742307266911679351589284162504986648346269952515159974443193015026544499039929728752240409448870275547760945272444190319762878084589242241994910637717425841307461928900213603511162721228292561554448206113396084849491353531272108282426719030593761664901394637149077227524850257655191035042321077831719863579768575847957325471986980551444712402828796739740633573037058631520349359850582904369180231338966480134127859994120481205332363295804793607990306489704418977196070420678995578203263707121142922835241101698264891197278981043173944406124816805549519755017277711072009764584459382765448672035624581424941636547264573227214104910428656099787993368796759261129193057579225147650257241925143347762450702200500292692416422921919325028523005809256614845240993213125396198503531114032016374912315527434951439077605187742150951837733947685189763244382365183287747216736680913939776962113196296987027211556149795325521894742254649758458935791537911601171897876190892749268753079302108260046135805574364278397867220540753622409627755460917382802259114016756060136830450240186134771148649598465686133056763943842532729082005383684959315920188198101303446003516672153375172722979552 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f63 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨113,4,false⟩],223), certifyBlock [] 481 42792271843000035956354628215910853895917506035886754654442414637274617780452426156813677603955886119837906106920564421331019757472342497604674955322384162254825618568511518985952960221978346332923023720975459742056965008561314316413427616036744548777133914414393726888235287027835351338798089186366370436200675856010649760101145958314564620787252723213046655523343426835233300317823363182681714068770741841636367325884988881735703533342517991234413779210238603694958095267268787679641634708351777120941401150122558979200533631853887419634216288037696730497559711768999104473021733939093753804614942356306655842881350990418673649471367095107397917125566771326938108804605635256066385539820808448991073772874272336614887850058711254203277291768336358330794188884314243236204398899798567343612068182783374975808557520800192867926686409812173962477309874247192248663543360003058852897913229400881494033589518031300989174639565044572106630619069963448443008465795397159448662451309578958776306457623727088911597498626088931328630567767991217292594835197308641078550963935970089424950968345010757067633067352708728326445508855902353735925808274453840344313637081532325615211355101393636943673100408492069800733751735612434835304476845193082823569484311501696255066296295725006392618004100296137723419232023049152049272289444242337187851790026180843202684709880278494419808992 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f64 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨131,2,true⟩,⟨167,2,false⟩],173), certifyBlock [] 92 13603093773622818849263237251973936464531707396654314708318769992513733100016853817655257526788879476018916019916077569590502220187716669796561197546356624322316740092866470221539351453308338475862315276334431225697689651281989411678797224524574740517689444877668295940959275428232810083941552384082739363125550391105771516 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f65 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨131,4,false⟩,⟨167,2,false⟩],173), certifyBlock [] 90 61270817015713444468397234903640257650498002813886351884240180365824190161300308673957410832477236122207026719745756369543343802556280719595413437921260780335438412620207205758293415512887181582073839892949231835891731689773093963565559589712522563953153347296956925035176259931702242457801703278660032553475152350799966348890543702358012 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f66 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨131,4,false⟩],167), certifyBlock [f65] 344 56918156947659186148799946638651618148451120741084986570032565791328253829793040596992191979440988230996272811994173736998462071661567511251903002038697026261098468396142368935634516759975605906884312242052733979968931886547201047931862808210701956244691021070331702948762607363352456977863527985975782556051328737525285615238067174267026697592416816554652655542028443920139219916012736285640575166532451834483166358455848707547674928936853221998245620621170903095394961786545060919045352468472422541194000657444658315978773423163933961186256529602914744042684942673868406926217765104773048402360861128690265488890449115089702576507706425113643940585828187643322284111723844759115890199190311599892008449640884088250948904388058940184990683432599787823279274423767677136614007772962083534541238466809791530886760265989144586815543727423987334038024879212990534984237329602699873040944922738398761135105078952176 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f67 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],211), certifyBlock [] 524 474436060171225424281406402030342687953484026540411152825988876063097717961202461825128988449253044527416712309600612374256656022367117595028830994921535174858963722062119531923152174700783587574263249855290597590124018212896365007634740518908392627390257014266250545556077907193411649173089434024955810535211181908792103510569371770880064908752469516643140079686988915044427510704654061773445091398380440840878029774326824833578119101967340442444017406010835681968578633186073233257589108032437558126785050221257963860187495430567052787766260526381647988115669675333641439065659636814513425311092334803040682412836501834085599798196027594614795863229121674351179037620705373178916769282377424513476503514692516446458165724274916769215356554829015820739464952465448533621144390219609104945585470009910500164922376696722929128682906738388452911734971429653516239286016862649630574801634699671339086233094191698727720479626188962192396984750414507013806552044137803055247148123401587493305714519207296 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f68 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],181), certifyBlock [f67] 464 8272518202983810212577773431681440944130680360364611410560474984385194139396832154833005865336847043061685848625039181652873933231569973745628108388788758631833596485777286111456264269622533951574802884267837039088245613817405852836796814968213478890540364024634267140358979290821698023560425128176202099708450420284159613587157971156291191925261770081197333981420879260127756275430695681009363543537073705343893228154255967742191511794759773862491077753345096747227382165544852831113436940919275822088538029658140605264276368219074201800648443968898718034260673127229742190909202631493480921781116204353735416876691920687263224180936929411566971912389458112924552234287594085653266433915746838907505489426256475848062134470997055095858030705562162050550444045321176231223551997186682681132823558030029417926764162738332591238464690894679909930571634173999791953970792161677658069779480232076644720009031298919977607560258882383900297598273800715522432903687214331353757272768807912786185616242669969360593515008001768905252346867354553992848131429859042336861964953796934108691099866123389352454216747674849413964110889463 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f69 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨167,2,false⟩],173), certifyBlock [] 325 17390610566339174940283548159592589539854056171643328393553669734346220808709051411383391678022506287062926472668617459854032516386920926882221550346942050481460958985668324688405099984525332317500603030638777696117226887377311057684694472677285349552014674955096373305355857345035809906763820047489404410020088122959761129461398101445493892512142927965915088898662081809903893239962952080282100484771142364162191207485189354075419031481824683810482306421797877115540835165506566100346415931099011744176098903416134729163833681038975582458058535940585496404646247835488157115093154520353415415985662157487755840742035683356849480721160797535655143727156727035704266457581722348957991406347909400821778395643164686551636196056995441131034228159428144584910886552682227739029949874672 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f70 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],163), certifyBlock [f69,f68] 431 946680682860921838281141905803634824911526991321555679406957882384829670873229752772492453629672416789708391722796546675121224292516314574869570091756964611159225055820459182079517129767882481148999459160051080267414572314888685550002637135898822675942631502396191702131756635200205541821782885847747969558876186435446749963750331499200785072291567929389298074988793006958232340498503249807418778728234455332796329079800286667188256061077418278355030128910758458229685149421883479930553205900461354793907399807157721119169983844900312612452496522497212289386555912099001464669642131689786750493249917925007615993311134319656913229037884862682451031682395378316009187311478092369631642222459778228755252242274371836767119297617201290186745522406270302674306507770960142839545141403510147048617139476079042581978687400772137931355130345138739055638764654415998748176057268276616244228556986783836259017956565967449056573243410246455906038141563526297951628782992564345698993007556426723436596464608750701563068251905882293448600500652004442289537322243035235319 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f71 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],151), certifyBlock [f70] 422 6483859356284268918292014568292000071135940561690968006650049143800902986332289377372062696953992534590880471109010639669377700582845212410817831613813495530266832252179687667233868376611224194710959421017821122558309336089893321718530801057155417183021250190014970986542096418155548134717894055365952582560824719517292255463799143348097596249752133760903938380149542400722383590801912788935006788248622904763485930612639751224405256431410797661242428364797421854222851947968928494937530555344925726282621115903135010368375125713684392754344704095572742611742600361593616709601801800487522283943769167056178809315443959670257064636529754395025438852671821179196000827290948289749752090866791925932436347593225860221532761075564708913040744635482680854172575575807314701884756677546429661427944168729084619768558842858395683712285712445343774911131440236135121054753958272983266868150546554882359150947334499791515754023400371494679859684587445118763959415532034810918649361505175401293265134749334193155797965309600528282076614581126331407224803959677537757552880477143543 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f72 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],139), certifyBlock [f71] 511 236040537160952170272957654469868092855432522467728088796138843628915552549556673566561916399172383296828275252368607620959554818962072945424204377189372497507384126912622947226982171119650181550376343006804492495201082757632947882971138737880205773263605483608952296014736121629905021783906251085646430269319613217083833942986291284973949238910795226575515347390420967826697922224655016852507755508384387750351436471087788572465326198282344318175119424794203010663343622484616287936379586632260950695473403705877978058376427653246032318712043354412063942894564689442459574602682629005384383944714588380017869222712962088701936987035822479218052110963201474301722072958336611474462624752411035928804079616014116599863237327324614280875759755323998766633752418232422231801159296196762219163705222177264357589584765480468901728889104935444216304890644136583289605081014951816302048578257219439171316819514239161250162274883102386763101480566551394173171509952973951622617024502527684198676433396106535994739537054910567562899929779411012079492916701226593217103471053924659321294008373756692439933525252357085091668740967534805847918310765204751055334498639493248104181348198997148730619821539009632488362091445958442542397414112357800852586958897792133275686375592116207811850920035890395925340509067117912516397581245959299082251620422503503154833206395483710981175909446103285293883217168983115853281962583577456754462192195617491318048024970981535328677790199 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f73 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨131,2,false⟩],137), certifyBlock [f64,f66] 324 569437689613669064247398453513247373376351986523320893082464115794034701734827049664006104231752299083335806598738632340294714115849702278757815811655140509339588513777713601618744918712439637960385298391692942439629609459445192830716471366301006646905969490257951829351903885015893576536396998859158315661867868413733127274959441479171901968169736430488373418410897422656864618355064284172363602221286775141797974599981977511404290293132698630692642645409416250984315437245056815903520141474972102435871692182109716034852467440860758420584329649657810290051049476169168612757777574634428704791980767492575244466266738683422198313131421112766057417741085961831056030180606071852673934185302428338207721093491565653102227997657318523857557874624958462847188319207772559842583530015781918387584009041880180258202847289368587524481066871328907789321334148880584012464655611855863 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f74 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨127,10,false⟩],131), certifyBlock [] 343 396704909323312016854883898740065364426719277312252302772010111363881504026459508956238125319689620560275701392648334597371920902846267639153893545287566868798166099745044929344962832279633184716344765550966526971929833151281871582956582119377533905843164809224008356726873510130368580529335943930127780061543310809132315934168601405319209382225096651429888900607901714859447495770581699357927613412574916308910883104184626464655148466865412981795688614095532135843743525844191884729039074196338875660578992199779592406434070692742383516898835295053672819398171478729120413577969914657652751988458071385024759050896850622102014015069360741926155321989837432197802785449318643878788297057433710179466198511676894130417907821015995066404472933715862173576609963485219696030860238992856111632416132406028858199433601925086472625037699474858938927035492581685971287694138532598199587641057520820565427561242627732910031124037812674461920001928606271628747388502061344060853472952222630985798486877956063600 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f75 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],113), certifyBlock [f63,f74,f73,f72] 373 20893141459918460434583516743902756451853619467956778022737341521282780253514355655148118883452786800778725096853470393797430890778503931370232496461739547086924856487926636833267202831923233910450534887884216427254695466128691559205340297688001625839065911820219466714738568339091205380260022806969488948301137157319423821039088389756944814762571199830730615057686648030582365462590545669760539470319944625638944213912731344494942343643567120339837872679864446794430331135673135342167803282589297527832029109774632944032756413192300243718635135335150375786670527143069335616358945870504311465323230137407554998928210822919758609469223965798142675637729722763755256555356688745157600849140978738161839792975132627881810655058915105768712359083644748147128640274220274822763741501305299231318570059617244845834778853809218419214073912014011519539936362166732425993916213106538646815973687333252328992866374830362632735376979344389453543176456565648636832299861505500811755479747195107822167706581202922304931911060838995977692670395442716499690606454870011811423504157052512821423987347698338315579039585929207 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f76 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩,⟨107,10,false⟩],109), certifyBlock [f61] 500 205298655926139282611058006222832282576089327511090469694915290116747141185438068817873161772525493176649513158216438698045496531386087945150153185248034159095126639759423368767326068993167652947938252918573203146583810370298470001700822231962165588158823519492964292697388391242967041694833647810042410377805215304339281326173571841415208730026995910421824015509617529226813632335535425727321235358396638300990904692753643683145338051706619842701380509722469590061381157272781485814936562327777283974178423382231752616484964628291560110898768121079899960699413462413569334276451791847044823213620782812645886332956366039942699326569006270064424224403209645024771097761533020454872356161281405598326128148186220295499802321668840726186655750293684495455307429619526827048639544993657507637668565736473145597106497992871073995976013507112882161639423372532667108374292323358354662599481212980102086510125441313393239485974073319559491665720010881898205081377357733854452455989017314958523285610194255024461775578621352457522168642972580657959831500134923518663599564847440232594232641164920123017029415883230488169786234817363092370642329365498276343423967037967132744331597619904899834195857338649216817935225990075100520667461954598508679499835057478405107488644803312554838209143307734092578405488880016603533526946204387604271830615691997758098556280570967443919201735317176057677323746254096450665466044341575915479988755349588837428881023690127876424366965370980906611459586573754469554142919458818065631219031453936136868852320 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f77 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],107), certifyBlock [f76,f62,f75] 64 266029974333583740306436942794355314883811728263780746302845283715480991512793757696162441009560202223544053793283834398167584052005377742876926018606849152634182856862841930038721915938912058873416130563765198202549551662147893106102364270061181465553448243518384790235250974591569335346969760216653948407 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f78 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨89,10,false⟩],101), certifyBlock [f59,f58,f60,f77] 124 37629074196706385975142322886666433546439830243626794904550109827745958694815024306578403004989344351677168830104043805087582565534061746072168174319408831845006721724653513144873491986892486316852134971901598163055060623216846149318716275305243884264862661556683404842137848401089991698650646557492913297522122884344394850434795404099579575048328165999346299820320864115482841238265280103532925564282473610768630496620990116016628118019978450611477836224272467274338125413859340534885956642807 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f79 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩,⟨131,4,false⟩],149), certifyBlock [] 290 11501992479702463689347514829379942404212069488259279359030804407087948168064625310433248708604806471287304819280519120550970559173366772786884220894467739991933380058356066127853813003387294177628168320678613800881002506120338926031486745650055523330912674291203500237901737404400550893378403621775128904634553143214820227206724188789630211342997568295716411072940641088082992035122068967207126768903517101736671904290508179238364480354464709511550391179733102857787966372652246835466486673090637641631777955803580077978448788088778273643710840204781962610386325001232692227507525234102785943626992394867184736399819310748566739016404916180128332402298938261005693608886219208171219665922403016914183902726136249690294918030951894491967118889253271917992477356425454203160385915503088 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f80 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩],197), certifyBlock [] 465 2965366368712335704601254790870449515034768251416667921111794606105591596182804388371854339558202600168080044471584174421779353544565734484020171737845588313012969322419090341142858993374412930725310646708775411821156886963922411897440594266514130486214857060496517864118093102920946229502398620861366385970754962411236812708490369791828792589184242795075971341764323594535169181347831933538850554722039181680689911014645228271758868582608175168397152874660037245689093411061702393611475102253903700009278788310848866843437260123924704585881066486417031091624558581076717259550153105771474103606090902377896026231557374391493690865721844291416441044986382764715983795821497371031124355190597282031327433407555715425502398772772787779012055257305735486155226293379154424616803739468005030454330298219973702325703674743136539498023691467911709704399920902917088640 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f81 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩],173), certifyBlock [f80] 438 2042927350697128856392091139010778525435408903815658059563383667752166275655390929863521608207741483786956442551331787929185509976313990063309197785973807174354924470968785888691384655146818003666101022549408792279666590245779819209448764389947915553122637472307316378639441486069202086337083195537875936092339361610417939295855417345188914671466003209531117673546157434131760901884174787836973501070430069977029275651833840078683907194354410319719800896382236154750750902385273729717309879882219263947262965350739960324349490236470719670994842533859962428360322345694567373484165227127377065039489794290078578504921513387849968921301439196513912550017383521748282064887314891666905774539007217700454690638881147340137913157288190815654123990362261174014368546258158213623709883180209820345992001915872360330818858194773717836687017827602299068633602681913801856116297563181481297544153151336321744945297098699708618093870697237235078576862231047410932591984378227103346366010548310787004262263471454315208368849399 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f82 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩],157), certifyBlock [f81] 485 136401852883491008092930247687669145161454960548923700442109954598800533573772888367405887109412995529247369698751631032209956919273296904744162290480930885341358847529280164514519157372099368133826112186822495583685959285969350010060663391078561884590730237441421370517136554981536315666515017783381895924044937195982404838465366041769885867134770523911908361470496632069960893912153779524617411741640586126050727322433634106335697731421242358848532918224791792188383197193980758319675777605252811060254062229212592023121372837083169018614779541332852864864837414950106318314202171858770216380590646905593298689463397410135795302798292208525730894058295362617920986911874384917519777411421891788121626448857280371667748836747535360282975632875465068867613158660442456200745329376617129347454071236289095661966429898901722249425922123847757761115852373015570556453772637237558791104618034858794227205916511360794954777880923499514863840766349459134039047538356351198214730502691192472099126966708651178926144104613965547681296254208781151364172527833629077536578314635717278286993758148719634166325799752409493757082395065757376481389698297951351404179788428282034906730323339372726836479495373303 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f83 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩],149), certifyBlock [f82] 324 935711660884846155603686001977434482961498426302247447746788196570699394434135127905600440438090955223156027647361280360482335224914644660423628214970134492121275885067183745852434694937653670391129505632180187699561338365407837184000550047360697413452537471030543292967974093499564218010674729916256774587785754337548981914313856280519174764836450927318846588988036487466998314184216458282433745876795912055018923877309931809643002209013701511854142901197622089217927359371488519417571383405891642459904490841772573414797274254856506410103287356221628933515044652645227615802355926135414394606810194490388267939592816602514546623978198474339044511140921080419843839729000859843705831887868014614892532660442719771856229285401873713122354983767334174434554735675303984231438808191419635774793652182210583462391 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f84 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩],137), certifyBlock [f83] 485 18759207191611242482467558450563482537865761248400405415855426134855904985388956819866777291098285899479990602999338145509028398280255081761848299575587417459775514804912597865805321318978899949283082060301837488969421893359519183145986959520652896792419593165165492392172939185073855338552461965251091607602931262522524037364674662259215215111583405295356934759367088973277299127943715005393931590272665132544051061597659728481767415770610187507914051024453571766150125734961336543992753046322004474843987538189054736402415855173875707575919388743624115613572070500555873069220357614302642745760739684987992887537031328897520800319693487527827014100655005955103749640578427839656655911247180378681903634961676388786318515623841963332037006895474521125729667979835830235702307156291750834928500069973693129631808415132013852125197963564225482336963012212843715828993587846308937126793234251179520507285270140873980721719778669531337499238661230318063156348449784105890136187917788678995009753836652237792166362235773721210112435506468533631543237657937614356836744989023818786059446444013440723583132752256462262423457226763347644249540193770024338902669932710249675434624432401980961244248606809881157243894831260886336064078500024561234139124836732064978876393266112889335 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f85 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩,⟨127,10,false⟩],131), certifyBlock [] 269 27886124195392525423609490717212369024401054231740213001074160331593791499708393904208390473666349357850643567240351988160051524292782781109648209562311757177698475884178401187302901632282542480398194295636092548300061332622225490480277895266952454758551934709583633435742894239920311777925360498606768920858655673540005729584478433404722474858641996713280136476311755133099863824953717192446957560010983854492484802881389589646874932008396890417293534844397474103349594799479910987972794476618819557018642150787986611237454018537912594387171122920297667795610609001500710635409148092765441917392688234087404710423009430403861630186487062950358578259276200719378077657343286134268006987313225943285218610316612560854650601076389526750076463741093320054111245655241056 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f86 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩,⟨113,4,false⟩],127), certifyBlock [] 492 407200269266271464822857627335621853053762600463786306631874790789484131406291638462510856555349009394674531208664316354194143397878293586568309159114565735839196737030305035185638244680964081161296578645647681264620276057426532632112148301413892400165810055903272040224769535301470762695801535506846854950965489601000452321935261272987368981842625473586152223273550588252498878874400314660991947574402819212976061426642454634846946005915795469710624942845529624947584832393512196706263137765542224779878278947507709258059802802045347034770055296241416011859393766195851403986555955107722932435870511616523919090338008732424184165119772584048819276008027680921200103169272283523671744259327307206571415453678967101089321145254958016896682821022336932515988015186060522616569454096680910121244354954252212792907977230844982228544096898526463060499243903446037073662221584929265627250479152976157411051636010961681686057742472028717939821803231757902126923832302878805856764267829329080250380145698698898864173828418141398652438851986402090504581956726736487600363344049554958020211784538572953153632024033312079499704670935121939191389850574437047838914526144905179387691546935943525785939900851979739804955511598571117694478726419848175284036967115090426578570690143831265682236147031657372792966399144805944008943266110946218572117015957309702328187267161359890188282884850828363548080953461518126750572580104999248125979820416115037448906127819504 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f87 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩,⟨109,10,false⟩],113), certifyBlock [] 385 136425454623433010860826082085170296822662368069631447868990980510449645067429156732949293197579488388554756420174499102487355033624350085359345535737152182629432901224955914341373862888807867838457295281943881920270218495124030962789876921173735954856452235325315715794891066673703814425564281735779940585179827419765961827557527961231355959949403398431923602665813499544137335757588666522238312941564497435185211166673777266897741159011386431328354453199478526183323006140603529738178956686302914106666139235320796312694797037547954105263418098285449028636043494330472493157369821494407295831614569570758751473299930034786939904906214086850459816385236641718514606018454564688633102586240415161169289918018263799567418640010455799905418479225990995126809111275048523756566514109068592345857944595451143475161084419261531103374323065632443666242346175123538552196670322616317146547010519766843592364088243473926357423433315187346336502815359320415696165626858659458838105175217285291560253711094448731574873703161005988469776469657498753553975882545244499118557013778164890362893687845472 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f88 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩,⟨107,10,false⟩],109), certifyBlock [] 385 1966717994813015078628336536602407965843430484855209793753552072025423665509827288890482854583035485417015303461730329676663943680507413282731600447941327507967878470255372683810087687339790790363750744954620941035083273287984997373092991161221117797932911177581471480324006056115052926738381622871562953755141538312305734448803565659609869416078865360207987512204774029681254732647406294629076269661152798065680043191456981978295436327920631720875711870739067153124752794799038973421192799972855869129827811546810659634614921760889077686892030131939521715504544309102525597753641368025473218580211016851264776041715230540027725347934936167061874434637053046059306544827872282800474107863853197175925633265110024560391648922899021748744155801040025499937339259918313302930142329002227105410824964316323480658130211030142565101087451216108638088267730193366027428518812971144759528666746253892905981140112849748634344968328112346105418395618863937291430325512044679149225431011692919184764282010313607660139816115834230669020209286236403135380029400559353204373428997249793337115617198365546396332073236700400603500816358161801855344 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f89 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩,⟨103,10,false⟩],107), certifyBlock [] 412 15793932058083948265758276351775038660287726799295578020024026218655939765805891840589220168024578545775857705324749806589435181570988793170312306487422577545872234225769055533148208804400761247380882376400686179102163289104049062422468248249992102696280149962664922100807917284631005326354369617697278044036864723686847094592490058572401360939259592310116405985578927665911580210427850258344712606902325263279350061869740324575018367699364617659302226288947864477418850309767058275237341856466504553520534102096604383679161850376632838110476787211590489543173875595801677027758520483247230293356801575063311105727027035663130751376691672629414201843539700018999148449578891074524985456880884527639459956822960386421639797081480121025180316517862445096766237269710850605909815437954858923293990102223745890910055661904132264966560970627284981222597678946382063688584074809247465643980355593824053686833913830390983286880491786737776572498506834214060827426835823532972217461059167883698853616858756112017066143429652556140690783669328879387683893081230438879346400792634927335843267252811505816129429284685821023283912298703907644116973161694374246147085840859760 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f90 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩,⟨101,10,false⟩],103), certifyBlock [] 449 594459196995897745776379346125773892425100018117139804972069453100816598376737030318587569509771602340326066122404696329974516486838676474714030949615213303694592325720601954351259363084021443452920415512022428002121057754130507643378368267918551460297531390639430417985801530818972217891953580188118615936600185542032623775853844021206203885096328951525807906171696880394239986094272390958150348128748780402691887884199730332070678930605500972174784501389433405360724856337303251808104373544548332797599552967417260271430977589258276810499611644724775848452952532556036941624484764421726246289632035204628561184403868016007306681064324284483566910731351784274533158251165055027186398583404330748455002694614140572901474715156167172644428446494486117434565068722609345156642011504729876826233733547415225293967093379506080067909087734165615912814920438187700131426166839377562017802592267346846145150407428527493657111905857564223843236229414241345527367015007302051728962911140938733147512254846994426300155003174093094706882604134934753051810230795873069286904755809628942318733253915022281296237254623812432501520701911941609583204336751816019461926207160689795181519965865672412982817125124010617872515213716585813195626230860311275347483497801505974398143558302944804845587500789904455270899433968 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f91 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨113,4,true⟩,⟨163,6,true⟩],164771), certifyBlock [] 8 12076820473889795036651315683482101304671561659776483324 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f92 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨113,4,true⟩,⟨163,8,false⟩],160757), certifyBlock [] 8 10930441962086447559617235018624039495216932574345289724 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f93 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨113,8,false⟩,⟨163,6,true⟩],164507), certifyBlock [] 8 12001991590058452807239287020047027614065177913581289468 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f94 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨113,8,false⟩,⟨163,8,false⟩],164507), certifyBlock [] 8 12001991590058452807239287020047027614065177913581289468 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f95 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨113,6,false⟩,⟨163,6,false⟩],122579), certifyBlock [f93,f94] 85 239556351209935080669692680645783314100516194814938395919622034401185131548064158110030734572409522434061168259203127331334154477915407111465069363272117691817872959357342360411838890515111993754680907476491852393439196502837786244308449882784796751898637215381670072380045713594699461299957331768351393075916513077526794728367095 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f96 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨113,4,false⟩,⟨163,6,false⟩],167), certifyBlock [f91,f92,f95] 53 3472756803818850070482139876679679151756365525251512084776793641774169147531977528023632743014516264786787240372550500110750384876185798163935343074467847346713145352535310999415275232636197462997015398749048951863919758247486432466475728913476128071492547710943080932855 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f97 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨131,4,false⟩],137), certifyBlock [] 309 81170761361607835580512700746604191076891166395168436209313102509073307420427129176371891638633148208683276692616359923449121246727037669197248647311083820625157138596081066852133923606766020683667735934988887493706886617937531624027370988275065086287738887400599373576772583908609262880860583251609542081064058095457838428397287826000032687258776253981756949431809046234262392589115606858234638146633667300044973808499369329163261725143462506924892799117606262254990748922687107382703171798007947636497376714917273896447526025096654197119677406333268786331480511054267375545110305909970496837445742605410230913024556202520409243100250948744427970500760494227982583128118358853997205619559230605109330933842540257669446129621251881128855568844177215300107533943248727207658991117812230374749041589819012850322808517842626886825386100727706080 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f98 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩],191), certifyBlock [] 499 41695848006528360896679406403306537375212210677281373690520092041122232036733509944891231513960749865559146760319537738102403782704338201940591945249116465434129766262411410392609890938597054913953025182147756989132254165842641359217123272249821158942697547982561373876566304571248918889826179111158423156753391679913252515479363847775033239273671802489975792531688162342227083610497098664271331549317000854671861227593905514202749845930105105375194140564837865325096211649542813470265729142553777558216577955523876244733729975897493715403358804113796336240349984497986210385460186370262364739557427949068377567283763399950632144650968219062508035467935765395485557691445075750611092297385904853729994838295933786276821440709725286886897607843801505205198620722483353345675305591353759936287053532023723811483070769296808285454793985556974568822194772903533839328313814453530554884532571767060261571573703317807672380362122151052667787764285792 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f99 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩],167), certifyBlock [f98] 483 1154049175469635305678794887760935825910399850706969655357591801109328401809256579235689518063595413542476018946965080350216657484208018824848855067877355175620952888416338476330325246093250414860593901313106449044930856836244328964303741301757308129409927914814810305424801324625366509958802717959595878619958241292998942313521486353016768868969696045838096089666771460277712589234382205707233886830862586875725774511978193756111201812315068105835514855984229193465073013426740435688628564969806998700165664402322753632592336075927108965118546582090422149506042167626105977748219178760311938173209299195149476971790080285396953768664047539234319779517566533541718457960558317869107259946531366741565244935738267667097764757545584152612315394500281706377969064236912818239356708259652090033380757874833885583358254595574903904782061514057157682917260849604349607479450367771781764971084725385655127406239660101857565927736380518051531858352591224187868197192312997498407866203009822002727055120880245517073552450902259535924403224208851538034093232533738098322036888619328370362674383490607296728754856908387375645175 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f100 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩],151), certifyBlock [f99] 411 3500011241878027931281864155409136828705223689593510292878167272883576245285686333696238032286693034434611050739241519980448302089950921919761680898883512677451032219574218076439951266508649953919687068776849386658047497189384261584812004853780872022256960880223778461515232944193286226806744188331935428440077163806635331001978845064184986355188133356485265080256928996319163036041568020984023901424201125434966708371512794250147622750962707260006130875210465657031396575143227726830992593251850267555468237581060835778249315362351492377934066597668449646039319307729776734413780595912810244433492499210640890447371813293521291418418321456921709373367207572947140229740266616019788695545417984307737364666295152982450582986063777010456463898043516597985520528244456234975462317214269068445556236572404833729866073411246145556010599790295948452078023632992577952856159813495763314749966556323073145214845669012372106149426014560395374810775249007037495079704057320622155613678281839304916206071 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f101 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩],137), certifyBlock [f100] 529 16188684159591459601112095269781857519458650553657909354977628389472389209919355277715134155651326937577780150730208487938030712265143671566701925180980049536483554864409545373120014771229737148741863346307461325470976131614898932130573245786357979416326855711974352980022192102264346820540963572766586346006066243681081769642901151240835320744908548868827310388804719420666329391215585840085014816897495099199574091957411201895389569321113497112847463202539789178350846680305796802971502740249283613519962894074780703227143080976478354009081611631788905980130568971182173879029493629944433214765814478805151304679190071419642987415337661012879756625380282088975050490767413064153219903958130239118220277404877226386990520904378513404661767657624259125515556743142486803381993520502499691376806341671234655310990340844283364142189134060036963694898908242897191682115188123086968093287966595980797567213126706879051310001609030665045284805781003421448675019983170470058877553755078932314070988383071385645949814926867663688077252492634418657211194257124664013311224499530721475171519402652394743016513323180531177993385117558967906256362517713706512364222909353333885942536282730047399051756267977919369293641475216607443115996735310406645035955096563728272352420492536861018635261271194877765630616088910084357572773387649502119259287867621879 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f102 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩],127), certifyBlock [f97,f101] 507 480507692727157783566033075201759049583807854343515262509961990483927932869260620090546878252700949982545717553638546040349142096930122749852035626334943906359294723214292274816997285517631617245676857658011586625042027300899164123346977101241372914984905541067975263613509951474701626678551965725992090540896608165522211504337934984404636874322026123993187644413729545726328559090592226558464323548132869432105342552961033543728513245838806891209179785567489171207901253160387893895178736670738268894110411778307729385060154029636101550785434450840139318182839836919742895857002395106065102043575179962822914998240509491271399073209191950517986640753823357890780171527313999155678348999335676532084396440870545845627654086771102802265240973764179653368650768655647806654187516413211528280417806988145464665031489380300884097489112121133858504058640884769404405806964820818210935895343523758469217002427464674458252286008454024167522855690121517258297862255729048778282410687775046667659346890817432890534598175536677230227015311698733028332231502552599226401785033086182403326833086451784966112903142167203303885169930963367909332025644377786954180460781874444364745749259005966099234797894511343716043731519891086390336776829317853387085911958485999446977454931499411920576966509857992739839889996707919251641221004848519001448912777387845632508377255127261658570900212286418187108326441501001829272774435831 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f103 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨109,10,false⟩],113), certifyBlock [] 361 274393954673293174551809229093419673507936499726274524041889466500518483294540963848768449671032138811325366958617431059153260787022878589262150363503364670648571679628850435202727638917255980179089242592685857703265076346632029819185431032594422914552603952481264249915500832364869306630004490329163468016895821993125098482056824280966479144057205702180895313691577586657641985491079951653697924692618776448913579933526101662749844147008992644897612452705688693739365809296407436511621847891717796394884137653143710213165100052413713122624901134506994484169908782106247795071306810192195159470071299377813486827396239556486335816300630554379906340983933802886570194986199571314759849340197802157383634367354453250058325952595887599385038030263179432597069410290603192294017777263893603690909910729346338061007961569419415853123927870277962580693900302968714657597226499525657016785379453589002891869589964201845148079111122920492658897136502216925756761596916921629472826146800124469362306871882035313836235260940977344227949270207167494248610742594638983490103650179854000905458216340350994757553015795092742564213472 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f104 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨107,10,false⟩],109), certifyBlock [] 331 9697387887589923349980674298683046439197372604198719707238004892613611022829651497219148175130311488755970421039054736569950564638309692440309256286178464562284643994267958325564741064184742783034216370372660192192356823092424305060044576083116361333711611878150247311510263421487196655266269448275826424274936853340866816178489077936604077023874887851999535794346874021222277402059100701121444426788032567009113031762010978151861123575582581050711693158431338515429286713799870499434406037676048294066759820964744333974540621642839477615507335385348663578537153045527974430637581665952011243802193981531427948107461547603550650564107549842919148601489695088177987082063496194971675243694216688633366383567646703280368294352876841106189015729062104517523943156091204267453525770275009757343380806881036806324440747805349260835246648128959530372458217301270244842715026940561199729707304512783766985500334875620824999876125418019027732747468375201098759742359802634798587255425295730083737675195572027965934124942684268774263805527535505923729007584 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f105 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩],107), certifyBlock [] 409 133142624442324963058965611064603661234704630717838521791179494607148734824315121392038330604911573018997490415693865844198822405218303901163605432971707880676425444346218406294975613163077874143014128300567207579991688820480991273834593751977967085940015213021529149638108472873996428098420252128124256638103208210417528300126605617844779484962062139590513381252858154262708036915461012570197747544909770581517889434868164311295950826858454383727398609624690976485640816201498544401131166691235478304167700288720131597092079533642825976932436557166697155567017978061459081664439348984133960951411574892271095927627118563606764902591712453084299366451989442204787889730159583107444836708491690974463098895355663640801633181368376233457738385129451665256155523072830740884450162254033400659731491995645329935633521192089556007828662125438216111010561612881637595392587154387119239437190067551853381367004222486643405573039379215627059601664450538573701791195014501611987406257816983789301563741871844898961811688388121482814991034764214124407588273512328729897056567215646349437737774373823190338988944570984363962414334404084599144298294097703693221040725393368196545274015367827873487468493914436291195232 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f106 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨167,4,false⟩],44129), certifyBlock [] 50 157142262700930758864212526345269888508913639492680906665277788137480460905058115485819498152377023800794801993367746934443512151169990764872422457857428956807392269002748 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f107 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩,⟨127,10,false⟩,⟨137,10,false⟩],139), certifyBlock [] 41 419018427231954966638595724745784360519308255886746069702183993404853651570081937028754682817621132513713113520939764195638525883832331971126171586850930794724086051166014324732 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f108 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩],191), certifyBlock [] 463 639251155729222869844021055252074100252033142605780125806658742472934408816093219841516603015673901759064656500480191345236252367977141861766824807907882244041811864288511634968686259031985622249849209137865211019429698643917531314016097428584713027134385054901350939198379841068402144385087643017719100311918891639181960918175624154072852261892617350626913090573215612288073475437854037748098423874759569644304881020457792958305267735123128082201075007023280252663592766364084439388931570378915591566665025934232082722016641420109537125174577449641468417306624524711945122737450784742126399520271457167749141354185195068768112783932382127869356955993395509138066604053061510684425911056666537475276845312958549078738475942258887910003553241493978920115724087600684220187208204259918496753587172754735119106700884836413758595291595175289240202244358496 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f109 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩],167), certifyBlock [f108] 472 227596069231566260961155160261965433728432143297301740419034089833574346397611370565744421350568945629518442935064525210625602872069878198752900373987604408054592677918088383077128949696341210434470397763114352427662625778277093492392614939484467174820989916099214147309997358433510149286337801084691131963615530560174399090831176214514241359045247110180850620329600143528953537723192231227858197418192347969328183396082895782101585866469950121171983822440802977371458308437868576626035395287782624116595568899055011025601339216939437569947645274329911088107812168904253935984095412244773861406425528148954667647158148261900495250393124443878797269978538408511589233396723609047552661037477199618877979419209759019844887683637752286416126943751992899993164262240947691679652013216276037400763514587676194256227555530695874234532974866756474116290927403473302558341261228021856442046226492222019498132902863214878555678284304954869108219437528521116083467981833432132836932000988266850260131847272818252031586858068105242553329531295349852205229702839650178438036462517550079738583450103 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f110 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩],149), certifyBlock [f109] 500 202329701508452349674506404512232122645924752848383045253153725855337809732577656888000643125399519965527116525647833326720946256143708207224067649855009101128555578659768791771582500116678919859524210861355132533122081392626305769783578424823849560607595109250633143418531403828993639784429017211799593215078791348008246029608381867701059681823391108045811777835723093306154973122300446488438813040274675082764340720331365170975577240277997300477646646237207261100672277764939031194935154293471972816466992975903623120652352943663070487698991430729586517402759446971462649126100275765339604372990308116251415528668279378364275100078377213858580456756157266762109945772832322257347214811477283942052241162674155274301203592582432477759654955246966705407262452172548488841939371981935170350677194628386303597695258442628951956218566964116794024913793516145195637896058300078540094158351009262244761103875311209297699048287890177009924383061916473687087856531613756572936183448189346032616841718562338887636818254343182497286335445099212637681688986797643974443183698453519063947263050526322544965156148969967299394668709009244320298195665321788747122466835993811590003703268123837960775276889020071990234687537719420613986045788663 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f111 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩,⟨131,2,false⟩],137), certifyBlock [] 499 205960231820800327122910754339625696232808132827238109177563594632875594030668906307173578561824927003362090970840120546685597821623025188396347955331498104559469057622071199007650542719186300262140721884677622032498391768336336135471057558078491008400108004149130203768337023417685894022978195712348656216675191369430054643169609636065475409264423292625084109197931984397647834885275645092949502209879920636214493970583637058694983947842985227974207839043981459668540009732097139859434269438248283570250284288062697600859848367636532873973539396593754410951205386148358245940652145050644343470736675784492706431926539757205255561565419755857154334493690093611407953951964726686774822174736617123681409511335448718607747157620696846555633495402954039861511318591466870263037658118298030133524906106129468118433934842462603968053756448165148487297984301266839282964483615726681037131273667407505260952106294139122032226166331384873404349569321029273365203534796209846744644444109181573006553661630869977383817100208802048341482744776303001465090437523111229578325206632800110882183030266686890338933147308264717114717941762497608468438316456697805355991963840748191643461364124154835469154911366716317379476738490336588988932381724909342807581218225794028725873234157142128545751935120076149072407046017658875109032206676810980068897594229890152168573953491845488 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f112 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩],131), certifyBlock [f111,f110] 363 125164182365268601630557834195404664835746038981856914049415445893797881913487888703184715185485648740078328497795762046780279613062056438935005785546868130147975732885491331565943424851762182547849268125655953892976557727404260595654347511647601244282895129300595312445209856147203145912174267637037270540914495533300722847460822339625696061027846299598192177824139812139306986411709756865839985916465452853457940450557881125914598131732982586805991119763448410033592170689636794745739392267341350481810918494161165891295778589016337437681397416035994059289644632512162866782640760598497297479544492448920941195393576938004924098102444187540680346222740165348136437878829234029660573476204520741138665323635386283804547251185091316760716671583620397880708173087902746148726871042273935240178801817103036085635367520419715140271789252147637108325684720312797134660526168319833239280414709575435006612146391120741407559386103 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f113 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩,⟨113,4,false⟩],127), certifyBlock [] 397 79258558584402229031337816797876509841680380791120135166281202216903460965171180629415926374087135665142654000733030292612825625620161110628594863826454190913481146422496987009478902928422264985945159638073518255335809498647247271653731895669265837415179235742110916206819391895572323009855174208906424871363222719243548267461575796463206172274167128221252841389280351381552325769946746972476443153186047635297956168043524032512660513301714169876227962795702560394031831341633833579410417472662670143893797671104473559630722954522244576158508146066059273080106015778043589061093078786233602697473260686279543858977559151008849558238105442718352889102229689693932192139077210121449798759951552750262632536051591470325991381549555255142335994385376033214437512471381391206387232627149587156583269838470765651452688385420047326511433569394705654832734735755098166732580250760783151675627577072799153445203108239544783697126197490464692358968766202841851741476482508174524937800274306495665464985773969641466749550030836762433070062163537932364740463889609424994189428970361276051578504922252763368323413824537733965515994473555779267731200373743121120 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f114 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩],113), certifyBlock [f106] 367 512635178594430404394235395910085842877093986750060722317041441907845456273475082427184179675349392147531000662738494867638500376243213748877853098386391761379327385993946733846215098986941930610681859026595168199730157670236473451540255701591248644666068390419759049891003608434085579776665747243369242254573207361967232015125116890104819211729111737956444841788403465790584573501583399173289310157320655349384903025960930073971315853429721086216721975037298453926397191671574296592315221476162761067075711272931732348134971528619154495515193159783873519170646722431549350227892652357825641042072254367047432832461831080645748694544594664770731408523427517525827169280069919435415723983058768158706223490838790585704087082154063280223574572337637905091889384875803456183810269989531229795276623795219865009846600812009339916308226033167244861414107869523162604503740504643655663862362967341028069317101820762232290634077902304271997393346835810646700241917784301252460805107443895823356141689875881679444999058042358589900428120129904 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f115 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨103,10,false⟩,⟨107,10,false⟩],109), certifyBlock [] 359 24599213265689255833163268827723324441449489722469675620416588616879483689875214081951374149334029842856715087423261906078510178031730549441245825011951296931356670540252026527702851654811380361118213273916199002261266814477982931883127424619514155219217903566369637799733023410212285854760864153948115845273360974867221576509504426011652361756674751439449247280726101895572022275668151870696253909248933413326969299051609586817974858810537902998647605304624116299478203330898559391712897886904312226112472590985767027749871719012719966288426812496519674520770114354359792116863907214406473968050653927439874008550039743836688518527910362254023388469923240131933978076080654891546829178867663876863940804155895299532417191350527560566873623761614645996156090139329979953265599570123167364256904099761976537048717705086817996245261251722479518406788880200617865099799698793473538735818785550472881288181221100938378793920944774350528061159188070487323570075273103526316816920904056930041175901318504475562311647403358134093635881389558327443578281499469803016896063446022550240 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f116 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩,⟨109,10,false⟩,⟨157,10,false⟩],320923), certifyBlock [] 6 5444351717232447450785550431329415149564 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f117 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩,⟨109,10,false⟩,⟨157,10,false⟩],237227), certifyBlock [f116] 8 24316872667301701837793904600690706971448223850887987061239 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f118 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩],179), certifyBlock [] 525 60136851275597271634787253711583561459897795134977823776643251202619600837184193175375729334757290474694441170336383687624383023380318893771539910258754039616733172156389740887847193111821155129587317811608814188064470284031040570273825299905560591273636179087977383110816571783912164551943653760097175862316643857946113915273950839990462120124390156642654787368623524694111816090518654903970537013762457567318471458107432456313628661404329602799387208879876158715341432993583064453580228048829390290015755733106218194525420921807324926005115711771803794985338097285455498329717268509649114997679443654369668585620331407874826804533783183236571356784165851327776964948612090289974239267160911366619678252575787430003415749841235830704659414742404456647905270523429263694210644015897106515128757640648127064213215966352693491189590036460782181816598115846201579612058744468100772213477718517388149753996973113512251649817991664084118775199718217978892338109298272258369717964351324512 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f119 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩],157), certifyBlock [f118] 520 4262932112835903721029639664217948526222501502145620934692883936696575402875977898285526398133502547207145213021842912303059073214766746070008287986321331175745662955246634091440372557088543041557228871065070570082762781732348179150920097549236457787608662022058587304323995689216302214300636653153674940599831235191888298565225849965867583743730036307304012073887924971585619707656359258838647144638219639912464834434111742095797948167858327481228522400406615752587921123574925892540348917049525958482522227819691104910347290632994012946877407154696745106724627932093057308035692544239747731295466532263774772563054795511987519567379538768911923250571753707105648896544390799396870953815074753706156338460304894704047165336370277980604506042413784274222511438648319641937844949551052143233709824984315921751212476940435978730303763883326770939445771229858802229568802121428936779247296327737451954683071755332758558292156832710130724831468909534025875815144902735403918921190438440056113683101946099832648683210303449257565384153200253833623993774459960177260552713424203412671851104333032360119826794459843199028592569915495581536736563781274606046285976646999362033910137809856643854452523511 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f120 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩],139), certifyBlock [f119] 415 29548077057685778936698201891577077547082616407666445829789249448523582280332889097196750733799867866808814960528190565210442027757367714122594229778037199234641707161089740560723664763435672110877864947423229836994437748449002377243650600337705018888174128104828240950514275169612523101635095689831862689019580777478915380468788997537404557277208050152014205016488838212742629558918698247590229584626848837327536568876354166250499551514718540271982767963000540893545485696855311612141146317935674783706715635348136627757358215161857754862064105844285711869699897078814524318304772071172548530120765726631068984708094497159499630166479974007360348230448472021135298619818359959590850854333961600369385263334630029076087294058169848574671902451722581545788859975168109445021122338875558248955083171650496673901123190197168260949500625822642511798932142188009243265654144263021384924828862775055491436767932066024072764450499894201932387768685073096454526643125763401089451849971533311204722817475216164090108438649351438839 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f121 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩,⟨131,2,false⟩],137), certifyBlock [] 435 12172635469181040513091348628877285474340813967273825124357905082135902558648427507606230905286887404893787458046656144273162619469633686649835589524926083935560631286573363892784199162498267115861013667319995439956418937321840233977067156104317141907508374831103135015885696013752295569862479618791725630101256164371645514198230523479353869425518018471038532706395054644274872102312170497927859893678145827847822009949714060690979196824160624439715825809930638340056315404329211031454102928285909048994999757635777474981721584253432241433049995366062724791905994878828415742691438148782793798165109103565031113478966735849489302323122247853128261287780353205786259738834059506406899990471844258270442898203286455169798659097527414461695988309685949752897757167058534254789767122580272875557760795213811573267774303172657471015247032429782258616488295906612119664669210464293561003383654749724407927828871071387302274685985897538687566405286750692283779524157652752228592201005505056846930660077634504097392806779047985346114060758672262593693279880376443695141620559879934436616796354298096 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f122 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩],127), certifyBlock [f121,f120] 448 37981517446459573678930583500704340192152722161900208906497921957738282135702447270110417161829937116526601113815968954975634118103545930579855329851604298873376929919093170722735802624497849107129392864322081468128691904951236133039103319987564145248334300051066273595432863388971129354311635484181195525304834408961599682816946286651301840056558831491680295708645253902490932816066711838908916823366978113610801680053611417721568994872087382543412217629803772920775705149650502198176624475850164161085062859633975907003297644058922587457930085886870193244585149543308614593253976884897811406407248090782075981982552275464717353918227884459076906686420090894344003606906088461589627792204882121643626032323356735898251743518292108112735276296265482869086602228878225776653416127413568962860296513581534956428701670978864133111214609046651708739646046899157059392812231522564276788649239967855332222244107022409655176212068856233700937164310241412755263440011787910973145859589864917241323686967102757027113283272848186622029185906480344764445842518384604434819647359621808188975147403996578684751455668242706448086850960079796736277079890517969307314577723990603272818150039229511933252779770506876115138304897728551474941710868514534130127035478886065712658121719 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f123 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩,⟨109,10,false⟩],113), certifyBlock [f117] 377 41588534647234828890143353585492239658803327243233282257711574772119419389848998393685060677888389336798889973173789420784173482628331479763261261559410918302705677710712094531891868933568227548535160276549463758811434776972121828627310632075935990460748552752669683479664409786939710688414805417779346086666587553087423454218769223282192492924320484188826647117016471805704336538155581323129549741989906233212722328591918766408245889967269822558392394453508068131316468901853343868669421319876635735896967247390494035271022150305936687871657118829132985916712379567845259807594468972690424172382358761806653178185654230636136938535326486340105166453106629468105004661506326433079868162200615972714213987730579760403675616208940376554581649715356952141418109736506184029768171962344110102876086018887274831662006472222131953138431846004227683377617472562683126472432495230417900180836652931539000789376483121543943746106239105243452675939355170589826671758969276738320605319368406651259856186299269830849557944880566345119118754083621294207167775112239956513834300128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f124 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨109,10,false⟩],179), certifyBlock [] 491 129952919568340154569745149184213227580602250391191066182634074736280705603821303669758497997229592728335785704239538037257733780664480038190707838102499806572311639772039689472909583490958068460865637607799411466519714276715730232395808326616342879611312641269707505308062776247665668092644563481326245335799316079859351375448682873687360027194260106409400813457486845400915171657717669033497489404259625112556616431070328153452779923714732518895087660125271544451572440982994178571957044483058714744918321698756452276691598723596687259833764989701446604537457036261041154339359821553576669572416455639691307393321303655718059374926072558095849436903484946166708885842620960270764735253871237945105675815016502606360757969530229413789928829383594627130707792618947999306949671518380061699753290541643264903650035934016789043934116491730784720079264998870938995005239383551875719784686559326939346725701568 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f125 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨109,10,false⟩],157), certifyBlock [f124] 496 5696406519023645017764833811032205022413059932656958102864268584506558938896893373545403544677610202802101738424060594841692076571860203737979429351404257776263359342743486923321719517710078103880334554566780477882488225500252633729116138268621272374239432893550736353828902047384119447380122412254141646138927041733375780479153594392071671737764005009631727927916034105982277034063013240420983057836163190478314747750834530430779139284262102511765020319160042252719992381390042696636749252110854810218003063714471146861718690343992623849311155383432516325467398720375642265384937434587425665063834208237049083957458722666276098965639712486070072810172322067167142305547744278814969879412017628204329670776104493259658724722332833794051745736423481607216948455244652339517100624821597646672288262040808869731859175236145716695694088224425300474208729135083128310279651443845171212829946281688051636461481060042366079725247035737325849634222368281909945154344313719831292964564742119472655343682231732972263418621668262255245603138150328817473038886638006816082826871628983066428276444301354267386841466382939466126361270260250924116977356898807 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f126 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨109,10,false⟩],139), certifyBlock [f125] 400 646897337973789259227279828255478656135238369538727457152920393538662889602096750150783357369852781653477761443484010844232258234000428086652153457098887294430316517176369750798432404533305090444213795896103986707184031336904266878426575303974437793795162894309168406281251461810768989008662636123656534292281717024642724637068856129723155466669850097647606879856402560450555671475589040833643477128462998071092702897940548843294340010128322435319774078329869140170945732103339260394479536568256167222828329248962866944979302288402144100228932056730184852187836033830156359347537539753078334197032146552651923771568451291344888972590046011043549283200046192900451844871823860373785910804396258014361251382865165650449226560538928038285290017664215817549596041359799474687905882969666048281008781635603634345355329169414421528852584453545612041484085984038538298523199427853016177517204359592611795484645271115690748310571128445520147835194658911210496090377130550577845895671 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f127 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨109,10,false⟩,⟨131,2,false⟩],137), certifyBlock [] 378 561948548421933425028810177511034075132852202843646977502734483516319337738048015351339767388329038909603471810281956909562085866104590283855492023377719003167179506541466241437748529154681972724888926713814803297016322332978441655079565949676530227677194459533053247991750921452693349475735762912449409625789251038785443769161241441310818830429134982966189000625249187059373989490096860557489253123561827942840301793803792230810877730717100226938799367405590268928218414998823238176258042007269016446536370024842249501223577715486621915900544782538355772536386846679444763629041417432864316241316894742894351678634174002586232905960147562967101143855640604127364505312858952870803018442140919123790130707490413668223242307531864433352906314906433719026114475100057181747839772699996621630833405184177176266478707037298511126453625109817852233029712199191481563686691460549290397164525796550965140181284683199449288973308037129122216413749722546183052015851204960 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f128 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨109,10,false⟩],127), certifyBlock [f127,f126] 409 1228559622148438507172600704973575354419108738572534709980455788723506025841160666284537006951812055393248981084336437220321200107248195285159962035199284972552215140411633207373603257636730163621437079902602464837537162871508708855690024426602753717881089243223119455791227610254467367880161823526179885389648060327419264159048626623332573477407486370094792795206456803643036816484760843330428696755320048692874224231009673146815095805377653063166755717537585976416103223592251557364333033676704834221612947532687888617808279463008085545152090206190224549388392231666611201164130447168610623225159404744743566601959304293257009672107210126170121266197725500911581195118509324026838236017074746076566903427842291522178202200521678118125439850016730527808366747440447665333238146050007627173371213900190769329801536134917384323366918129024647957530621118415602404723614421763960494476865929285821811243850138555199848379477661236037491201440420317750560465355267216771150634141606136121926326805760118466788159910360571129753265389296177037630584865850691008767140599616690904758624677056480247 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f129 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨113,4,false⟩],173), certifyBlock [] 498 1913541127415047643697617380331938410692024823587100367729394803103299240822923941513834638861486277965631422686418237300951284504784876581960157127032652428905246617657794355853394143766267707536842833089996578557870118589143721998231173877686420663645194091323684099089792218379090770518429925778142162863588083932715430273053305291802141600837378215850886828510164424480114325192481182837991681631304739464938073086230935147455438469562262866799663369169795200660671668111840053656390544875746779866091241915853720245147811224982387925318835153767322148222617436127407217489772698327955382224474688912405067999637813838039080703571669229205272530711687051268289193503033918984718215241611710900673549149940922817813019046242050814238453104805753728752627533023598523507369443963754402973433099757164334440622866864149011137428466712006171807916522235955188283263614231210147326852209808433542520182662579417892110944 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f130 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨113,4,false⟩],151), certifyBlock [f129] 494 1213258589693011122886929269741350897761877350886796758154918908483609143383067326675767201249732162977543203416049635848965848788519152875723962369782188390611132954601727537527976077890761764288157095533341100896901648029725229764145875652985833263328251605354379297646222795283984710659222949667671199250045269614139403990069367866558899440340365008538532130922911142502608571190794556270832547316205430413143383494931265098290705388017130266888248296918504816445319682188649175376460474174915189931066586393520318296591965078357215438959496185454049396796188371830979424221737414864724658730069287883414697181834867174569108230925400377898305906966075055458311983599522966281347311479575252175472969354672947463469764390193773184596008137516893440740616694468224887357513152230913505607617115574670211382011309906065562023349096706350361982605588142897177430812365454319345699685709645053150960374681134731863550875373804045186749595517194267313032608076933542865275038178590475030943260350747588960726455117554503237341278274192800723557259361099439307017651242516715492843581495827108463121675144343298079986306253303 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f131 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨113,4,false⟩],137), certifyBlock [f130] 449 3481677250535914489814238376971142594311945986268118595858882384045175842196894375960450831703453872862144923379747162774792004192507919486489565634615714099741299966022686171077851389781145765424814788457742360965477302910205380307937311284929868922654038546406907626111249242924707944378241299322184850888668971290096558027099510735966906781244278040029131439660280929310280374884343738912550691346615377487686675761228877979959376648460013726098000698549229248798163455567954063378094395451210543003031634857384071007438040285270310084079074118856984396454982587432448290416835110718161375274476962929486570772582472021927355633106178915094135049622979287760585712526760515494044421214654395470802327892898811758023757274481567280702993039432430856482148400882570899656905536716859843005829588465197853460708090507169679054067278475444948453832343830380183584285224104169725859200026672296649843336766826977570133466358287559014319597869333315114542449113682295449436162351453766408397396403268434255809649700220326685694761951560796238957565699560225636855 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f132 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨113,4,false⟩],131), certifyBlock [f131] 374 1975440998986689235250945035710503121362521052738213615083379973446404783104913302538274120010802851344840401319423179993656878567457811255463136513089542951567768471024918559764673696537429599794819955910766194316494985543539066877211829735473494695545085250583258596737552613041160585987303449194275137243477001738803167944985566204791778561755439821147606724919677845953004427227561750603753848719827095529248771903852375477527018861860420014547313289464200248795226642364613285004240975139043931642440283889957683517163134287392499589834474430216263970299663203767684494717952995511252074589247383753571953506889450208687778292120625873590232406387446210147118608606690998821590086819007974397756122717282136391634347031512669663088647988997051376835346352482746591210488867048018123593099896036088210615743203967363845871652913821038256846424023747899491732393241352691980022037846216329939251948322664684754756698615 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f133 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨127,10,false⟩],163), certifyBlock [] 528 1150939872623174629541102530750643418565121973671579697045818990401892873459118518291468497186198803235973599187716662019558365252651812311772958028609304060893387137983017724165944468917470377390613114389916210030676224380326983169536754834298290279515567557713103057542644259460045057893231379032122247482499264999903300157593457734439417963706669453176435697257035345584929649789112416502066376552216109149412699166847374773069338572455129965707854079208930179790050707227163641298323894553856756509369248605749868923035783608767777182129037634678392158547451859973701270123318112828107029736590742319854155514351553336532954058012193298665255412075132646739302945398403942567405422039827876429816157208918621575187288342580069192790273149214574953903737901137992404169060862752981332375442129598724834350333676933572671311807646235612346882594238946700680854848167665350677032430321450038701559402572559964025288034031519975381815450552536431653758748670344383100040929705917320072003458229632 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f134 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨127,10,false⟩],137), certifyBlock [f133] 510 4089643019737656368932474073601085035261009676016213247741766282184776102728816884316670427514668437128457445067214122322417316951543841744268647594988310779072396767042937141548479341745902935277397420479197733301791199402595400569341737613873609005424459233290221956350669725284488083997220762418423519808661146821848656205447570445153427956222187730357044988740287092044197780235298109985098115494037588508220230032790182883507889386054554418086187454400417506158672857098781918197753723978225700228976307034618160800358777101596715126924448875310522071684925613803389606968665703988629053225688206903263700161431184822306796513543653628606605267308968335444625476121702632826450085482841714855698942242370657842466603677226473163568494161464769713338632705947457294706705189938634862030965003049671665665037008142155503322320335097448299826922497874889088128820691156376805113146334290891906541215200919367313348273319194356620737637694696527181455963812823188479876939322516574522123637844951148924192601571530618234635777339198440211514467056675637588669810385049058137318019689047203171531511067714702765421397075400346956573852005102404778514849044793637339639 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f135 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨131,2,true⟩],163), certifyBlock [] 475 3826553666955429883795882188681373480570243892378074399899077144332566736694233801274070899637671367399010990326769643532374632752705420230519750711746264219744405766784605142468746918906580675536995458696676570284216739575155625249411364809914078057171252809398324163585773552452132630277595593535561431029256132522086497023954774430748436660642034737268040854159608241656301558232051966638288544788525570753550562022253051389827314736513749000197636489908561203433002583061426495170422261598971286799649881921466204673379607292790860297912416354190158219745292727865042524677964584709871825530306118534838660240012586068108094958427619954280988803915026686441587612272812076485109819235799768701075765083329577935669966780451330908240236751095756021585716402775866471441110626805220228063363213100139918664620512242391901439003877685881757434665559801965343506949756542072577788937152 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f136 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨131,4,false⟩],163), certifyBlock [] 481 1051835062781596623393561237750745629658296892704484685761367170271324536437707349007993449390662193444758578316675070227016125753144335066369223064897467383934539535826795658443308078003489797159486894924975657808650004572866710051625833926995598196834671941613691118067676895913193616159790878447932502993255341336947424153669573424839779344677439325968607113485103556954331347186291721846712627978046672187202217669718272172121162706756776635470760107972518785451970095523149861678190937900434850032021926663865077863757646525997146894573948894202550175579866110732840629721916582530420819475473823843143034808849766384530987565308523885997596295832941418258862828948721673510335202475433802159896623456430122249475751439222078575046665034484614268645241359022730971791191854023229865285877080787160602904943225659519890583361015338120232247138302961973796450589394923581028459142245912129504704 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f137 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨131,2,true⟩],137), certifyBlock [f135] 495 341380675386253310340080613420532914308482386082755533693528933142646701872544040812294318023876276177349215041369125222224383193349737291727421378509365039032751351302366871085577221169897576499741863542027575703986902150458026877044142529386695857698875399705050667860545104914630381421356203434247611323662911326134356928011680125419011603924870072873854644926182483833930021165637420609707169848979578146029264359493711375003048199015067153578811934143566830967835156465053784226469518178248873505254492477139790214816374298787348032489101095646265501801231985197837010233162429124916096140066449440325560253019499164801440787989253868579370665800675338737958072076060108861499856613407286072531100957486668838001905050865645871511497737448412699467231547818818238571234888191527680466202243706887299476967096586974138639318546316612974812998630856975244983011320800899054369825287023005573039108613778476754601839573777165690587533579467125093719693033393657438660111987462500528950188268186586854928448466798014912257620516663994495567914367991943683826898732321293845904662281745970136898209703043415193420279 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f138 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨137,10,false⟩],157), certifyBlock [] 472 23711260882965473189616345644846698877794569692180825404881206378833489855356451896262311824457717877776625526365446480421540525341876706149682429667966667674557620290790662717938947790621203677070571292129662938909864742081279953549541558370855096119276699462472793517323729020321999279819065583602252914098522563541626950529006212246697815333332335441005684829503227220919936801538334476626081495865540436390628521507659094361757560677927085606092006193658659271348147558852584562391194323535709844834218803714288594056732151077974282110587064057725926542505040894262259143233693250569373323953847596884371298947744348716285540795858621238498151207263072722456454721513419205401512703289071165836799748995004967417301169345635606187611425294542644822385882761243402686568000021652492374242783359605127553001171008919297395364492900760682571490350089645251139100351916287795659893096672 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f139 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨139,10,false⟩],157), certifyBlock [] 458 71347284702114308590442962798823298404411844857020416078055874283423243859450028583618471558127653382409621200863038984639038811384320404120682798500737326367662280407370205309179427600547141160980460742368055477559858372570204911731861691371866185967770896342518524005370471342874142214058444240272616034240507780887740586163204273798850666586621794235749413697214863093376969233541796694860244440105623454327487021827308710260206242615393308014863656985529446193633306416544533908601499527300786061765642782413575713159390492160610737536161578791108484831764036893623547673332713366731050885324031578639388265748045278933036753290121886220230386548714774443690808525604970949976944943595414404215786669506312518566248955649233720062843498250701342018993254484260276090048891183862053609112357116307352656922756327782622672624193129880157486416005056 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f140 : Evidence :=
  ⟨([⟨79,10,false⟩],167), certifyBlock [] 365 3739638760994886158247652030941267185601354662528490368287023648965161752266435705633752383049364636202679111777515649870485216340425741824586381815095611323621103951546204356726407421476991735995278710068881764732605206672627358565413407008716018962871634808325747045347817046410341310305581586576331807083282409767538176917932991377839718297126107230507549598771662427479842489144489604630045229956677267413055292094066590822471002261025455428253772778954588944062749197905882917067806555817947522830476481418734992876930725023345977449008087517573359893228686208 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f141 : Evidence :=
  ⟨([⟨79,10,false⟩],157), certifyBlock [f140] 463 616304598181411624365830568401224917666099186839022879569237832914066907404511867924477533844632769250452419120213856592983420030492873141243905292753942625726133836180732333513114542100586519708272746180146561775061070507799333525006681743183975959308639718121988259623487586761644209481782575247650840563033537067918186691331850526993913704599024819941653329064325665005564145591053997071988755185056155136918295464556507957324543622058211335067792887566967081309539919677705272113626279824379503584148826531018382873441697050813536526394776542487365418280585095088500630161465040456513785011254494803166215104285052730713694096248906925636370953114141782042725696131634547082433181067789060898852052808534905153711741202247865043590302821679719160777797482821641500099063 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f142 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨149,10,false⟩],151), certifyBlock [] 447 14837276497310692940491718974844762756448887173775685521600519673411007762859431477442281294311382889363429071670214912529236349514649760065480408318144596936435202021451735974959892430991504877840376387143560302970419549474756635023060322336499793139419646596059563834303822512742115355943151503382454500994265111290047588187713153917594213922990957456847681118026909481453090426210537448503045159629097723100174053793090727868737766849138162295270067117897540100409462918061465313560471337728385988339738072384228960766173792679107588176121411096664590817633440178898378558163422470243031205067040070023439320332507868810153539671020072933024294496107552519560179091700888798969298804039342756365023274955490085745729686851690080761407688713554484790644265433805285590643964194861410357879867001005388079075875418913039041248 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f143 : Evidence :=
  ⟨([⟨79,10,false⟩],149), certifyBlock [f142,f141] 364 127138400614146948609283586243040497695581641163941390441059031354839068995686561707532693730477337866609144035470657065156217561492388092160763958732073393504861398763718417166752488731916081570196213002284603401738537145387279639946623366161911410176426241015146498068413825192752934992140235041793319870924304885473025642871453306019879765295278197222689070806460692289087676686814000011798915668621839391726000296686428169061081644223601328198131383021904782933011064174942965105092306514995742683349524012127427255830381236971846696456856413747015151042760589124371443167922897778198984634449267408177354719713486850380035212870408436234302784503 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f144 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨131,2,false⟩],137), certifyBlock [f137,f136] 494 8384859297734470641493619150359920596061162101862546536173765075065846973612109803386159506687526941880701248390556658421315979093095886808643957370743242018266109483621867133841848095736096455540032661332546434083227081911526149097785178788122826861067327862174685615856162572869790186439876343134151146885393651700492963910389189868454365437435898517444379373593298031716938294192882941584131790640511626181730211565507863555057453596498569111291833086219366948625192555974278971852444443635516660993750023981838988454351481935969839097774790407075688137991042981226876875104246456511039857106830940445213707077157179314312158151800444997171419998362750323977244333715742189100329711966576422846795545023643005454771277497546932965841520315391218762297764973636936735156814535354099213471511317226963147228378812119123141201056293098400819306801068782976594418277087428935220408446225061132904434073526139407824729205627613860887546749343732175235143007717336688524168750078346275958207601582233353471106108851049400162966840789904810313717406078819510048126786576611775608023323934716740653853933689271191421584375 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f145 : Evidence :=
  ⟨([⟨79,10,false⟩],131), certifyBlock [f144,f138,f139,f143] 456 547530897140786553544065661462656336160907380999427148750516401806591202250928331628078784541200705224640580368074175931412111638002239402346471369841081413051019562083907762841508326490780527347362133937353747178147314410992915319327736060927182153907745583948649962275571469476530925708403013682936381886563978806916613834332032468401636217230335654828749304120325472318571074677080322812612040257954132260012692555151746286431602175591478931626908610553104209459356697854903084134341172356688030272391527519584243157429522778473887848294735184045591187932637770278515164830907214277683060395755995180415343495036724947793758333185484017537176947164016795177560644175716480346159037958616031807544957721829802569531743660207294434742884830944564052929425674779443954124074948105693276124679707644477524532598833831001340279372941511199885956445564081957359604631817384831783618584984618413612572999250509855246629190441475293196308109875899594585322117059974823389650443314471082849187668715597743966282541621881306277879 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f146 : Evidence :=
  ⟨([⟨79,10,false⟩],113), certifyBlock [f132,f134,f145] 512 17526519319108009017652696339310555080456289467090511678718254349315597421535142023878920666838958970777241044505688616872161559236180762986371616651037602771157743980960640242288214396709422224572433098658307395119119051541427031376224898141577699332366525935427870455685061729629073368449144899523639372893982797776509939215141230754434447442785827367553217866528181730218755600782309533325550510176721802595621030370648333066478367160367281535611022520877238954240634356641259228473242450643703213479517118085939463708085705551316696320259549184902477626011811538493006622929027848692858264254238999237832939501653149916538642288057526188608465658002384313305212405801924831689931097952560445361880473992289424654689971209755192160999320190968896169398822418286716314176929488728700359891681527199259125004788939515260441895363889976710281310334061611668608509388553538534576566730754792847483222615754015264444115761186970206931409609191217924372802005709659777213816731715750298877916116776198533707145876349835935848558118891572036846776022566692513158885662841343578336034023719512461880963921855647363245575633279531573081682670807634976646901377599429719560688214045014152389078892228812562783895304525888377865244729248717476678630467594884643754534391 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f147 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨107,10,false⟩],109), certifyBlock [f123,f122] 382 65285442442439421909163666295302426874732787250165121172377817031833075218295818870914157274924882497794758872645860085578381126615641256744692335276059909853835355224088825429172408508466777378724988581437779044149639345999263853092172470708748227403120330727432861812803011963264756366555891547502438839446789485133245649295473133556423661413141053250444763315269899903701938457891814130487557350425612857400182059061385841099755310493655012707181507276826011133342489405017868656827680296931823994368887497774758553184194541672665181673846606474420211760285520156295160100729648276802584532261512850342508258840358770187523203007503611240078668640500935762539342754891148781776932828566162004818274040656951731162295722002291949021523722814669394465222707270434265253576077385494021405084414314280248359145156799204295953325490746261381690999358333254445638261542582214802967551388401733958480551809670022451065056720910162169917565679468471716191410377091253431787683483082613293295307394972912564609284586291935533148587465156992774858566328007681376099020536049042423 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f148 : Evidence :=
  ⟨([⟨79,10,false⟩],107), certifyBlock [f147,f128,f146] 369 157743064219457678396960197422614342341204037352806518084015903184457940729065829013261158399804722044632218607987021283879155396078471977844640679149562911143108388359980564103290563932676654756259901598197699779962046987438397668172039356167401522745246307129512304719301967874283178802072944764664045106171892400995169786928175599425666058032866405928720387636252393814700697929710417887365783036145560540262994184131651289123951761043430904755735222209720391495622162636560527326173856354180436240798981444942316799439389045813550473172737389729241530602346294094798048954380658815403899206070091997757917969421891877643391842214946012971924801244073581939620553152061398045641285202218841208688479369500012138281965232558641907156199900587927067744842150310159112403165860555168910376443852739140025674320883599863837483153028250747736663846330032698121083084020680521526063590466139080272099943075538390457121761228236961991123599094455133975482253757872930725628571423575993342910388769590421603937377576751737852338824695 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f149 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨101,10,false⟩],103), certifyBlock [f105,f104,f103,f96,f102] 452 737463210568354765178448529268771813136847597380692530419968454270294463919610282213238940156755376871929978563741412702183337014129629595752330908312056607371678404590777420325820211325449290701872002138256643136370835702372736022968425916661058843930097071753497780126582007686621841703748847583756433960250455533503417512170082636781857252895332887393924919746819199125707747722021756134331310449033475060666848086513982863723084205531125102807782102986772498339100109868129803614092793483421859796225901838324907204858615363062713406041067268685460850592426817317058112730274991786200140357501341018501036921952523072332699524836637530894250603828573175249660115595749333155050695337391422146753010591620891294345537602285092596400181349079613624656546424034645066130595320911482925071315465473367401308438572325148078061087473740907207490331072311083088114614227566118378148656908265214287602377877146534966262440771536422279293112256409285147498850985007106811364006472021042124752071660572393826096248959983841649306585884515677513045388770112780385633221118174688981471872430580344714477114273410810737992940164733796880387082988898830595240574751344307455269348220191984408005477200781501985502757888450644049333869032243560662362732215710540093623920899150321789397485423685671979511 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f150 : Evidence :=
  ⟨([⟨79,10,false⟩,⟨97,10,false⟩],101), certifyBlock [f90,f89,f88,f87,f86,f85,f79,f84] 276 1252373771541388502783199310084997177966932550111689175574661528671274729313202246429068453493932562053658125466373129551282307817219206885300991546662957971406738985310173402635359100779499585581734792912619849226171212850867547213144816314019490198778363911230929497294447772956898885616725624168351490496426137686607365134309505104773281950918192438366265773134839421233822224568181196472055446322977013326137418428624855654074307104849464314551953249485513654456081555815431694563680108458190874287466381442926572046388983545891126317786960318480851176982933987092627684102447037784435373508386879506145695078921798259808016290342233263213471695715226408549508798427820603574563767660262898740070786117064862079693192611790237779932088583244723057317426984054775 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def f151 : Evidence :=
  ⟨([⟨79,10,false⟩],97), certifyBlock [f150,f149,f115,f114,f113,f107,f112,f148] 244 46734671272185887796476943954737222528090153987784837428611597809578715065491176139838301004676583055455248204315100433668315408069373620309759260514375585854549231384272895902721292990575660236529298257100832015100769157274167891771127751564315562749209285188450517708467935494969552130594464877140194548661758880712640793777886420224800547035052474934431992345427611027731019066138063352430612818929475300530327857074029815415036711307883605837466536614983592933511289744543384706848788693726754870235102301661830073784402753570222513631170346162073054719452367586129438349507768178562119443660411345595207439540219678828491342994722685151216768922104775493421858618236246880247 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked79 : Closed 5 [⟨79,10,false⟩] 83 :=
  certifyBlock [f56,f13,f17,f55,f57,f78,f151] 156 10077407637534248143905498944115598728628081063854094896459060293784140289106146029397333286555049209789340678390398244557842583265039730465855248213641521320253114499548109175928226754087959761813376517846162826826216646652882072221078379061431044080628802058754420468723238936568213567290295024465029087763667037784091069926052589064015315041734703137128524047117532916766227415111865523477975092302532847337442535599882232382338101092054161925841860395774365602548041034677583771653389489052151305866290458004664671763904553147829685903625682670871967825850246676593211120972963908775832261884833271 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c0 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨97,10,false⟩],307), certifyBlock [] 529 296426286117085850786957521893493343036972588679301106345508840207411512486236106699388176454847170727632320595980260794302459796757872534550235510314917037790288703806665398457394691799830797808308975299278370351016586029760314810152396142113225485301698605509991883094316129352221648989768557791994127358791045445075743351616246015161364368386341067313365454348291939177591362798494884629734663806275509940327646019979581458739010155114766105160923768807985027463496757872337752294159925387287874774010885841798293833144686818722036997603243188150690957604480372455692990323990247299302728992309324830439863692625745007875520610037164811741907026559177992150954037756150017259327119557188320877004962570863230571024985622256501546948425136450706553494028740341235086601784848609922765353401246570416857686176658605381658806148483031270906396604548006255092860230689060930350644676631928044775712681884659609894863668113937308617490015133374257969248584378456982110267096559125383630852802639362040397758326859639619935180466106697569658153974046057771080847501830871960152426748586658171965304370424876308146915414964891750700791323663137461392379753144044163405622973075163687704089852756039787246969376597053399130590344118272254628048453731052562804251265516062875135985781140906065098248088667740049266994101496873443397602473918401879973479024 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c1 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨97,10,false⟩,⟨257,4,false⟩],263), certifyBlock [] 114 51885927276622338897435326298863981022224954716183119304748612431731314732278105649925219469434289629426645775060571306204214717425126585202268220197134948128942049958429730934495825805710516178214001684528906177845271197439454878970168263087269392055248665374393153051385313535839070964289881951342268796033128110093735279964970354199354367684630905269122961109044704929321154683150961285414817340679368781210310267709347222690703681331036510111528782774390007324668 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c2 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨101,10,false⟩],269), certifyBlock [] 527 2708720435547951229938575474849084483925787412419787071258431641134232555681130672782596020014580428428872064483101425576920366545024557306823199158295672913974263338742574638666956944483749406618137134246425125397229145061857104313017321838770844550899377531104502487084099100217836314215535366523383003520362439203062302702442994564261693022294976766571319207070054722106482049066748795628103513975174905678476039311104956079946987658247520499040905047615068358525395622226833520861958506446132973549110380772526378793392290867412234999332238089656163273995081286075392547346066573887535418951620825763331223619950914330584468613312594786747456906427732394500303319632911107088445496912212522640194779527896770938596734116967731686171014677866041165834647489364931688957542057592754179438836630933911822782192267955215798295218793964520335113812719739166269237864859780187579087463903521818724861985098800240615285275605308662401258597695327046418994795541119758474842771488593792270169623051047044997488620194960755560799735213142170600206085756254265270307088266403170295046340175013781410428130137660411870570614052628104467694156954093155683712389495329279954150471593664024993535037424085107667841906428273521914842557304065767784133299675282382225231623743081887377095479952760442693104103904 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c3 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨103,10,false⟩],239), certifyBlock [] 508 539951522412312967752575095421051889689140238109668935721347060694009758940735572188022024359233368892043384128947621162892113311118133528804721960659643014640460042684099547590276632338549565506880680553092738898466100136531658198278106623972798314253612057094718921290893519634945414967924545691745795822324149841362360322490619990607074629478350987803766627601744839416725835277454920163604097728937394864278111837145138503533277349800302756660473016531914810871441600304714214128449441168057746383676043943157927535226062841765892399416219255374966480560688717586305967087578578941719824155633939116948798024377671593009852850733008622706132548561286799695076144537702925895585830815961120102756535448552494054023025328306902325776550421166742585602260624169006916332762054082917099989484684999356229735489344364830933211264113625651629653534512060102565752861426110938115045400399298795165647235332113106114553501617839064819935071982689973245300802430355005214411813135199670956989966784893611452501664738204956952678558158306385376217710999687424461883063298616501299818104454876319905332469311154866384498541509995565601521838029226968793354162221869166813816532902751067607042698345024950433643141666829513654995077569236489389040286808829987479206660977003139708193852458468106947185775700630231951662809373255528825729899493638020270496334064 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c4 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨107,10,false⟩],229), certifyBlock [] 485 25875233398259854557107987583094189412587096161507860201551180156384764998045641204482920593717015858175817714483667729811676223649843085549939180784079704300221521623939546643746004537645129748348096739611532030660519154382091808115506474948407296935135708905925135565071889204922673852095511886151069015338929222792724858265043706223788016579648501878630620214776725533414783066433289130919627254228343929481758098287670468407294863615011586811292170579617207057155546367063935793764236110538862845887861954457321144862934452194812111990111666513491488588096917500745104662612452736524524901227455613512399994802965449449901874185850283912777655402494973900705881112392046366810971719633657592321474862556145015949246041197615026611217108301959471959330871194925842344932057287841504597944725062650133774985716690556951736474335666164898351290459097157330463337640935268008964335005400486614704649774971587040286191893094719771640241837126181036909122774185598495890773091706126071140601455780007995071212060151726531603550574356260485473535167078974076580641162561131324312734988104749742308938607436966134330007110962416675127357384365321607222038360035437355039218636197465683663329781592473117319496491258245472 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c5 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨89,10,false⟩,⟨109,10,false⟩,⟨197,10,false⟩],73061), certifyBlock [] 48 5683045168265164624232873795153479147959690706478841461782776089582890250614520340783807192505041764151139458692637359278892856982176330946180046526158944818446639646117214627528871308233752572 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c6 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨109,10,false⟩,⟨197,10,false⟩],199), certifyBlock [c5] 58 3626727560442657228581883612944759426953496649593153199741358109874745742993808032242181236012452873278660906299864821040014840310103802933764128379782393960026926049632482365489524055585163788720148569041320617340454879228 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c7 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨113,4,false⟩],199), certifyBlock [] 516 154927240447845895191839988177356617595969337529002316398351639749914793026876166153660950728827653650709655405914504937368958224676606477198808906402254724750517676477057253095459716205567780907606013106840963965414163592784988506014664793719716906737683637663696660576205324487106020484311848415115906592501038302778035081813139178675676418136848807126381111913763365051081329643576874059148902452101177535824582623457280993869426428736025730702398861444402406574174537966829749376609319548112356445587276516352478948510861028533488900384760547110823623177100087729523847169310858817380508554012413848544266156626288937106559505712188411166496267272953394922314741917123300466478442697658213911518700797148405741017720426116253658162272211756302130036372373270568112626042613752924415766618755087878917791789837063457893055750042177445064044506621724259481439450133443353789342185494213831010934992337715991811496004741306671450602440925312512656499653718486824826167251632745990931432748265575563738338145573700024333582386070384645140626433897207320277993727066189332229526238508289346846403105239835524752140952724787850504450188968517425049435213495835253193116627632120393225920298349970167712808957058652939537799715441111505630123893434133504252456363826792454341843566313603336992191072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c8 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨127,10,false⟩,⟨157,10,false⟩],163), certifyBlock [] 63 2846780023034331880362036120181369168665795804311089947098129435418812477338308073661712246646934215221702558001717708840257065017248777259195350860202467148060628227672395754422835319402463422379086681768971013562801135604772688558973506398818361723451304349698560836556385642492 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c9 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨89,10,false⟩,⟨131,2,true⟩,⟨151,6,false⟩],80387), certifyBlock [] 62 922819022413456403926804602449716935225688405722180560425343690322146804667131035945689189875907844021757257236551591233306652803019172566604878329359357979488596035230207987170921530160367771869202846954435759945502661885948 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c10 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨131,2,true⟩,⟨151,6,false⟩],157), certifyBlock [c9] 80 3077118833685132922604903112219990028185808611626425990922696217263278443645062485359864915565691223292783453592758361200695088565605707156405961153067775643113639051441389678654546780103943423889379117819645669385158459322680300343382680246977806071562095290364 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c11 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨89,10,false⟩,⟨131,4,false⟩,⟨151,6,false⟩],83357), certifyBlock [] 89 4996758152347959354105007157631833137130740407316227974024724518194025133461316515893929643611648001593384587939871870924728488236800070692976217480903997576443622664562877901594952308559172250854287117541758235845039385301051255222197389812220343384759260199572907726349887484 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c12 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨131,4,false⟩,⟨151,6,false⟩],157), certifyBlock [c11] 123 362295442548322647940805172776128351547348100568304861529275711841051147663227938819806290872458719375737443306588810772312869011010753065049191148142686103871054977872027890675985499082584764778370366240100341836191307514437652995274659081102777223173712070972627960467107538283761401167344730326561221650595502695111957958135787000193274312951518212011070684345690108 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c13 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨131,4,false⟩],151), certifyBlock [c12] 377 59363501893747509215645943325483474191859227460692759318075636068921950646913491827603640063921490011742822162958056384179202866552051255954017383108961840524344203747836448638974347272525078010434737470728256521513269104625370954669861941430432377301060458197110128123598274033727621471787238735565040144708801874392389739069014887872180514594392157178425487373165046525139545082713616782067030260567572513840482989058189040934686250286374063443905762216864441149083804432976501689829359798136008865252800762924088624179596846300164990349731300862579534222926015638831483635336987159612732056401971065228913835741273359616938634863635023718592274465228820271150550166130065136528326139740756450844497108279218241973816182752529422238983345888726402055343323202236764272790483388172836555972097319118503641351050867389042674911774353730002748298108400385848494906037916711264403186401886153038500489030639778273973980507314330955207605069308857674564300203849163317901300488907771339349291355257027326432 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c14 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],199), certifyBlock [] 465 5278259445860523216040189418432512742446345103951110446129800048775179739214126320192596340302611585432349621636106317262651564618302488176923158412400548249049741938012613151555948828028690668189074352527419929692087406744920119514859935952777635152162511320549705824245389228065445445166407646673087701285145734884614506974356859545829316318097329963106807075322579194091335549849778687784783698957314276928781790511342849710179847796419040149860060381699503955939112639899042296226108951394403461547886923661970907270965972524732688906148779007639264562088545491916165112507339179536955048751368222119484763977276099804435745902263123789458819057137354195790942117677990369204080076748467645337313512540636994961072456728684397816744838162225131728604645882023342590106343711762733326562146050068344197866288799976889074788061644730034150140616025647506002479040 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c15 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],179), certifyBlock [c14] 455 54401181722776951763651151999259265186991607845254124830650958308265397656164828541072641023257118449158905124962932156886068723248766287216046282587931903100628707571822854022854056568348626202130406082160911876574614838278283190446537157067726289900767221983777530975252112035882860458229447093854226788982098428570560207182186263778180235837824669620615637623714455948139530051089588598002038099771772569082496523299762628205866216222172740983688622123774197198202495998512757418913811682759619668479429447622613454213064063925427084889417619250454509223953832458849870673613600510291079911585545616712883000076563381885044048024479211780049852438125695811350830009997528112669080183052026616087262581877936013824292281441963641907199291234765366027637098243819219076305010089735843852824457785753552527406170038370936515015009115236263091900471438619920600363940004345239168576188842568909400883068831476923168554860050528647144784678037563028259643537965374442154830699507310562670637692654854705992857086746266160992603686527013855920028306944870318583 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c16 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],167), certifyBlock [c15] 404 22034608738633476235751815329002166900809226082591984840345226722870691869689745009322433259174027139364580238309213884600693709650896650426818631103373069343780701118188743428831558835070538350962547082680957388414350494885830032867492961412726938425461363516010302009960276870757663586506247229506731702540589364496218534614880954661356148558003455764600481160457258555422582987133589564998207882166755479596005432958532783835986377932786789450766759917988441583291169331925894018090711281996775530836646258144659626201213887659108877628661759686790752990781380027537658887218037068508139832297856430643388527762248016079186695471471521294413667857386431058428047228462619222735580020820707723759447137772011397310623416191566990800113939607652707768738400588508560707147475087583930630146808165573193712045988241406996624710349203602875993167597372938498571954619676643312802889916237800571683435636440101722491121529492157786990665908203956827959654922583933431 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c17 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],157), certifyBlock [c16] 323 1232337738437025118133317214072474166361091863743574353502309874310664058705598165866633897243321106230374468698486639143014791144155139058653814224554169287188985321731826264338474452223782204944630859156415588259636485811605176830864265935967748898219745084335144520334634086032562554953573909703093203488584211213904059186346627138617806395480911511913560238948578872924136928581066472241749434741376998094285191129252205302628719979528529176951638642342862660739877671134730421590586481830995360291542699967744859747663408295038762269101578709436610701117356670634729341174189238929842601372897802435254712807953221997286175937193697354561736430722759026554779116999268792306632738785504499226525396432049816606586188255458401614651030768276156342360946377337664850231799 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c18 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],149), certifyBlock [c17] 447 1714550158564245309525424805956763088011036242003718861358476684068546561015654408601603058937160757720621251993065124881076459923870807027228638908237653555371286701270252139740285771332287248158436448928960623004476265908541281524368015268371870599013697375719863214913788514180672802006553978290882807374564616179588445104916270526598398356404959942117079253151929196296351761484784325043112080816552658193683647222008610629254078080789785017039673525150501306397764237598220413922338151060429642943985267143321142186139813682460061019692652935509326530210239249868941888829522558549496029344058289568493838607064352011317725520093266219378274365152597850625226284004677925197707769290318062910111302803564387216796953558476848039294748595950473854444157528065604715846159851362576245037226366954560378229339704819803722684530230965796214483931450098184671223994921879419443573767334934289412968562881259092547675528329870847164154334789242723980637839716568692450362145640676243050393637518786378051794434133031594935570315843412899485752372342871093401092599 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c19 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨137,10,false⟩],139), certifyBlock [] 382 19768227041162199891982298217910107546766095662141274418074095879857066980919808946772846159401695806563400491205963680925298747681197433301431268943545701417976036733241990087564992674692949036315234969957810889332525513428520227667289631889607495478384267905864184318469681537639207119496446583368280523900316237229123281945465292848804147414957132236271002113584181715615093498870331378858436493062985621284715753989246645410008044972633703947582314470125966353536505825637252397243283457216735467359719375716356290422218781023126617258485793711808333852827558797815074275406543568383684743944535157482451241394993375582516825948657062479009074600581108252379772764932414489255504480786351420951623448094175403731132210405299194254125338555063614829670160783491924115938530015096752554369859109353605868004886893072760759777895004422605166169310949902596339895181888406669083665957807965351430398052907123141981357245420737946012197730128078744997299865845497767000149589201136856284506677413831758004955494484328816 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c20 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],137), certifyBlock [c19,c18] 361 75623155338091815934320693376121014603746883109899003228502594387539699735583399761401059204300238600897370165416112205344213706654072773400516792815976716690049971275346703892608467047155591380178602388635892162513905254451973696041538913170636637940648491908480523270261397323000499276201136241936359571076471015964706186209019655745882295942067829172905344220462141059056187708436191139685169964842502458458786384808237248401511402743397111755623264705365284473100038990444441929057520669485685815441937372714048932651183190826128287419714216355521464123007015059683350227817020392198584125080023566661198220478799981338530163185334013857406899831497227481511940654807343436115714582483246723244865973298973608400430008586058128086205529598912044422775979219755072112605639308576608538651498440466265355029161662633230808876431837352685245993415022157800355586610660331004381541972538668168355415046886167491938628333076995568829431 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c21 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨127,10,false⟩],131), certifyBlock [c8] 407 28262019119685683346051016311454703690112176434478615420408372169340339175059557338679267774148253847566893539119607095099644543969970424772883000560496769174610796880747599231267643396619042793413322454630345740088666678342650976903916031298581271853106124455449401225088154562052802882412944277721754561213057751198362379974329127397583278908967921305046628554258461257814381357235062190626905106425317576011250804730601480276517983865555430760774844780458095331987241202486439393346339023912978504344214791809768098020622527657084281717177660287943155635969713661043196561879872287207613460959424604799361825073803923417980340807377841592919160522791031307082201525158927857105585195859371228693680709811137302165154521975161147591351320389435196634083810675147033411902431131201438619809595270524018239121751377183500097888949201876698076480328967554765111247798825048952333348900569394769022199077230978739429609354816844615768306762126415936353967916008110955094811295746207434350610598499282449182325101574305536893501483070779027283614738753655661851404281147754889831220291024747868388537271435760 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c22 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],127), certifyBlock [c21,c10,c13,c20] 364 134423646462926982398874156485904626859378436394094446355410278792913522453783055145058227216437123984965819811344589815780244603765857779682546405828357443685381750255039334206599622876333978168178377475456657502473187086757025982747064856737338257239036339519125814053830353044949470716503766452001838869618703421872130834437285879781622813727813794281675523930189302380568561721708549140853198148858959272721546637165457284607437789849649071999326026538359284786873757689588308758937061103970792001461833686434431320843419755160052980027426088298334407765896722337623374715508949403191811287479902594654866954780655731103445176496343305097021267238791912041653515519733380333342482556882622998196272108650068028487306876146853061696359588600722086158050221944334294434577549917667503594800328949665740922203708437195219009479140832543338430855563978610328162179336111025185700708161339692241318267652773646468348658027868823061007424933151029033612010177865227811898912119156073272633335 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c23 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨109,10,false⟩],113), certifyBlock [c6] 509 395396773484154836026506952576455576320737543443168397415445325004118782506151010031842100446949358296231439807617145657889613503487657189599778148651255804245436650927832484232321791655794659526825666355074493481968295435449228139902062712849313210972656252911299777227053339277290228493090364888203062756519249077397106254365990210873999559706085648577631132276198038606464172840500413485955048314464377628731911965687741257102595398797069259150864850536028467545528346519362235925631876983362236895245670108620909892291000473039614288593753809055297826937945182015832291113001361230593655186279303747754594825017832813283005635440900163039020877122171613772977238222653499333525858726997057103393012193021315848516024305049379619145573826529147837224414198087180774671312256732683660741390822581862301045383792443660484784917668912051615672768470603745013928663732435640804550094985779514332779470613228042053562336062336629583550614454999942823286306782556859782891826284891747411385622673921030104330534362594937994980326963807741275294419667061092778972425140186308507230286535361361736359002900235690186200613309817359520243049999443312066488239936491615767250605677169452825369297347098228579799250665727610423038275673467213824998073526803022555700609924263086104804598882120256835896788551792845805445554245922653892363917724748276161902446052568075513653264985636118012333876917943646422124949600203731294471658524498690298432410905841972331120 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c24 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩,⟨103,10,false⟩],107), certifyBlock [c3] 261 262175967164476197779865714270212399814316586214963103334124123588723331461852513453175338408730527842919939688810561184079244180013283999777319470400393049783226049418926210255502687175328487387356928003848624052787650751693549402636692432793698081670070130147502496784100443020705930198258125624040718009101763465840668916639354880718104449379333568684267786595569584898032918925616187662737386130670704088797914472448636737626454856406915866376577726101084557175117654195028869518244281390068587142188228884016475518423403952897311879763810802010920215421041350834776650822680286870109353416041380009610783034259260876046218169624828887445408815387491176029465153751853806941620090503700433328086266436438861574156912499705053073695172600819173775796615286570410771770536744672553005539651159983444583820165039750246832506824799104133339279369239721372774472451910977202997805381743429634911642650999758964584467701801868405203402456034843226705723895 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c25 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],103), certifyBlock [c24,c4,c23,c7,c22] 345 3482571745704367124027158156944553290239112252692824737282281129431177539621845599113896160632537570710784363136126207037442512139326968363037098790002266611896910191640959177643405201053304369546756217359008006968993948078837759740175869583740746938855382179742657412159664266413492932457823240304606370213660093952588671596565065216936481213946599403192630287606039005286213197913020893605675978712389262590156222907624128941208961921356582345146710726871945263853666075668520205626068258247544635276529611413338109696494539741454484600842902291219434606123993326043506167874217713532479334454632831674663475844713234797225626124558366126676363847591119126704397386226499990426235646718736581842917060397955999644517873821327933066882279351452188446184435979338408699741683409238746511710527274195590482727301367124547048008761619521167650184003201654522837352840953476157668246607129765665293758571697069781715828137856686128509173973798980043801820081530629483395502715610166028264229635706697479898442273559820040109818145039460570820718661774003237200814487466796202404354490405707478620952372819818505619462877241922477666355688430483491817012481837314739578466746101323779109810116357930246169633255983363870772700909298500340993819185114003482303629190170562819010189133283564091585366043159302813752682999 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c26 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨89,10,false⟩],101), certifyBlock [c2,c25] 283 745652572117703923083570803238062932500278121971476781729959530709788082943692021223209498173242855069117892076038290003818658592178131121126859031606539034268448995940153669546657106155813325524985535704743505899459244469795084563124142322290989071745331097926450770433886025124113309847136863810377096459119371395314783338980759218724398191142603828714951705446593290769575748029566657994453514025194776701778718163745029914553517201251927031082027651928893232418228655665881120365376416497454708067879700466408626086751476807257069709579248794699021376074579967621616343421808267315897618820625249150878103520615857276313546454928499838933016190724596444027393079896877855566779299707690703277454730361600093811226904630107871341998421766926385963568452740234940140742529963852438499782362506165170546224578196394136430543784433151027680381028858031482904931609912729743201735233220115541864827029696061789580808145398693281870695774127632307457526480899073015 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c27 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨101,10,false⟩],193), certifyBlock [] 522 177747393526669573749353753498801509736101727940123290596024289502143382421404145805879137484146555992167670803736061740008685371012297246238487623621349177686830334104479235220300338931300605061050639445160420086237508965752231650750081515520541592362155191712843167344831417513124126637608877453891310737053027976793404937659301516520338079826348106964454564126636830012084596381905225006366283608580801820048157085823968225137860668482161100302653124382367832611261091429708925893335576340639795063861230049608849994099933687478257391967308966111669604139195461195334298033169451833227292908388314055516709960352266024476969988378509109531033172714963940112369265909162717301616788139251583377334831645641723328597641654402491064469009447084749324231053007465813488699315440276439631512415397337488480380277935980620175073892575087328101941024130450986203353945143623773985028843696949788978688498606351805240953078942550792097609961617141231177709771076453616964471984012678194992908417993651958138081796035283873212835023966469644299767139187705214164702685733411778108605011319463972309022262331866122061215508705979878106261870688404058989446631387194884588382658938427218654003037675706017434195644761181735192674108390287243039385627219519577866326278386034412833675728729419238842692364679238746289611796674275100009633488262947155468105704261084627150211913623202902158221662651674015151446817432060941464786035221480070375230938215750089723724007895392 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c28 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨107,10,false⟩,⟨173,4,false⟩],179), certifyBlock [] 119 7662887192146727639659258641212265359569435309537889221481736427888160240455773342405583057124865660191942597922741351659190600125006524932085807193599531374088880134132481079547527252922396138885377603639887391208336162806855324693575852477009614852717349251332715876839420915017080643832696679464048510825105598929685164372929286169874611767738436420609257374350262064578734567724551734847128985518921668236922828609949487764158368845926595910965386081517564 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c29 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨109,10,false⟩,⟨167,4,false⟩],29663), certifyBlock [] 82 56425380018364630977436364024098683037735771332465334796855443911229307984914184724631694651139539905571930662710183601973579783001314593218536996555371009966531195892938378807156826860838945726071737398101855703503115341997489996873857893433242833864488369685978441023679443306889235821746311689162152755196 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c30 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨109,10,false⟩,⟨167,2,false⟩],173), certifyBlock [c29] 54 7491458007957295626870955554164021820392065781257424652981499202536229460821128507626770124157806062605889177011196337775854528724066468832583136067216518106847482692492389162082779497925745934075741592236998919896665054108725997222199799 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c31 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨113,4,false⟩],173), certifyBlock [] 405 1138639457363263386021910401343632600953954131544643413075131919646593745159280133965602017259734508407249539818648355982989911080789326766605296012502444703377074287092830963325994727727041459318025272213052735466971215370877046006634653003604389751942482754575229494573508071708892028999998990102066314008676935532320938191877244692942530186130803852786079737690683985953448810546284635846834478009643902743315436786122432770542789217135500740091276317937531122508404144698509677315451121659452820303527931713655373646235165409365584765761091851735827323981175745577946647319432456352024809186541366096001295118776653593188664508059959198163263451062583626751979737083280244787479038620877162388782673156592487629036426794065881914894094193562139551923764405718856720293572175338877078547854774647741558980419074473353186189570469201753951518074111744478881108228343908561074187936482127992502664218394915059695244165180698622527073874656 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c32 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨127,10,false⟩,⟨137,10,false⟩],139), certifyBlock [] 54 515738337555549093586667068761959764775963614828884819298741557364450438482210472432261784016927522235279486740135798070438205318599721544899720042163342080170938278848927559578915220549714269014767109309525007633851760486734371581499703605409905874166930981511164 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c33 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨131,4,false⟩],137), certifyBlock [] 375 375451450938940002702043280933577418222071605838720099580191679086563085418500330826375222063520020913236056187231623572943462929383211542622358035216040884743112045213302337102573410718809472350459282070330978999930260501155322427948024414317205153423662069116421465205825820555267793458588260478822224920570452440552185685371708271471659221818917333072880837322432308559021964299032128405685570809354169430855514410591243568047309575254753738776755910948872625440016188204724214470681105783251648141665406317407289155633411454455246328607155690276657299190950510983105339228963109918298774892743622413235561008197799798741729023942863276541298580290052021811006361509935944008773281941266126344930162856571854123832362204931934145582743548987076830925743423190094598900463428340921967994988696167151281849751844989943263399184537014668504305901098864229634972942756586983621034628936685741519849486020744225969197086447513598883091770981761638569243431512818032 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c34 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩],191), certifyBlock [] 460 9754198496504592460833993507719757063957424316125714635823534614294556271901870351989077334621366977132385785180483773052191385949172993431103537029502417963591355550429619849878070339543771237296487659970273364657587042782608909287548348874175753026934012490844162263380506851609296664764472259121938373243323364453257670085897890012357107050695974923070794012999656915582938379347468628227476638707150887343734672708447767461292487746079199391667561769673781937053913908810871487110596852376434531820977194727124157315490586647186596729602296053849468325533353363077868224635430307007503689352620039305754423489713349234463618634832881084689605501640065440480659413282362285137475959690142340263719983677263637133810964473458870070152229308210567335273510921344999199431781389253424560077566691809772465290798626359769203437673656720168961016160 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c35 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩],167), certifyBlock [c34] 495 147718294404570674712300293791205206742956986619483201588694556487027451700077610657473038112453664345002466992810991855793120823490288739968052283799494245742378122261166214686491227149358314144317064106278106201443394694114965544373978312351579478329543423947759069608164737642675986644219356643281927946017060886869078813001144368912347119449636536248259016355935729901044905107647590877821386703801609570625243810704465283862425583873484980869766412371974481004259471752283986007680531905603851045692938078790435201149108904242846972803282449993515619661268895480694908225558089722986041530597263909712540153745284180179910590280488271235447252013110140478988907408422111051945565738111979845173322073566894397211974273800976917553874113548189386808264211377262928409828170619564284359308527689341281853259575879732995185874279635615302354382259214465550752276906892092730668103626420616791298632097358403977866395110725293417464059722306310735457726659317489838394318184552953683197326861680313868637832211346889012924307398836784274989227184717405990935317126861763246422698254275777530759896618659387432167539191 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c36 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩],149), certifyBlock [c35] 519 16425036233384654508910663225018170064414739023899197355082766946744741281903942943087159973289817220160679750209769297826073098432628362240791999098765271912538609923582702507650801633637719328185204161843229556650871207573186904839105222892398947061172693127191238099104228784685011976940893772236151144681576754819399159140523277040379999357716547544177686956002678919935826397159347529024292645696767178871242407415857655132230889807719514721612773580743219613260245997714509646155475383160957773858911068672593634517591382159103321207079740707068513257219664208897991004495256224820132707092553397513089804097163595243681655929007756005842866508818723585494915216724766595170372958509106879630640144928540176260991190963322098374071877256946691904084317970859972971679531867900094378344926117227159616811629077379162252946341417602363795227737495192083053018799770906604720058484551203564248181724891927412948109355888323754900611062550586625895461662518250351636487068856052832359391123164687612162184653432825285417807885320486194196964435889345207412323712680514468266887962416494365925298073499572512283864501728179864033018193430306920905489121741323755551967967366604484591864046593233650719145623264849418343593727284817711900909271479436163523936759 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c37 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩],137), certifyBlock [c36] 442 1868659592981253091281009569192253317023710386934524917413604621699121307231341684208615640416612896775221018676505848455738891462487925772994479569033569348657342123314505109618307749037996294306557148611835090967727348107207654605432127154802106448344676598657485544804526091702460670030290823015716185959876779815324412565661304355679666637137720819769066128132445298042264699011664418833814535043609741097525181391499763582125910649465747263576457961017823599205694656951213053772601701751976568492166989691357951423192146203241775574472620191590052772394359093987269626332802270469924300972560128268853885563402702456764935525534014842548703875718861920964056530630723450774313478189194333480503681241722797099120788560808014182843415915559425167826742752734723921408547574099471940850901540924054664150730441940760875201973352249488623607396813904062928979834326378946301400924711010592901849003389374549917220002563282071449888755321964927228480244579728082777473244067414453217624114463113195525518762320152454823244880243709385706264704311760474768268104434167 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c38 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨127,10,false⟩],131), certifyBlock [c32] 347 15065040562875955463780556485568176473585544581547180141628239929399359290295292828624410976181292543280313012697132299623328604667040954876044491111968061604686033307972661872434974209978277139944757523091618160185482906101012025772224396344496973848313518667478716459115681710748436572214482043673067929553772469175480521167846132925668704757493770641642468721678331535300102180555026038072872911490919948086029781510171457584873910412442530956412786007708741434108481432151654056466664054621962251075779990767109802147858821852303019868308744466847641941772338744017320633116505965089201115953371000374683206461833776681765604063365841395934011316529367992894763635160448877222701969810989517684689639987922410671535420809947616254243367526714450360474262372093078085632101190719544687912986144650166704394895885264887745429999203791791108918819110735644451118139101882832452075333620401927891926558626476837562161515446938773095983923769552339714544 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c39 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩],127), certifyBlock [c38,c33,c37] 336 2062182083364147448383176831674687217174471011836684811474559447370292497468780632261336430274402495570480807489455158603398267958879831839922546927587028394065700739285101521578790521931958075035318748964779125034584090786075885113126522453904239204492463435106427554224668969180923466125546871398683398681713741142568809504855566655093423533891795787426077035942219191800239639616258027584359975597756910802158983845843035924815651718614828836248548777912769648870944039218282947520077241765862471847049060382889736198835485354775425033135790273772056322089433671477843588637934559745029634240694052287974031087083154316025391232086697974989771989058231195827418239300173077235102760463213704970536268841393701449985717394297580128120654961218971190385548175268770021289966168898154839799913468173652398903580558393127430559861123599845086365032256892117727583200419834548914064938971281569539575 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c40 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨109,10,false⟩],113), certifyBlock [c30] 466 1037102529938484513416769897219550880358220974283458797395193852895525225087642098375148959675894392634807263229142891438331241780912283753491527786109979851234924983792095359049077555849494857140828097292518121635689307060726034889875810524679302949303607749222150343195327636591823091632668086856156307106969234798399387262944879933016748891560037632097767696991169386834784714562974264597172918206293920202330106580237472476432627165768620944725357733287636221951550416076677037727406259470703722808701344147572160375084621595311564572542120259431035744130294672944199455397151118759285864453183174898060191614707760789597755604094938916877511613459769107515158488251820885947553578123451203216701725477025619107492561345821472024150407379139963309189478833726267124309331923092378558782257823240006352250279229112422660769610298931032844225351103162543520366198528834808283136258598930540578187153514355463224358157004620281284600049859348782586078811698185810613396184645582944802770700750247223095299656931400832860481133195792255412422638648302966664441766009317932849440549850249587458157220313828440172568803333045786642863878474415304859104828802775453127939672691394254082239606388591174330638355890416 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c41 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨107,10,false⟩],109), certifyBlock [c28] 492 264910849295711558551170656736954486956879325968369769207635215279887230864214286889007355439447926031020323199015617610690653131621672318206852393724112894223908050029803765530290245037647962357037247683954115667713996019417338797229587883994158548145784293928819878425498238396209063577233832166643791398360420652946747400934502002357074492959553077713582283540230537074691407409239375198167538808801808361722404963583223200287141424259865554054874850688656412776746323289842950466362805356011614033423503616430697696179227623022567762457066471283696885717700310636073235732614191026896229898285440486971012777895551215143647058698585539366634500577656036474948218470744913055932713111146364962347120423275827038932605091620827256098729884113994453849052317917945964728732033170830520631915078680730311542775180473801990503367531758111177950070600444210311631979181789239711011038155660279736706343500175974056417130224469529360747845863597644151250659922343062759226713701768092326925735542814695423145636888151273858693965513552994765581236000647605836455955433825780797852188138160169346611077473174174023889346853912779076715545122525065869960203108021539937912415601572612770561795162354815985210668377177331980111618431151488000298509460946200404184871983579483511513944845531116256 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c42 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩,⟨103,10,false⟩],107), certifyBlock [] 388 1290175310628391473121610563945747150652327648372531417383627931101906791752829151468133662289368882520147569652341706665324201292609764366074208138344578523442695220393104438135655343383328001046273358474407906685779132267466987533436385278307315736703688057925845419102896731008335430861590040002249819711363144315318526301298741473179120491838722644764154313690100074614278629821417217854446404057432941684842786379639598361884377352733468530436932396945615907280220780242397302647900039306980718657514862830311226261659193856930800134081293531098727460708186111951337043414648958348325183855831085618574754054192314755200905956631885345372937520077874366388307054169782005370343832810196937579315553250130171390119755652351454796131063667000507181486949180403882617553469211405541711351313039473745825210159529639378397214307661303817263227611267781823067408677061804450669027206459715520609364431144229070203444707557190370556894376568669872261366377162970743209491950508803254526073741930519161444342539107688430471560324660497338908031237285754433287527484164523666025138966820171171443003113367792913532057043997553137055643250654744255013877981278499946736 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c43 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩,⟨103,10,false⟩],179), certifyBlock [] 474 12220109490332240466749084433554092961897917960710837588767921198885958641826301048789568433204187245757827125611057689211184487696665669945668491337095276433093601205592713192197066603721662632213386325799347723693188747179884241708819663692282315281081218304526053290039170091719435970433393063982580156648929175326607471299046654729671085574377553664245154582205687478044403278221896987930946823345527983286717229667609778796747012913114991235400412685172408711360023015808958019494227065675362983882291208563270027386295830448349087463899477467420323387166115640952117417067431510352133709951328124989647483267799571662660020694049195259799686693995679204734056333878195675420479228440313122170275877144849894530139636066328769332864238450334061383318013543145129421792358206319681392210246953918316712290776902925571230146633164340040432378517964308166561097289282189446077936113416593658199153868302912858542669392550404978139007472412244692761379221764121132276745075448152602297353876539158411996736047349838853605774228737265729748006358967373312332326875015036980502740415210384136981549612584679015505110193640733603921498090357409743049418640376668818169507448681846373258150060828580722531810316494575248815390960 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c44 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨101,10,false⟩,⟨113,4,false⟩,⟨149,10,false⟩],21911), certifyBlock [] 55 7741373537403035454248710997555581750179072567143877354813230991312068345947922636400082261230210985800295266782826361344434236491480750167555335831066352384600445466635480889250987010785656590139658152768608629636613995833164507238755907657724 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c45 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩,⟨113,4,false⟩],151), certifyBlock [] 522 9915812784543828752547332338147094149709241446735757907505133015111033739532458830299870272245270998095710668990606859189645515242585979664247882378769844128270251830602002497947258112620755048922837291900647665457202952576110133690432196663617125008032937971862436050762448885620854627383434601244516622745600646734118515530021389377061902092004940733976377401772252108707715937797552651622039457467225979547515720004450934834441010872123450815892865234736838462030917127649946709370685193389714719019485098111192910244463284082994131336493409749604819647370239488135347398423132833644244347056547010586885745357498759492845056059800376346850037069431821402628885987119824375577838081905281268501837453735057863806994593952826137498678456646446478579005676989022162909851475713554958042922058283817767164560747461967010009177610228580443492703783954508191161164530386205856545470045364070243268812795811894530610466198866224377577275465481340882297184855604221740833959004030871153669970803006887600177824465401441223747352958244115573678797531363791418383869479532514873116520059131220097541143525123280673456473851186573634577744552830587895063217143758780839043047629834360224471632210161141767585684262591836793588879406128887801047971229118381797214867038797202099560904057367070539805914230339566485353254428293456530609348375159940988958771718726020335496476399821526221340155890137128979935677387631119641934478638450822310966754408270176496025780759552157959700848 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c46 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩],179), certifyBlock [] 513 194312036175094004561788373193902082778595533216705640565188986082561359947360773660150175827289969605617185270877486399332657000537542452350609420217413183044699799915383729727668977779949542498686437378413937664916639382671102238986341090372942667764755665675259963773245686386151234406771954284604985338472139019576915365552308066844484086964886407612798112969215585297826682085398537593837938397861550371537449993261488441834634490885134120749067278448332281073855562061128354007857224118475672570490357311949465618865484741552795643591010440259308913505567317393615118949110605236557537069552963305839214413324582207142590425128591490867048932607180732990190772294672835505135869630196743428987578657092004900324402701449412463905180530533514641819315633175814127927344820769726515441936131025886241484935375248320690619654537812841763720605358653466843702507932538083335057175406701384863063724110231740118189373197440970570886318782888145467740619104 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c47 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩],157), certifyBlock [c46] 505 7054288995204968605208546960838529646394856623923057906525425324228822597420597423918623246082727086550901290323268194996111197928453716295045520076324420224078571592933285665290080722927109680177016423916389846248356224088166206761971539936598040502546931803263240412172292222507611751116337953492994728033266119090351481221181163791644199572306959725690761540212221468492362945668830087492987756379999316023093169081174398947326862474607476947863115283557677434416106402647649036076074590896564472512410135932698650902796957160448454162174421842413156251300205055630486475814324621270205737558561105421534293856134572411764759265361339350125444699838118902708728701341204820368601537487455162375021742238993525854712942964895547197069381472320810229605355476206992448407170836190246791978333872186517543546477850050883258638284062610537004554538794702892121917911926063667634312770836321674317777747250477341776234770603651984000977602791730918447124605917586600256707175280578018982080926554975393885764839389422230862787409974746217663930383188237588898914398302008696612184277315280914418036495211956271003807630690671496409852085628286527698164024840741757142303223 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c48 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩],139), certifyBlock [c47] 458 3038843466155532175372276075006088469972406343710146331699443919412385255579044480077742279071932961064898137022101135762399617074774454588478149305621146344678555418879423443260036366034664307570954737974956183751782389016221456313709664309340552852265687588560471558725832448214359361497444436476546751707538443899954920217987519694397796308884012598278683098108931684819435030471392641755612722597418940602821219774313828039344256054285888810671429688069064604964605940703729537573050989555465207300030700055314019062581388983850676008852844852854491839670750756653591471584541329290525967724586892712359634472253840967289776109397586728869370648004959580906850900299966011011687843027166988953515984638710930589306274483494909349780877200859468731784476845643034701791745665805597942075599643604842825509455221956443360148316143954621653759899195506871148643258887453675456953363690813845295176422721782498722104745140551706598307975115815116178782343466600037759023275221874267829605753350213131422465498806720815250417761550746060100110530547549002643306432008239795635980468727 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c49 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩,⟨131,2,false⟩],137), certifyBlock [] 529 7107195320654383947873261974789490012317749142959677704840329637572034013086651576911220415616846190632453473969181630257060087067958975294258014268068069759545539921422765184066636684676430643382539894453182189632817960118526597876805247001139516983408329340987113706863259423513105769952798959134721349560056767083045510012151142635451686805025948382101144473718122798570444974746163390473006280291656419037610510982035566333955773225402110169689970628454778893291238566843170047526110926201572559982021104548718612990465476287213666521046964059540335611101352954961379678553534348705615969473315215747922896805592471679863429129243759306590383771187406611594852406975447065862346679217414555011055583884146654378271490133110100114462821809157783762346970483285292037216041714947121705111956204678177492335883338416853506277811156325003326280451699765837816572394073948184733299429065474712766565827755829748687432017624229240329023773555331782521509594049494386846507404309852664258751110703121814702769376459349796885230718135940041607387353509443785945741896823583156735331832332352129612674596082322153422162992644737953150262454562741764570430983877260976895815594755417692477128459047706282548182195399386850994432564862968866541563333772931885918748276624070707339128255705440 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c50 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩,⟨127,10,false⟩],131), certifyBlock [] 381 2908871499973483398469790147717918766718464349115513704225026840752605586533818246962534148435548751405097069480437452112522724804440099527478271562104672038674991158342906161581378670483600650473548756897483295296003027453632023574094624274701824386641257914575376286995159057090392772362066649892730776362991247864064683992763947318849831801373351124653133761432346816381512624711906911940564433360444290340483197702612500921082974650438650096287094446474081187450053704731344369380754284143416917744999870009552998535263380504660524389685392742605021213371527170218428497161525231997138290121126858214245146288350113179863551599194798796639701867285724274757584433617966308969030066700883620161328887528426440928305315158080730075012640829380541968008000803165314906294572740802722723465530465647612604915192955758080457777344539185353769809857325482338868391560456395088060010006705227355377089881015240339303432884857892418155112465722575587952763032739616452944802109626969972553370937187152264345077178798978293388159279282281003412564968859192838606743464016805953545144798323936673781636486792408843697522474074831703804014933333445374304 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c51 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩,⟨109,10,false⟩],113), certifyBlock [] 504 9275659032348696541856851649628137349275315776154358050759861974443894612464061665085509931485829923486679958843676430219273891239686330017690727421830467269627257762327830550822741893649746976715779956681508158279462394378114260142499928666717393806806221633929609889375454236335926116590757402839205200508033532373378543232988197411667519324316796953649477092197595732619566928625197126933112195085856680435263006674338224767345443937648988260965343755599644884992375504358118980632904978248701681051507151576645241993893711202235081436304462861210523272855673946988191273109312966468596769747469210471132100161800096465073337349514392198607498113090629601782688277044659290659983798478330263808978799526349774058148899858003730691001069267090574273452456143698938296764963745081079991295462427144955863499548131421963730757747243464322412500982410450921114003472073695740951719886063608715735174243357523070394493840391025584038155198343305235036345324421410532082893950154646179144653749648005194030799608478064616019269757622799227226984185936741457945253065214753423277019408664980343762104934845235481437358111904219627097714824232267450090004170244006430075617212676410556347512790189557022797806193546415765282702111865785197884026672985557437105397320276137853555828231924226878075715069945738415189497622036002418595516826784901308235164268255736370149128881447682883983520166112 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c52 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩,⟨107,10,false⟩],109), certifyBlock [] 505 11384986715428371501814186659216718862321218327077598251865180486204563562759446693659870447833644765059031271601838335458489703064157874514406262887196224935708885805784778024343011028945837877714932234983664250897002574084481785091305334469452674556272558056226005954433154829773992358071686218678078023020153146031974856553244238551924494378520544626825272252853453266766437646085410251856723265090210533873791596526369957740021107403961638981771396048250509358959744671848351498826082119932304265904426500511940724722096796695827742775262212490364952015902356289977570677444427368773576830170712377148146565556906529173684896421343316299454802788371177293349349784345505909380088107710980503844553715095403921504467429139493284991720664611392319896487907953041814497733148907250706458367692507337124343645377574643803915829193293614416283511036203875231444297512002945596381454239217519003727000168167668656038051457553789386473727777236875635655533046917369825247993467828453765143820633981571790207479137745051018445010408801502321983674270095472928676595167185932562230263263029212125402989660164259505002933210223139570050736689138875613918805604144765849234752134017686383354535781007725893538210864131175037941110441666245558540548286870758958722478492471188419202310792961368218953090874760043658693824070074573125187351829096519379522781417291853479482635751711663074812957226205328958080566659615198233452509119310578160 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c53 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨101,10,false⟩],107), certifyBlock [c52,c51,c44,c45,c50,c49,c48] 292 1625674099968247325104513697981938823353069550392971352049714723861314966017167080115283909275537083663282384223214667748211150751029988951618177027779839623476964587313219787892554811404234016188875106994683516620165270968298678137806692696849753450853864961163944657401033448034520519089171259039271141078160077408834935763475704287144584365271234376639688344596958307395036988257064891863211599838116716169429900092118724907544954048462099187370122924816442788633469474596846866136583150613019867592960906833515014272998128762167667888235498225701828766052305179402376504122072997617805098893866935611598193027051547861056635206000670310568268767884134137417409652797194163705416013976886260533616893261595823001087486599398761804670957901595386074218773443576789109406680725702747998984456769015 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c54 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],1173157), certifyBlock [] 6 5444185563731117426214839268649256992764 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c55 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],1091247), certifyBlock [c54] 6 11149692034521328488887990822193715096838647 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c56 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],1009337), certifyBlock [c55] 6 11149777105114326374122974361178548322951671 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c57 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],927427), certifyBlock [c56] 6 11149777105114326374122974361460023303856631 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c58 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],845517), certifyBlock [c57] 6 11149862175707324259357957900726331510874615 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c59 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],763607), certifyBlock [c58] 6 11150032316893320029809035513045994363150839 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c60 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],679653), certifyBlock [c59] 8 28246191234076133970633815492756020728088546970229798855159 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c61 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],1182575), certifyBlock [] 6 5444185563731117426214839268649102686204 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c62 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],1100665), certifyBlock [c61] 6 11149692034521328488887990822193715096838647 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c63 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],1018755), certifyBlock [c62] 6 11149777105114326374104084895247069742096887 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c64 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],936845), certifyBlock [c63] 6 11149777105114326374122974361460023303856631 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c65 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],854935), certifyBlock [c64] 6 11149862175707324259357957900726331506680311 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c66 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],773025), certifyBlock [c65] 6 11150032316893320029809035513045994358956535 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c67 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],694189), certifyBlock [c66] 7 420895341791224236382121731342076420625573447983607 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c68 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],626987), certifyBlock [c67] 111 1588502273937318453455164280445745619528094860213116234453399350266226988504893152433918981856100740037488777602407461230552636505017478936074328935725114990581951387711953046731296988297689707557086511238748632418743424173382598219614177061936753275757442574342089712338542405790696858661532329980062102114289773560287235193954807 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c69 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],1179829), certifyBlock [] 6 5444185563731117426214839268649150953468 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c70 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],1097919), certifyBlock [c69] 6 11149692034521328488887990822193715096838647 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c71 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],1016009), certifyBlock [c70] 6 11149777105114326374104084895247069742096887 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c72 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],934099), certifyBlock [c71] 6 11149777105114326374122974361460023303856631 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c73 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],852189), certifyBlock [c72] 6 11149862175707324259357957900726331506680311 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c74 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],770279), certifyBlock [c73] 6 11150032316893320029809035513045994363150839 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c75 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,true⟩],691443), certifyBlock [c74] 7 420895341791224236382121731342076420625573447983607 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c76 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],1180891), certifyBlock [] 6 5444185563731117426214839268649133553660 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c77 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],1098981), certifyBlock [c76] 6 11149692034521328488887990822193715096838647 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c78 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],1017071), certifyBlock [c77] 6 11149777105114326374104084895247069742096887 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c79 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],935161), certifyBlock [c78] 6 11149777105114326374122974361460023303856631 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c80 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],853251), certifyBlock [c79] 6 11149862175707324259357957900726331506680311 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c81 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],771341), certifyBlock [c80] 6 11150032316893320029809035513045994363150839 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c82 : Evidence :=
  ⟨([⟨83,10,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],692505), certifyBlock [c81] 7 420895341791224236382121731342076420625573447983607 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c83 : Evidence :=
  ⟨([⟨83,8,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,8,false⟩],627089), certifyBlock [c82] 135 74393111850780179772877416522821363159498621683327269886920428886105789218112156116823529772750418230999813642618003220821671349248798691408559708622131144316272304436778948546183470916543757974288040039815011658200615351539168771923225004738327788348264562313922461347542198257034099312680997855416429525610068983380917163068746138024366378271651866113906555787451294199 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c84 : Evidence :=
  ⟨([⟨83,6,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,false⟩],626987), certifyBlock [c75,c83] 81 264406043176269455412959719533466168133278748250646404354639878981445253491785138368110185551451929968093280343426698196978281026013689398662238182654666643669355381458508566794989152394969316478949833639907980190216615013169175816369622468158373157069815 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c85 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩,⟨109,10,false⟩,⟨151,6,false⟩],157), certifyBlock [c60,c68,c84] 70 487305723882115893358446979830301492472185665801982376843755514262181130944765150199311109057117496048638611746103666961131668543104613728332961360896200296544074840200979932307595955254597380196241876381701669684076072845954704887 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c86 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩],179), certifyBlock [] 473 11937821222715364957927619071491558417547812083544398176434484326151402252563236989701802302890524328771753837962303538944022229537389295303775962227398138493277329073732961145040496873697124962051784462719735599066177026043277890504056101643147367478393323341497164439982199515846960520884028969446323948923999573926222503952063641534566506563658582497342442895780453871021504605864482750491605129887428713185876131510758718451806567844030193862388451310452631451482486666816547949389926913262651438004545788685938924500304418955291950806975869504941240380326132486409969926312831148373672849737734474127710597773239263584633224823106950958309246000931177735958492848450952557810322248561983140822344616131415363589479400555945759294068231238273369835706072441012436934590432710376823267905354701490312117454760948373688137852433051865464906136362457049348570809792 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c87 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩],157), certifyBlock [c86] 502 10866943070461697480142993498855846083406933869454233567704023120312503461385152942827674836640896427151671954226435782932633346935689426828769612172124486359888366457961181372639825106827771782032768591890075685795452331878938319012547806425488258400734246771424546038678288682534983480254446749840946344010061774933382983922735457264190139983338540115769448142064760803314618391324809538996549983434909680208818963047345783965021211255560354800316365606651930241108270208235671045417839132875059404366614375372658112342574184968104136134116061574545858278075010898506047117766167817675015738094221925620867182559421414979602686202946317735394911338442194131361154434365847153759891428513063296588006334991694388217631334477214645762316244136887656711321605094785814000462894586036617004189926818370180014503247384222425219479638601800303970033493726931030547002313973737264838721127946004852266174413365130490443185928131570163592943836064165843691871064669454798498703778240485726677509565099226262639694656221945158261058259815852457415175159445439813410578996793749465104373600011471597182562486219126317863715403788532032149595619831 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c88 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩],139), certifyBlock [c87] 415 1456705912652344894365579249438743095507906004504489683681938119360360231336579971085706726844550315558421127712087438966705931318282181576593896276889805679530290867973972956196064610697187382240510051065531386348033244160203788004980324099662114792151192395648734070046724812730533697006741244393973416156750912173956056371144433411957858986052533787462339420860002504074664311985458779399562095683907574249225448762054325036563556755971714592586595289250373641259427020306128350470033994588747011758647851867984323203565692254875068753054059369228401949010885733860814193545371302737254440064697851874479261766049306518066860758365719893174789042887790765162193822596100237663851281676168900289136756227407928501724731612785943452987474922955803079482821411988104974252261628703454336562666346067115985589006902938024751625529482354031075497427674807127714115474470435684829805639831138878493390896059528901839563508068669840104310593507532341653668288853245534682866929738816077962150391 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c89 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩,⟨131,2,false⟩],137), certifyBlock [] 496 19569088445423680556544783911132307986732466972971890496311630149506638933588660140008747260933891062603617383763001235972573936156108253166417976554094584560931907623916019653463616721996569532260671290489996018054181293708727497082134822385395702375362913005114480798307840307823526670008767220691261338634918129648286075125730577544231070303662047506176028199247331069428266297547861082340353591629461515333050106616624307567954046395983152725237185081463811911973527006570973349811242206577951927676885170520137310823065091643017889269344520895100478661408665670101615191316772788963894740473896108837824368932672157691257615160464494683043430080694241306059028983410675641575046670090016077212746403818191946185382108234925106517662391182725272769508235676220605945579465597592836826162669284564237818946511240842722063103125283137057032614198858904567282368499740399672228408775858864077230632707270621116798944928945947410007385361572036465960205078315859183835062760876390523670181350991188627482013533785668950550263621615734548600954568732260308902412157335734695993388635089194239786500923571511151042036614070702094504482765687146993140080 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c90 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩,⟨113,4,false⟩],127), certifyBlock [] 434 3658595710794140068566941859473382745281951393646379162852763918111623807015434775978042604468233820035789847759746611809036609113819609268934284257629708783861076019488357574668274431837924050666204113420923852771830733069885292748911594208511217318683667696643890408415648483095142326933933529348785897114140337858906489987566501333232708844684544534557961128884694970864333014879382695275051070057695741257997855080148753344015577917335635563374759614252605384866121483390693753152279833872999100842437993942166786251790446862201557661168208400149867370813425124394528893320187178814486263466030539657450206418517373188271556902079458096145167238520038208833057046711752687065976197534860841061329319156855622378973392294055508444579122130949600896866777171298102099341841977829952151931255421863372995821392536522036319348314557853405653420565777744778973183879355436403786889124598882566071137249677722188069219062807552653780266150367367613357123458762566078339436024889943978595123960858307384445420955794569960854035237416209889022647176837481662544890334267399645337208404697261946775421561095171227928026858638319327128357455596938171745457409922256681689565179458884494009214587099331076146201425590884462683072021794234438223446512 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c91 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩],113), certifyBlock [c90,c89,c88] 499 13075510213916688139058050547922003785962578002217495922594256139441140169538140404224774611383942009606513292262177502268611187024621742349317691443011860910943382126276668568715601935847519725236116611810237184889908554471675322106773023693020192663411102621945380208712746191676827101140617425210515599699386691557430312535896010484068458622024155555837621104770931672384839826869450188068270443491330129891343981787113648417031644334984175376853656460596789276106519583920514929282342683796613102296290049434627801508221965723891767507914180472650890621226996523016276295130217289234845876738392076747709350918874704462367286162348629648855566348663952284063187857485453299338873340667940463590526095466149694433732091017542605469956274465090381532133346709344900742376960254772510665684272827658375812066283018586191518951498980836061939111663473038681287765985448144130129126386779838616435998528296649623103290754769496800423654182300258170389929795456045557778649530594291050354023766413105687285160694122018118712608298366035174310157551759451147989893484425271009729431295376469510722927605673794091463152080617805720482922450757853817458844749940879466900096628607945658703739886429150985029859061562107332293730805783537611887513157885981904407976169302836749741117764396026136953673029137897107490295 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c92 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨103,10,false⟩,⟨107,10,false⟩],109), certifyBlock [] 449 252627368000685697726163563086869163926161083270353528024815442426006762170483507415000209764758309904474337324725896148138898648670266326728508395290992348901533776881494297694301631725603694424828972195019968362300135405053688621975716737101235236681723652500924409865283044328944119120727287672433782270710537678844314186519877720054936366983476111070296517577647715251939116365588765414443588621121815667815175988725868250121937783663939545223494434507115132965684608893733704345215829043133059895241490684642332302504016212274337342600026661325019257501677599049411395484769744500020991973878524122011401666097704813517347968605114409521502159523694957017632223916496586745393281816526741890851795822957415471288431870831702936826818782266667598808841899254688847707786210020322209563370620440842116028499462579838660559475564446571228683754411069867176107511162672618394055571184651089334530215036083795569590892741611487617831406843004662321555700310373348133183064452219961642040569540008694435072863236411911462887808699870147434783363586237015141857890732971952093797349745086346125875363931629212535667255277450468571631663017594832599518334135323951815123984931554472764971713238716696386098878789042507812060405608494569300829033588409507978868340288987066896622794359152 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c93 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨107,10,false⟩,⟨113,4,true⟩,⟨137,10,false⟩],70229), certifyBlock [] 36 113688102079738483162466465104965649441165492374766722535656445705229727933050126368257217651911315185325108569261227816558527066766888305742704961998907047525106447728636 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c94 : Evidence :=
  ⟨([⟨83,6,false⟩,⟨107,10,false⟩,⟨113,6,false⟩,⟨137,10,false⟩],70229), certifyBlock [] 52 613251918088639171342892209702233746124110755701655085065644095860307880685859378601866986820223397353249650083917058090580394346507209097030128267965543435054751510276766911158121523942782597644284 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c95 : Evidence :=
  ⟨([⟨83,4,true⟩,⟨107,10,false⟩,⟨113,4,false⟩,⟨137,10,false⟩],70229), certifyBlock [c93] 50 44390916677290436477677509829538342540925306521792142839492491733554068926964031998438406259274146000726180240700360777409504697304784686262413153766850676852861896419156323515055069731483227667866806268 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c96 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨107,10,false⟩,⟨113,4,false⟩,⟨137,10,false⟩],139), certifyBlock [c95,c94] 67 917399879149805269432976719624198105485808971749709024256333326103188652046642700188149941180542848616951286693557468761268329248918912180951949768021907633315103299716964629988350730550129879768445873445572081413156738288855001537151991 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c97 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨107,10,false⟩],173), certifyBlock [] 486 50637655944142409581117772165421833332585434315589411160451726892116126748186917866586597496331748631099429985474526124725090240203337103133230403943833080102592925466520784602561142274565923671841935991187344560738333333639734654111288163338218599301242947940020627640233397080704634298075359689891850051366115984631753264169536823029014487997427684781374755225756814613542364212889986468653841553689293998024868983815418381411682095333958512669458509251111451219337365293608143362612588089009886292892487865646971447949552640770550061119882852799086053275101370388467463430189922752935802056699473464456613893051250374297848058720161565058866396003528606974183690956154968092265681774367915091773739660949452780713798126383762062590948693993140214003229864239940769673513036009539102080816519151568472970843150432130264588436880617936201767388367033620037529847440651866014066220676780711592544 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c98 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨107,10,false⟩],151), certifyBlock [c97] 500 2425886716673438760467146299425917034929753301627290201287372880511577363911275506508759319899718208316215661218561426270120191071891400404932347057995228230770131967544109996907696738143806357811356779920786582133136839936342206017042732045943776997729155651250459329300328994320633709124976215869156792788062445750884924359135802523060940726753851180571957271056313989226276672501662316745649535167872450365269321949639654316071975873043527079941471293066743980366855555653371102876932582650078458879816259493194194141315166279645504873205010773921416776522032950932633467702140340902340042747842687319552674821730624354152443418413244984431969665602139086146689640281029779169843958572584033770219071286064241612459982647094323475229786128830201416778114295035837844780340366918431642035810937591190086229625213767114144372518374924238105865198066571054757542451633236368032881387615844155594825845763354890709438471696646474008470140710470467820730433086803409155878378564362959561472636020316181785219875982188009352663571336560119790699365516317233734910754579546838490767323777191337883498101401183261588305893786103 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c99 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨107,10,false⟩],137), certifyBlock [c98] 434 624680142139276499631845236164488557941868697282830737836462522451881987720492337147194294417552480972391689000733039981413796113054388755502111483161647897193098806528882404352942150649427029213513329398054167028902918486162979385322267350678101694248398104659677539182081725585204948220556652957003367722475418190354086952296337186779085461433554559691981005300195839491158247867730495019966784640202284966970817831349765271736904422455126315602397960371475543366576692635310552407997806441379111913511295694575012854185469766525678053944685658390097638322878752400546976548752308858857068486448364934561200932139787980310203415068500193450359367406623710767818142258214397514879855050761728600271727673203115394010893732563326307205485353724676610120955693259132704105934582403760948844554811378354133032189202621638247488025904016059483582265494563145913577593982044860164669171513793228333857962200276275750517366722578054418562276499577393031497646642389601382494887644955236835849436475295299638859562177397239 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c100 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨107,10,false⟩],131), certifyBlock [c99] 410 184775413373619949168712062530848732441240651792396399826591374852288573779123612025587870865106959453350683611843379377601419556731620526076682401121695302967917136310567642938275544877520148735301707264422731566586365307995612577550542463024890832591988161477919230955435745667759797004001831937023420806881523843229064117403854532826763418526305666467749438433549341821021271973262951497803492647711446851317615725281211787096814101493654584134003437881083428638576547361074546335640803426558051571011031543466243882713176947855743088856265829607679006735264591453270447595537619819964382979468791879905293166921167289099720143938565617537334402614323419991580609007926985328174898375977710205719832094934509519743110080047397464883463660991900073511348279163991735078733444154431959732478597048936836960324578159436765351381529285066906888746946470847665570713093407431180972429663959281531524059527883817322690105252570777828470195728722882204225051708760231822361079 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c101 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨107,10,false⟩,⟨113,4,false⟩],127), certifyBlock [c96] 407 2199467296962678583702209513354841014056732578806130305991487231773831174072770909968417538850893171979231042213330965963063388794691163137285141756978376968241902535300045049802267286822435006854888839723255950029913127377266259332194045407128013492367584426305600615260718061371381345809681996256086314679515591718927986721223540189557377089758141500940180238931602589502199462427473992234613168187371135249577975706410016630539759685935035840033937342523962792340318428990536327149652718177337028395537690898730945186685740817473575271234431426954513251689037159070740881856072534257051976585196960852465787676753602963969688022730654244148589106512766767561601390365420929843216589401189496870645806998004630752350182425484921477923281533476834127165011517036324049535212540954506362572947696464253399797987339348456024019867714977975160438548790546129511071358812476570532016124348108019922507475294825900239806247714227609691982340040863811130486378747281504110348440269133650218911898234411751307927301899968368015884537928407596584420315003500752177772677129008379376522415886044049191240099044971208487893244960062933836131763714871509488 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c102 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨107,10,false⟩,⟨109,10,false⟩],113), certifyBlock [] 327 7654280042321423882505261605813480493452558176447888439777898465759357321935252673900737672570248931774285439543570748028941237431401026276307958629921680674176561941314250065569903881446072385297265148429294813468360040312417937961135018050672819218102786375853436707269843337791104276390606669207901152038539317389482106512527483606404944689600744948855179332701046337396910580413856442573044419372587226460899805916657837263785760337472024364500429028157269108629178654225990192960423543298273402340428013345684272904413311659617855690850773254740698448762733793233244122212972885812710352750929774889284063845864125725647652311625900244151268493134093024695278445057754786670413344307712601620623187294556606070831583647847565140738991136973818621816441375374508853525274816710577043078430173523079474401861497572109097186306876597770459343568202600866747704282964625848606988291027582239162608 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c103 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨109,10,false⟩],173), certifyBlock [] 438 12141140097139662857002799999906176051306891654543846059163694294959908396521691757453740757031500317338819736022639405971420818878941415212277176097854140116570404669239877072969596721533342915491821721153589072348437927515099338690926624140482360786274159769916821927180429911324330456107361168417599147302076986515845924110574458131370960956830842941679155291584327358245172596778449194617334362666460661707335685589087496934232063202563094100615332667248883913550947093124373723484400984164841527900948011961222436210834210023473131287163042004915108726441127910131476731977453360606978276431084550774053345665084288731797952519254649836501294353105722520554999545170947882454838338656255530517847419611555485441186330261608336547229664281695712158156886935449416150024244676063419473185183011275360 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c104 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨109,10,false⟩],151), certifyBlock [c103] 453 3849647292128950023075438232068069387156278431370075615366559223056097719038763842333498748247763547917333763858545328232639810133375640077357257217867216458664733186706811038451793160984577276709565635670363384458421869726303923381201431325196837908969947195958258123014499410840952975241782854662759540919035013066730061630381901020878368584896357024594702807991007322785200755942484653471504583127434148977905391268162347686409133838487877331218978368875019918733004877566342128374835711436160086313078564026911442098200900610181510642957332110891235319289931338991607852665852044422019588845776477393030265422852828368427478503346298078662536772590216033378492516484725656421917525859129136439637088086514078861825828538299689176801367330379359961057625484922957643776830307423172394283094185796264218711306875609066229323674839148241198114842406336626362696847985298956496335358372188392995157490274950922802199436570291878791854446925279140219768829420101324690997929140491496512988334577072969875959 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c105 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨109,10,false⟩],137), certifyBlock [c104] 418 14681983180257635572770186576149017059662884757594779389058271836559315701957326961574847040653883104632523301665529486173867066643077506218852956168345630721903659763177631639182681124030075882989194090445368158566018985766560348274717200515849767435139346709797827961956032561750086028479828288507706676920686865102332937674271253563417386379660185288223819334575014938283931828938729750772324439156327253565513689216259280827524557358481628376560520050535923100081084854109594924993186883206762631088701093951935245905467616945058707887596634580907051245930400211161601491485571477577807494444114507306904369103600741619711634787608973225462902191016164057041182518999151689881137331237565929843165017772138286693569872334547888452551683165489254019597677463466626291414850346609667349952153977047506026164858749014838361927403356279320681563529571150851277456486316604567559590239473436284513958778138049357596646212388574451117964095156588524011265734775063338223213680132599 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c106 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨109,10,false⟩],131), certifyBlock [c105] 382 3509095511579136918175881602109545046038193388866575881260181403883602972615462616304471049585989221823220639755496902154435507321654069181283002808626870137899496702808110700924002114770444928849387706628276763560648439818387306073376804984619788239699415477577904573066700828520766948175371408175534466743365216426151639959075153234891040023733967512160829323727051793897400813535363426865340509963975325914063821680999920425620952393168099392893405193562963478732064667443444307931260187786665620636821275126654533525237628341000002677718369932797378209431040684646368384554182256377524890452994918483227263253846573749882084347168273421746780253617687428887651881956298482375587845418581878839079300165958537418646864790449630358727332027659527014238954514364855754085325524351412877783284688808188274243958235888919104939017532408245970415431278541099626339506572499976462261038352971527935372596871671 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c107 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨109,10,false⟩,⟨113,4,false⟩],127), certifyBlock [] 394 1777873213528605050923189290852516695124176955582996826769013856006455228530969495785760650805915834861822730219330834133142260953343224983598795426605757604511080092189663032704872577592581497968517230819043931483212218235054390311202469217378860144421331358812366441554001165885961081408122254920915136249671766363919110788182498777786972730003111312536185228888536994347831640808957402062826347950378497445734239844361798451922900778167867132460392638561032657005627770906957259757441067319963066602152874533728091043340382369276128726651124940741451771216384798751862459404427275958726554109408077414335199727077763474923888282389644634429845554548201361246106073881924742520499014943780630664926934103773329619072281709860469342144325445688296956449790637671120410194397098387099879262595694298102022471463563802581177782482134075265135413044431848869042940642676200482383360946245248829148146144449662423808445700434686862514479230329038268819085122400060063977002326791377772282749965610550539074634750215464292748771619916319473490608347831039278672869139438239909155889334292717338057941404041654235266925472154975684227645703146147113668105409056362045888504499244911695256628528825954528 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c108 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨113,4,false⟩],173), certifyBlock [] 394 11364159672189299058899667842943794068570984754908731938669654328515355735688071284153083180908887274585452829164056941998996537050224704937492045656329761457336701577615987925301895706701951798450814135610589923132026627831173241981619693839888972266231631783477930325831752809364651169330891078726236679368766939448917374938727007826272742001671047793563494766870251445490330813168726624146055790235816643884083485751674683716173169951098962969580255816395975969004121316807408809986927899218767799882001990912599283752995697559174993994505693794804020236494149659366113523584915922331484014242697346000286780310641872213700789250295247276066066149903642500154250991196884887926528070279513313968606348736 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c109 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨113,4,false⟩],151), certifyBlock [c108] 454 2964375866500234088939784140206398479243457502268770292735739086547828928809857051798965651201587754169602151476524085328162257677488420691366329351926698783427737632067510180281531026071688746440042594900950295225717188155093088459977646559014044657278843449067307993267207828446875962920780042377057248074663621126332595904832277330107537991858494321897532913494826526285720018375428875177820561652089267248591810812942804548730896111068436842210757763695866219175571785961830635902451125213898953394558437999250342148422852566765943187150869322916520623355955962138857872302402490901757477502593969839293664545662483968888450740234111850198980551745065742532713315658577933753205100195803808830879819151436280658536517457341517615900169729973571490554964448639429180772335205751912021027049187799726531030569474316783392179059808167891205382250553268182187782761117278501227268064286465528680690451765831903285185827097768111376459107166789758904979482392965774097252855 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c110 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨113,4,false⟩],137), certifyBlock [c109] 386 241841482892506860322224454057855899160557701806039423373555368452844597761170182637365360520688064647740652219725860935502310075300056705326645537871285737288537198951765492450442884011919650160611618784354208532539117517999920085286274638540960917240099424680326897565804878115454121810703991134644776411773729600809153741967399206306792966395376170616661981308652654140341036907837789585058962427435235213000529022100258876977186607159724435904777574126800289197237077703386872316449727625375972464690973096903013049572954935657023412747737620007132443621810351776371613511323494084658461767900489808833587794882949877988961482186713228953766639423427725423073390046440095498818043106659572708807054574406525326100056158385046027785173923480261058553941226041470589339454975155740343015762707209023059995068789934692955303126531092995154352351299973649813419790187303497563734965862970776355319 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c111 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨113,4,false⟩],131), certifyBlock [c110] 359 28901228367907710149959260015925382568553959808773299909504285701492741918227184050216940830014824875694714072720849713172249331031855045162585161482114187741104824937216320081677870723348186652895547123632312171947768097552089815513695558839180278165267725633467243324880582073844353279862671709036775376001089412931929583569989415059363021391529041806766290745103629742765480775769526822580826160940723079748417622410204866346345414113742958531632479143882379701435144222097393432788152590401375025495055070937957044356595089385115682294548972626131778744019668085280065016551925357727924465741669830115072913466338498075732446182604383704043770440881048196309551684072175024366623485367667404110185425091296681663527281868371757068781674888179378179797105215475017971887338619152081021841050439950251043356567079592264183 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c112 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨127,10,false⟩],157), certifyBlock [] 481 1481827164143162924223311497940223880988524358907402511750283288099294194223517217025430451066878749071234343264682576384404956184449779934157849472547026650962762232165463469948261395921775265941171929561928847105126099228366291824774970347738403756852018195104638207800265218125651043109488671551456483940321152153710230078152373793691391437155123397960577108855080255474487368160143135576514177792810529512528437978345168812200233965603896342963902495166911332924612665042385340809449495556186765943661439866223764779487625033618002071514958085340001753740317386068662443688418804975235053051343755242904987377934399551283818662437795095631667464339006887319271223304869717787367264209428750124382610671323046447356237110392380231605529770452788847228461454952754840759960737001000964206303906247902664606099882784605540401229085436352416979285534987575023286446201144157997247987936 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c113 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨127,10,false⟩],137), certifyBlock [c112] 404 472206635709677003247185651104672052222040929609617898334413273180323560235560549704403802513333374608554990446097472171722113495041808435005279985595953434508982813293910833963636969475260630471598309856031271589411719303474213326223192409717185879525730317747439005430586417254854912820694832697034411080302070466341285813708005733916833636975489956073763245750839538806722307939444259356079778327551731847412468338727801356034618088208737314737627395916011599456414111322263898480268279022639434499700966187184683458927335194308360801196092415599883112005914609032618805882359701212792151621869197084868263726808301555165536315955655596611353843906396124452806413142830945080154651705897219000999063066003010397556059247895213627122030006273992239159514906796272136958394426896973977607687957444194714547988239585732823356136470612678332148848176010955217962633591449457593090066476549669367 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c114 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨131,2,true⟩],151), certifyBlock [] 509 2697016591890642375467574388214955490781986016256226751638325788838674780195108021799918754916293105376314762013823215670944470240139419281006400294665656884868156475174955305454258166708022195827958679378640914247120686461079680082916195472549289465983355683263115348141442851438361430855478725297312187758595394845581912355028585436720061873860601192782714757303345078068384994947560115463118708247611162802859363858158993857429999620453838103144974180171877335026711240608482374913667834902360910124651209394148343384754819193356410169991336656723113592996924118849009052270150628246137530383649185188576571498182900663577072499813539950332055714067176815589194477226608585960478606889225704193749201021728874940455974819679865301992108606411854910013113775294921676209725175162393309744206640949865228696326760924157282242315840375825612045553965801194407447668372989250400338651044295996076579330076709719724782554579837184961687332266165771363128382522816 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c115 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨131,4,false⟩],151), certifyBlock [] 508 5267610531036410889585106226982334942933566438000442874293605056325536680068570355077966318195884971438114769558248468107313419134058895759415707400559681344535379721429056130136214364450758754108149642815466450382030167751746401567696015023457610092309749053981227264814516735770513899791688547044877820013415386432922038040287229327144775274520689021126212335364167211541882808071962614804024050286246663894042942298563209615013264036940512482823457282261953269985677830585764873888138732087065009662357912843226892917320379303369497898529829049589335307598767152859802157573257032932916098743417255673829036807223267781541702749773505122773307402989050444733446585344832018041380591068590520653205121213765357585762590719530650694890504604422002542364507327362108011165431598915442886133493610328740061087593046013856255987940509829513483068578157168655108265497200012616923593976642066140514136588840142387265718390060736469779548096842227239682845377984 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c116 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨131,4,false⟩],137), certifyBlock [c115] 321 116532789690449594280321830177776540355398042833555493806120066916775602067997895773150745383406175093463511557513182461227142235993951223673664006856739884167015439655429736891461017386999932362417157422998496196006441585295140127143603723345292453142579130401408578102911655226597117389370745271845081898502776564095918485040008360552161719757611920747933451296117326908700997668687347665873083579885451095940470326431238863047208329768518240220903990187713560537852952492568939141523444615692680326158077256832611083271129331451912720612212170321910027434474035654387536218843074687058058691718801642387764588447276591235895600138406356362534642357615017367276282920527222123362223305641762996676040179323684913655 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c117 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨137,10,false⟩],151), certifyBlock [] 442 3454568970152783408498424040373135003645021280766443651497547980388000988354670428255050160621866732127329356031042309281495262066825810359737702150260458772155154954283221736064601443650855803314594840583900939449196980493950981368250381584859870549877244760959169390153710644304611392688750448329682369023554124117908678351466949541484597391136888139841858768769868716209531741204712151317801303438158053069443128818289504336084565228661681826350062856904658063768382238043757409234266272046384530232785923480926727345146455285945770599359578915616450120759898546434017964139263584809326495246218303834461450093078205708277850490556757068896115592238785691692282993804269654721155188041521628460506282947770830631745836438858744063312658686847274313748642217138119649989472923534693489051672054482252618097796432608 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c118 : Evidence :=
  ⟨([⟨83,4,false⟩],163), certifyBlock [] 423 10098375526184722823578614137661555474835324092784536048776182754513257284522731510597585441898407341857111585668086073001505674001804158547276317866849752309880654502069050249825874156296115021815382957668187192607167599142411755859962957915433660476169500804690032408327423944511478052717131447878537681779565706635143422545035757187449474142822511367140469883424817721168077272142382072115144310895615979253135457720638575660027609375414739372487049768720934559035630206549078499511212055967980027084371821764339643112387567926898602168517158588337113232669023278853994289362086629284914806515119265963504035343789221304700685009899517209326119113610781568 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c119 : Evidence :=
  ⟨([⟨83,4,false⟩],151), certifyBlock [c118] 465 41588312306334364048719213982714172500121981491486175555830148254213009545998016281637474178064331296726117263419704802200133769130467734064449239959786092146959493407760576900721547735407537124670275478012402288160289447085891505741378356130433171207078323329134371662533913513014052526218958031758141294604514197870849876896010393780827038809918822251027796668514492032460798243976673258291340325812622243557719321445668462146223277964429078814106502519418730767280916813543562009050613908200327264001630719497772742798051011370308807671675253070514105712587548159469123967003904137961571673035272199842228276127647156405574200074097708178327249557166243213337371006000557495964155630577128613583265876500471056005190655125712371070569471838535608997267723832298441547987646415351 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c120 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨139,10,false⟩],149), certifyBlock [] 495 39576583487652136705177129842508992869497969556285545867963523387115905781509570999639288653131992229203211337026073335659447054290687882584075880385025344437933130355378970977872983933065649962765065245221825884820332813772273232996844718115211838492816619925608331424249390837143654776459450189997947539155605004412326948561944351896515527126378696129657799583929515128140354463144847154849818546391557587371877351550160487264526633822731446833036429480790323319821347342412053483477918697697383731530727087816533862001663238142704396472935794034169377026333894134385118100462094689767258609419098259838614543777614949980838010762323268617268702728583749920483997184305157683014857976260978565393788011162971886556124573093044077766719394594326276984628904713804504970990540440486747112797695225408190597204670756245359044905622785574726721403089762767289252251509263920850639835441894877535871207254714767317942055367029861715772128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c121 : Evidence :=
  ⟨([⟨83,4,false⟩],139), certifyBlock [c120,c119] 351 84527081908031436684106522514175480086049280426418225690322031313964726205354682747637716797733271659777250470086001174686467455309100267911195286773936795865222716263292863092228241545251329691871745288852398426068950707965915656405310787204934064001100266131168027760729973537636297101566286326066334073887018486093358295374234632350938152217128312429109603287383753826771848743487563267301825747924089299292275617089510446326682743011983051014232868958974639424978813214820404032338826774738111219902854485539062011440951030765222111360066345490376712272054972368906382446220709445006087397902087689798602998495884091763721207 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c122 : Evidence :=
  ⟨([⟨83,4,false⟩],131), certifyBlock [c114,c116,c117,c121] 501 2240594938668397930991475775180818519949011637595627524074267410863399876065070709185621628067739642750251151155011454754028223318505209022993204496563754523132708376778539216523421159156420466994703428152470493250104053010715108100528446731612323316444964229968383619148312127090319576877531000696459033886865548989442033302218110490061054891767012236868452497437713597186428185437856098350421751976458103441472576764171265492689389246377572918497998442382219799620328486735885668234873649216796522775686245941314256677866718621456473434738712340171679601368233674349985580262816504454172434636145202632296614863833693135251780949982543178870158847638218674637664458697258975355324554056992578974498411859745947897213909198880780673490760846861765676750992789319362553160389890056098994566403356329456297693915785803307739633577249266333372278257971892513748955320657402661532423766667874136724209810173995187613926930166053115525614869877172633408816151649829558141428925125725519910075897242524078034308400409074972037566719393686075676360354889446802237564911796381589698683561135297779484949003368685683795959 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c123 : Evidence :=
  ⟨([⟨83,4,false⟩],113), certifyBlock [c111,c113,c122] 482 98768074842130667700756948362424523315987301169975900743340676424130772812722124552168893918397348664830047815428750813686382856973192010944185427843921226838119892786808562752886441583361781291917011559976002876446873124694355694270628946853376719651220059041923447852450669633266491196688978781562788142244675477363272752299253097443738170784245817867116887548161461761642815145033477587020172347000867616321640608520099126096552879710830900624458441214192311009410072724528259820270103153586271526626106217238618730746996063915325518001604047429374043407037242657274305595775815980637552812935676651978288404830577592997725439134099743292896097713393622805665750702415233209359401927301348557770167210793091779330027772202433636883238818029414925883328241344295310670057344143881103992139266320751276325315548688945634175776893348131579385644780812153941072895444193389233569918197105889283013502644545168158647776590849450827915188389995055258696987099186123453605361242840950839374350395862572395304396708885578830181080920500776215511567619334039705844627512431626817822328849256369076733193525653318992163149574685184681463 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c124 : Evidence :=
  ⟨([⟨83,4,false⟩],107), certifyBlock [c102,c101,c100,c107,c106,c123] 500 3487404472334699450950248965057386723158003536728177609083365946203583101331128384536437312880402691652318252294477422812638731188608644621440377049809586724704588474982817413768684704327703218923135372120608429371798508152154288126493691372297340377413439851901081187760158254155088389483100216342618801355794149300472894992607855585659784159354688686247443752046454178544320911780728451854211169786573020349811409963456645401816766322615928834225413140219983815189920605641385178518267261578167781133345006350576134139576766942469908071197377803885379323604798451642042433308779285491692315024223785836194084636224258947426198907605048691128233501360836749438809842636469887753973410890515051522443026147096880035304704345065832377226242222835993232548491790166791128935975999641135904753340727684972287749505438953851786042876427915333221783724127810664921491805165731955206239612443631412765226293130984120399887873103896391379861748692020580620078735952181549554589757298591171628901315643809254991886734487544902366172211098869060097690853871473821691840302888113254822460575128596913463272462242126410420519641608017421893799848703439195432430249030349518778154604777955911468413136419249748717800341663871749702909749865899240437246967 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c125 : Evidence :=
  ⟨([⟨83,4,false⟩],103), certifyBlock [c92,c85,c91,c124] 424 39555817104873599089270226851746337465263991769868454932681028162465015030898218202375650563991098119801669931305712314944359735222526865252593996310363027018919053941489856277687179444344352639232686685102516542341705242889832702813210689949471501380575657464777228224385351642990707422830869811239603697397470999590483415617095356315611647766673386101908821443171941047145679751426701276187388681600572806897431022409445763997134166904954333781035756350431558803521539790704578000839588861185327753475389448506051487093582654174569956904167673000270395612985130789302824107592084029762019862639225058653917432906382753557152407812802257069391124606412663382735130301078488411920884059023413777752371897620691711982952028978116752424628401507275064645207356811072408609078659360176839729961395465759531041710371752669131476433109385398460589594401874651481909534961267875225014365060590315104904622013335210078780855320632186420424541318524589915381615775338171472939539370500645777349810465104973401692708120852828836355840345537144626181685132943831983637094281394145931293790763598012429035511 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private def c126 : Evidence :=
  ⟨([⟨83,4,false⟩,⟨97,10,false⟩],101), certifyBlock [c27,c42,c41,c40,c31,c39] 316 376357191195615040797767627870006834789226036655130757598300592784096638873669268264197869573351889336826767489619507443098986900122547620905503153168005645340875193214501394106037278710066040726071046099150106784303594749554670595886869315200090451302985367584451607265604431756776787487703842893893522910489865041752984900351248205858814045544859128390442229021538263567264558627201281183263966940252170581728841916947740556000234766133565254312636432279003372434822713038995835369672560222072340205492298763864110556551770193681025824511851744445286727290614775894824594793656784996771004689280911853575498848878153935466387618394088838480222314106517652334765133268462515322668265703763594415739989793230175905074234418526508748880677616364465556823408942192861649208895879025794736827098436555068242351625324453941609134506108075403845431524787045978268806591775266174605701165324827345286953990855749755941976014899015085171536005606194699768876307300016314403136101574273577642907846138693116236689847181903059653688465487335787518507052401652431543192875617726000316603848423084731160578432921457940650151013866687244914791476215 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨83,4,false⟩] 89 :=
  certifyBlock [c1,c0,c26,c126,c43,c53,c125] 418 373877939566487096307852911144070973432010941226287784287743154270340917950829392449645520132958171033515058546819449887198049636666835034455047257064075714704140631461900735232694419975723769665562682626757157365374560510732137282654046502452831763342825349161378944857187610714923213483945654114673209270937240071257950055263121343816384941830203397809611610296924671880215090045660676172772689496435982109905004308641531666492243986378962024872478204591038563002375288771180285497405950110740155865065315249602620542983078766615984901784441974801423114932738103558685912491096701956104104488351126283004914193042997633268881285628334850575747323090647623439455025609820520587191328156680601772428765006937385004367663145883840285894491538931888300346640139570555206185282147516389934373458661531347664111242937320644711151756172475953599377713227631977314601362735200895335738121075096131061266880495951244309790734130062921538153160457015931445542886004036273909260969559250556647165917007171048829397198796737052927927872959269695533150610990960557956705305849347228429125393054992608011863946705501685836329061529087507439476626362643422999569497814953941942807952742205081709988676925163152080527841785338765473128304126579254127433806110674879222536484254984477096303757019249092354563877763600966033020133133632165372782087498399592577041567556385445302294650539152656227945762494853931167764314672185188186787447884088729679532461406774315998504742391 (by decide +kernel)

end SixPrimeCofactor83

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro m odd card lb pd a b _ _ e n3 _ _ _ _ _ _ _ _ _ _ _ _ eq
  have av : ∀ q, SixPrimeCofactor83.Forbidden q → ¬ q ∣ ArithmeticFunction.sigma 1 (m^2) := by
    intro q hq
    rcases hq with h | ⟨qp, gt, test⟩
    · exact h.symm ▸ n3
    · exact e q qp gt test
  by_cases hit : 79 ∣ m
  · exact SixPrimeCofactor83.initial (p := 79) (len := 1) odd card (by norm_num)
      (by decide) hit lb a b av eq (by decide +kernel) SixPrimeCofactor83.checked79
  have lb83 : ∀ p : ℕ, p.Prime → p ∣ m → 83 ≤ p := by
    intro p hp pd
    have lo := lb p hp pd
    by_contra! lt
    have hi : p ≤ 82 := by omega
    interval_cases p
    · exact hit pd
    all_goals revert hp; decide
  obtain ⟨q, qp, qd, ql⟩ := pd
  have le := lb83 q qp qd
  have hq : q = 83 := by omega
  subst q
  exact SixPrimeCofactor83.initial (p := 83) (len := 2) odd card (by norm_num)
    (by decide) qd lb83 a b av eq (by decide +kernel) SixPrimeCofactor83.checked
