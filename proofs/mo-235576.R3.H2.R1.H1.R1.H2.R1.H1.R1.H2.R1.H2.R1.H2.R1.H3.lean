import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Five prime factors in the cofactor, least prime 41.

* Original question, part 1: https://mathoverflow.net/questions/235576
  (formalized by @mgv27, R3 by @bigdegenenergy).
* The cofactor equation and congruence conditions come from the reductions,
  with the final split by @jacobtop-tcg:
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean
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




namespace FivePrimeCofactor41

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
private theorem pr89 : Nat.Prime 89 := by norm_num
private theorem pr101 : Nat.Prime 101 := by norm_num
private theorem pr103 : Nat.Prime 103 := by norm_num
private theorem pr113 : Nat.Prime 113 := by norm_num
private theorem pr127 : Nat.Prime 127 := by norm_num
private theorem pr139 : Nat.Prime 139 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr163 : Nat.Prime 163 := by norm_num
private theorem pr199 : Nat.Prime 199 := by norm_num
private theorem pr211 : Nat.Prime 211 := by norm_num
private theorem pr223 : Nat.Prime 223 := by norm_num
private theorem pr271 : Nat.Prime 271 := by norm_num
private theorem pr281 : Nat.Prime 281 := by norm_num
private theorem pr307 : Nat.Prime 307 := by norm_num
private theorem pr331 : Nat.Prime 331 := by norm_num
private theorem pr379 : Nat.Prime 379 := by norm_num
private theorem pr439 : Nat.Prime 439 := by norm_num
private theorem pr487 : Nat.Prime 487 := by norm_num
private theorem pr499 : Nat.Prime 499 := by norm_num
private theorem pr523 : Nat.Prime 523 := by norm_num
private theorem pr547 : Nat.Prime 547 := by norm_num
private theorem pr571 : Nat.Prime 571 := by norm_num
private theorem pr619 : Nat.Prime 619 := by norm_num
private theorem pr631 : Nat.Prime 631 := by norm_num
private theorem pr643 : Nat.Prime 643 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr727 : Nat.Prime 727 := by norm_num
private theorem pr739 : Nat.Prime 739 := by norm_num
private theorem pr811 : Nat.Prime 811 := by norm_num
private theorem pr883 : Nat.Prime 883 := by norm_num
private theorem pr907 : Nat.Prime 907 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr1051 : Nat.Prime 1051 := by norm_num
private theorem pr1087 : Nat.Prime 1087 := by norm_num
private theorem pr1291 : Nat.Prime 1291 := by norm_num
private theorem pr1471 : Nat.Prime 1471 := by norm_num
private theorem pr1483 : Nat.Prime 1483 := by norm_num
private theorem pr1531 : Nat.Prime 1531 := by norm_num
private theorem pr1543 : Nat.Prime 1543 := by norm_num
private theorem pr1579 : Nat.Prime 1579 := by norm_num
private theorem pr1627 : Nat.Prime 1627 := by norm_num
private theorem pr1699 : Nat.Prime 1699 := by norm_num
private theorem pr1723 : Nat.Prime 1723 := by norm_num
private theorem pr1747 : Nat.Prime 1747 := by norm_num
private theorem pr2083 : Nat.Prime 2083 := by norm_num
private theorem pr2179 : Nat.Prime 2179 := by norm_num
private theorem pr2371 : Nat.Prime 2371 := by norm_num
private theorem pr2659 : Nat.Prime 2659 := by norm_num
private theorem pr3847 : Nat.Prime 3847 := by norm_num
private theorem pr3931 : Nat.Prime 3931 := by norm_num
private theorem pr4051 : Nat.Prime 4051 := by norm_num
private theorem pr4231 : Nat.Prime 4231 := by norm_num
private theorem pr4987 : Nat.Prime 4987 := by norm_num
private theorem pr5023 : Nat.Prime 5023 := by norm_num
private theorem pr5479 : Nat.Prime 5479 := by norm_num
private theorem pr5503 : Nat.Prime 5503 := by norm_num
private theorem pr5647 : Nat.Prime 5647 := by norm_num
private theorem pr6079 : Nat.Prime 6079 := by norm_num
private theorem pr6967 : Nat.Prime 6967 := by norm_num
private theorem pr7219 : Nat.Prime 7219 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr8971 : Nat.Prime 8971 := by norm_num
private theorem pr9631 : Nat.Prime 9631 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr12583 : Nat.Prime 12583 := by norm_num
private theorem pr12967 : Nat.Prime 12967 := by norm_num
private theorem pr14071 : Nat.Prime 14071 := by norm_num
private theorem pr17911 : Nat.Prime 17911 := by norm_num
private theorem pr26839 : Nat.Prime 26839 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr48907 : Nat.Prime 48907 := by norm_num
private theorem pr56431 : Nat.Prime 56431 := by norm_num
private theorem pr56911 : Nat.Prime 56911 := by norm_num
private theorem pr57787 : Nat.Prime 57787 := by norm_num
private theorem pr62047 : Nat.Prime 62047 := by norm_num
private theorem pr62081 : Nat.Prime 62081 := by norm_num
private theorem pr63113 : Nat.Prime 63113 := by norm_num
private theorem pr77023 : Nat.Prime 77023 := by norm_num
private theorem pr79531 : Nat.Prime 79531 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr110969 : Nat.Prime 110969 := certify 6 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr1123 : Nat.Prime 1123 := by norm_num
private theorem pr114547 : Nat.Prime 114547 := certify 5 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨1123,pr1123⟩] (by decide +kernel)
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr125539 : Nat.Prime 125539 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr142591 : Nat.Prime 142591 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr1669 : Nat.Prime 1669 := by norm_num
private theorem pr150211 : Nat.Prime 150211 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨1669,pr1669⟩] (by decide +kernel)
private theorem pr25841 : Nat.Prime 25841 := by norm_num
private theorem pr155047 : Nat.Prime 155047 := certify 5 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨25841,pr25841⟩] (by decide +kernel)
private theorem pr479 : Nat.Prime 479 := by norm_num
private theorem pr158071 : Nat.Prime 158071 := certify 6 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨479,pr479⟩] (by decide +kernel)
private theorem pr7919 : Nat.Prime 7919 := by norm_num
private theorem pr237571 : Nat.Prime 237571 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7919,pr7919⟩] (by decide +kernel)
private theorem pr233 : Nat.Prime 233 := by norm_num
private theorem pr261427 : Nat.Prime 261427 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨17,pr17⟩,⟨233,pr233⟩] (by decide +kernel)
private theorem pr10313 : Nat.Prime 10313 := by norm_num
private theorem pr309391 : Nat.Prime 309391 := certify 11 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨10313,pr10313⟩] (by decide +kernel)
private theorem pr1021 : Nat.Prime 1021 := by norm_num
private theorem pr349183 : Nat.Prime 349183 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨1021,pr1021⟩] (by decide +kernel)
private theorem pr1069 : Nat.Prime 1069 := by norm_num
private theorem pr352771 : Nat.Prime 352771 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨1069,pr1069⟩] (by decide +kernel)
private theorem pr11813 : Nat.Prime 11813 := by norm_num
private theorem pr354391 : Nat.Prime 354391 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11813,pr11813⟩] (by decide +kernel)
private theorem pr376891 : Nat.Prime 376891 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨739,pr739⟩] (by decide +kernel)
private theorem pr157 : Nat.Prime 157 := by norm_num
private theorem pr419 : Nat.Prime 419 := by norm_num
private theorem pr394699 : Nat.Prime 394699 := certify 2 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨157,pr157⟩,⟨419,pr419⟩] (by decide +kernel)
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr359 : Nat.Prime 359 := by norm_num
private theorem pr398491 : Nat.Prime 398491 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨37,pr37⟩,⟨359,pr359⟩] (by decide +kernel)
private theorem pr677 : Nat.Prime 677 := by norm_num
private theorem pr459007 : Nat.Prime 459007 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨113,pr113⟩,⟨677,pr677⟩] (by decide +kernel)
private theorem pr701 : Nat.Prime 701 := by norm_num
private theorem pr492103 : Nat.Prime 492103 := certify 23 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨701,pr701⟩] (by decide +kernel)
private theorem pr263 : Nat.Prime 263 := by norm_num
private theorem pr569659 : Nat.Prime 569659 := certify 2 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨19,pr19⟩,⟨263,pr263⟩] (by decide +kernel)
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr579883 : Nat.Prime 579883 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨127,pr127⟩,⟨761,pr761⟩] (by decide +kernel)
private theorem pr773 : Nat.Prime 773 := by norm_num
private theorem pr598303 : Nat.Prime 598303 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨773,pr773⟩] (by decide +kernel)
private theorem pr857 : Nat.Prime 857 := by norm_num
private theorem pr735307 : Nat.Prime 735307 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨857,pr857⟩] (by decide +kernel)
private theorem pr8467 : Nat.Prime 8467 := by norm_num
private theorem pr762031 : Nat.Prime 762031 := certify 7 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨8467,pr8467⟩] (by decide +kernel)
private theorem pr887 : Nat.Prime 887 := by norm_num
private theorem pr803623 : Nat.Prime 803623 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨151,pr151⟩,⟨887,pr887⟩] (by decide +kernel)
private theorem pr817123 : Nat.Prime 817123 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨8011,pr8011⟩] (by decide +kernel)
private theorem pr1097 : Nat.Prime 1097 := by norm_num
private theorem pr1204507 : Nat.Prime 1204507 := certify 5 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨61,pr61⟩,⟨1097,pr1097⟩] (by decide +kernel)
private theorem pr197 : Nat.Prime 197 := by norm_num
private theorem pr1181 : Nat.Prime 1181 := by norm_num
private theorem pr1395943 : Nat.Prime 1395943 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨197,pr197⟩,⟨1181,pr1181⟩] (by decide +kernel)
private theorem pr1193 : Nat.Prime 1193 := by norm_num
private theorem pr1424443 : Nat.Prime 1424443 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨199,pr199⟩,⟨1193,pr1193⟩] (by decide +kernel)
private theorem pr1217 : Nat.Prime 1217 := by norm_num
private theorem pr1482307 : Nat.Prime 1482307 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨29,pr29⟩,⟨1217,pr1217⟩] (by decide +kernel)
private theorem pr1487539 : Nat.Prime 1487539 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨163,pr163⟩] (by decide +kernel)
private theorem pr191 : Nat.Prime 191 := by norm_num
private theorem pr463 : Nat.Prime 463 := by norm_num
private theorem pr1768661 : Nat.Prime 1768661 := certify 2 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨191,pr191⟩,⟨463,pr463⟩] (by decide +kernel)
private theorem pr229 : Nat.Prime 229 := by norm_num
private theorem pr1373 : Nat.Prime 1373 := by norm_num
private theorem pr1886503 : Nat.Prime 1886503 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨229,pr229⟩,⟨1373,pr1373⟩] (by decide +kernel)
private theorem pr593 : Nat.Prime 593 := by norm_num
private theorem pr2188171 : Nat.Prime 2188171 := certify 2 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨41,pr41⟩,⟨593,pr593⟩] (by decide +kernel)
private theorem pr2707 : Nat.Prime 2707 := by norm_num
private theorem pr2257639 : Nat.Prime 2257639 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨139,pr139⟩,⟨2707,pr2707⟩] (by decide +kernel)
private theorem pr557 : Nat.Prime 557 := by norm_num
private theorem pr2389531 : Nat.Prime 2389531 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨557,pr557⟩] (by decide +kernel)
private theorem pr1709 : Nat.Prime 1709 := by norm_num
private theorem pr2922391 : Nat.Prime 2922391 := certify 17 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨1709,pr1709⟩] (by decide +kernel)
private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr1973 : Nat.Prime 1973 := by norm_num
private theorem pr3894703 : Nat.Prime 3894703 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨47,pr47⟩,⟨1973,pr1973⟩] (by decide +kernel)
private theorem pr71 : Nat.Prime 71 := by norm_num
private theorem pr2129 : Nat.Prime 2129 := by norm_num
private theorem pr4534771 : Nat.Prime 4534771 := certify 13 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨71,pr71⟩,⟨2129,pr2129⟩] (by decide +kernel)
private theorem pr3877 : Nat.Prime 3877 := by norm_num
private theorem pr4629139 : Nat.Prime 4629139 := certify 2 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨199,pr199⟩,⟨3877,pr3877⟩] (by decide +kernel)
private theorem pr373 : Nat.Prime 373 := by norm_num
private theorem pr4715467 : Nat.Prime 4715467 := certify 2 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨43,pr43⟩,⟨373,pr373⟩] (by decide +kernel)
private theorem pr2273 : Nat.Prime 2273 := by norm_num
private theorem pr5168803 : Nat.Prime 5168803 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨379,pr379⟩,⟨2273,pr2273⟩] (by decide +kernel)
private theorem pr2309 : Nat.Prime 2309 := by norm_num
private theorem pr5333791 : Nat.Prime 5333791 := certify 12 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨2309,pr2309⟩] (by decide +kernel)
private theorem pr5701807 : Nat.Prime 5701807 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨29,pr29⟩,⟨331,pr331⟩] (by decide +kernel)
private theorem pr5813611 : Nat.Prime 5813611 := certify 2 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨79,pr79⟩,⟨223,pr223⟩] (by decide +kernel)
private theorem pr227 : Nat.Prime 227 := by norm_num
private theorem pr4423 : Nat.Prime 4423 := by norm_num
private theorem pr6024127 : Nat.Prime 6024127 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨227,pr227⟩,⟨4423,pr4423⟩] (by decide +kernel)
private theorem pr241 : Nat.Prime 241 := by norm_num
private theorem pr6456391 : Nat.Prime 6456391 := certify 13 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨47,pr47⟩,⟨241,pr241⟩] (by decide +kernel)
private theorem pr2729 : Nat.Prime 2729 := by norm_num
private theorem pr7450171 : Nat.Prime 7450171 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨2729,pr2729⟩] (by decide +kernel)
private theorem pr2789 : Nat.Prime 2789 := by norm_num
private theorem pr7781311 : Nat.Prime 7781311 := certify 21 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨31,pr31⟩,⟨2789,pr2789⟩] (by decide +kernel)
private theorem pr2957 : Nat.Prime 2957 := by norm_num
private theorem pr8746807 : Nat.Prime 8746807 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨29,pr29⟩,⟨2957,pr2957⟩] (by decide +kernel)
private theorem pr2969 : Nat.Prime 2969 := by norm_num
private theorem pr8817931 : Nat.Prime 8817931 := certify 13 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨2969,pr2969⟩] (by decide +kernel)
private theorem pr3041 : Nat.Prime 3041 := by norm_num
private theorem pr9250723 : Nat.Prime 9250723 := certify 11 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨3041,pr3041⟩] (by decide +kernel)
private theorem pr3137 : Nat.Prime 3137 := by norm_num
private theorem pr9843907 : Nat.Prime 9843907 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨523,pr523⟩,⟨3137,pr3137⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr179 : Nat.Prime 179 := by norm_num
private theorem pr3221 : Nat.Prime 3221 := by norm_num
private theorem pr10378063 : Nat.Prime 10378063 := certify 11 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨179,pr179⟩,⟨3221,pr3221⟩] (by decide +kernel)
private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr3449 : Nat.Prime 3449 := by norm_num
private theorem pr11899051 : Nat.Prime 11899051 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨23,pr23⟩,⟨3449,pr3449⟩] (by decide +kernel)
private theorem pr3557 : Nat.Prime 3557 := by norm_num
private theorem pr12655807 : Nat.Prime 12655807 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨593,pr593⟩,⟨3557,pr3557⟩] (by decide +kernel)
private theorem pr647 : Nat.Prime 647 := by norm_num
private theorem pr3881 : Nat.Prime 3881 := by norm_num
private theorem pr15066043 : Nat.Prime 15066043 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨647,pr647⟩,⟨3881,pr3881⟩] (by decide +kernel)
private theorem pr3989 : Nat.Prime 3989 := by norm_num
private theorem pr15916111 : Nat.Prime 15916111 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨3989,pr3989⟩] (by decide +kernel)
private theorem pr4157 : Nat.Prime 4157 := by norm_num
private theorem pr17284807 : Nat.Prime 17284807 := certify 10 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨4157,pr4157⟩] (by decide +kernel)
private theorem pr4217 : Nat.Prime 4217 := by norm_num
private theorem pr17787307 : Nat.Prime 17787307 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨37,pr37⟩,⟨4217,pr4217⟩] (by decide +kernel)
private theorem pr4409 : Nat.Prime 4409 := by norm_num
private theorem pr19443691 : Nat.Prime 19443691 := certify 11 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨4409,pr4409⟩] (by decide +kernel)
private theorem pr67271 : Nat.Prime 67271 := by norm_num
private theorem pr22199431 : Nat.Prime 22199431 := certify 7 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨67271,pr67271⟩] (by decide +kernel)
private theorem pr787 : Nat.Prime 787 := by norm_num
private theorem pr4721 : Nat.Prime 4721 := by norm_num
private theorem pr22292563 : Nat.Prime 22292563 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨787,pr787⟩,⟨4721,pr4721⟩] (by decide +kernel)
private theorem pr4733 : Nat.Prime 4733 := by norm_num
private theorem pr22406023 : Nat.Prime 22406023 := certify 5 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨263,pr263⟩,⟨4733,pr4733⟩] (by decide +kernel)
private theorem pr4877 : Nat.Prime 4877 := by norm_num
private theorem pr23790007 : Nat.Prime 23790007 := certify 5 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨271,pr271⟩,⟨4877,pr4877⟩] (by decide +kernel)
private theorem pr4889 : Nat.Prime 4889 := by norm_num
private theorem pr23907211 : Nat.Prime 23907211 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨163,pr163⟩,⟨4889,pr4889⟩] (by decide +kernel)
private theorem pr829 : Nat.Prime 829 := by norm_num
private theorem pr4973 : Nat.Prime 4973 := by norm_num
private theorem pr24735703 : Nat.Prime 24735703 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨829,pr829⟩,⟨4973,pr4973⟩] (by decide +kernel)
private theorem pr131 : Nat.Prime 131 := by norm_num
private theorem pr5501 : Nat.Prime 5501 := by norm_num
private theorem pr30266503 : Nat.Prime 30266503 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨131,pr131⟩,⟨5501,pr5501⟩] (by decide +kernel)
private theorem pr6173 : Nat.Prime 6173 := by norm_num
private theorem pr38112103 : Nat.Prime 38112103 := certify 5 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨6173,pr6173⟩] (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 := by norm_num
private theorem pr39449441 : Nat.Prime 39449441 := certify 7 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨79,pr79⟩,⟨3121,pr3121⟩] (by decide +kernel)
private theorem pr6389 : Nat.Prime 6389 := by norm_num
private theorem pr40825711 : Nat.Prime 40825711 := certify 11 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨71,pr71⟩,⟨6389,pr6389⟩] (by decide +kernel)
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr6569 : Nat.Prime 6569 := by norm_num
private theorem pr43158331 : Nat.Prime 43158331 := certify 13 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨73,pr73⟩,⟨6569,pr6569⟩] (by decide +kernel)
private theorem pr1109 : Nat.Prime 1109 := by norm_num
private theorem pr6653 : Nat.Prime 6653 := by norm_num
private theorem pr44269063 : Nat.Prime 44269063 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨1109,pr1109⟩,⟨6653,pr6653⟩] (by decide +kernel)
private theorem pr6761 : Nat.Prime 6761 := by norm_num
private theorem pr45717883 : Nat.Prime 45717883 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨23,pr23⟩,⟨6761,pr6761⟩] (by decide +kernel)
private theorem pr6833 : Nat.Prime 6833 := by norm_num
private theorem pr46696723 : Nat.Prime 46696723 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨67,pr67⟩,⟨6833,pr6833⟩] (by decide +kernel)
private theorem pr1153 : Nat.Prime 1153 := by norm_num
private theorem pr6917 : Nat.Prime 6917 := by norm_num
private theorem pr47851807 : Nat.Prime 47851807 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨1153,pr1153⟩,⟨6917,pr6917⟩] (by decide +kernel)
private theorem pr167 : Nat.Prime 167 := by norm_num
private theorem pr7013 : Nat.Prime 7013 := by norm_num
private theorem pr49189183 : Nat.Prime 49189183 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨167,pr167⟩,⟨7013,pr7013⟩] (by decide +kernel)
private theorem pr7229 : Nat.Prime 7229 := by norm_num
private theorem pr52265671 : Nat.Prime 52265671 := certify 6 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨241,pr241⟩,⟨7229,pr7229⟩] (by decide +kernel)
private theorem pr7253 : Nat.Prime 7253 := by norm_num
private theorem pr52613263 : Nat.Prime 52613263 := certify 5 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨31,pr31⟩,⟨7253,pr7253⟩] (by decide +kernel)
private theorem pr7901 : Nat.Prime 7901 := by norm_num
private theorem pr62433703 : Nat.Prime 62433703 := certify 13 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨439,pr439⟩,⟨7901,pr7901⟩] (by decide +kernel)
private theorem pr8093 : Nat.Prime 8093 := by norm_num
private theorem pr65504743 : Nat.Prime 65504743 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨71,pr71⟩,⟨8093,pr8093⟩] (by decide +kernel)
private theorem pr8237 : Nat.Prime 8237 := by norm_num
private theorem pr67856407 : Nat.Prime 67856407 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨1373,pr1373⟩,⟨8237,pr8237⟩] (by decide +kernel)
private theorem pr109 : Nat.Prime 109 := by norm_num
private theorem pr8501 : Nat.Prime 8501 := by norm_num
private theorem pr72275503 : Nat.Prime 72275503 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨109,pr109⟩,⟨8501,pr8501⟩] (by decide +kernel)
private theorem pr8669 : Nat.Prime 8669 := by norm_num
private theorem pr75160231 : Nat.Prime 75160231 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨17,pr17⟩,⟨8669,pr8669⟩] (by decide +kernel)
private theorem pr1447 : Nat.Prime 1447 := by norm_num
private theorem pr8681 : Nat.Prime 8681 := by norm_num
private theorem pr75368443 : Nat.Prime 75368443 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨1447,pr1447⟩,⟨8681,pr8681⟩] (by decide +kernel)
private theorem pr8741 : Nat.Prime 8741 := by norm_num
private theorem pr76413823 : Nat.Prime 76413823 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨31,pr31⟩,⟨47,pr47⟩,⟨8741,pr8741⟩] (by decide +kernel)
private theorem pr1459 : Nat.Prime 1459 := by norm_num
private theorem pr8753 : Nat.Prime 8753 := by norm_num
private theorem pr76623763 : Nat.Prime 76623763 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨1459,pr1459⟩,⟨8753,pr8753⟩] (by decide +kernel)
private theorem pr53 : Nat.Prime 53 := by norm_num
private theorem pr3852677 : Nat.Prime 3852677 := certify 3 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨17,pr17⟩,⟨53,pr53⟩,⟨1069,pr1069⟩] (by decide +kernel)
private theorem pr77053541 : Nat.Prime 77053541 := certify 2 27 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨3852677,pr3852677⟩] (by decide +kernel)
private theorem pr9521 : Nat.Prime 9521 := by norm_num
private theorem pr90658963 : Nat.Prime 90658963 := certify 13 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨23,pr23⟩,⟨23,pr23⟩,⟨9521,pr9521⟩] (by decide +kernel)
private theorem pr9533 : Nat.Prime 9533 := by norm_num
private theorem pr90887623 : Nat.Prime 90887623 := certify 5 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨227,pr227⟩,⟨9533,pr9533⟩] (by decide +kernel)
private theorem pr9689 : Nat.Prime 9689 := by norm_num
private theorem pr93886411 : Nat.Prime 93886411 := certify 3 27 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨19,pr19⟩,⟨9689,pr9689⟩] (by decide +kernel)
private theorem pr1195723 : Nat.Prime 1195723 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr251101831 : Nat.Prime 251101831 := certify 6 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨1195723,pr1195723⟩] (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := by norm_num
private theorem pr262209281 : Nat.Prime 262209281 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨127,pr127⟩,⟨1613,pr1613⟩] (by decide +kernel)
private theorem pr2113 : Nat.Prime 2113 := by norm_num
private theorem pr347715281 : Nat.Prime 347715281 := certify 3 29 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨17,pr17⟩,⟨2113,pr2113⟩] (by decide +kernel)
private theorem pr743 : Nat.Prime 743 := by norm_num
private theorem pr126311 : Nat.Prime 126311 := certify 23 17 [⟨2,pr2⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨743,pr743⟩] (by decide +kernel)
private theorem pr875335231 : Nat.Prime 875335231 := certify 7 30 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨126311,pr126311⟩] (by decide +kernel)
private theorem pr467 : Nat.Prime 467 := by norm_num
private theorem pr43052731 : Nat.Prime 43052731 := certify 2 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨439,pr439⟩,⟨467,pr467⟩] (by decide +kernel)
private theorem pr1205476469 : Nat.Prime 1205476469 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨43052731,pr43052731⟩] (by decide +kernel)
private theorem pr149 : Nat.Prime 149 := by norm_num
private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr1394714501 : Nat.Prime 1394714501 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨97,pr97⟩,⟨149,pr149⟩,⟨193,pr193⟩] (by decide +kernel)
private theorem pr8111 : Nat.Prime 8111 := by norm_num
private theorem pr4499415031 : Nat.Prime 4499415031 := certify 3 33 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨41,pr41⟩,⟨41,pr41⟩,⟨8111,pr8111⟩] (by decide +kernel)
private theorem pr277 : Nat.Prime 277 := by norm_num
private theorem pr7673 : Nat.Prime 7673 := by norm_num
private theorem pr5908670381 : Nat.Prime 5908670381 := certify 2 33 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨139,pr139⟩,⟨277,pr277⟩,⟨7673,pr7673⟩] (by decide +kernel)
private theorem pr337 : Nat.Prime 337 := by norm_num
private theorem pr12936304421 : Nat.Prime 12936304421 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨41,pr41⟩,⟨277,pr277⟩,⟨337,pr337⟩] (by decide +kernel)
private theorem pr137 : Nat.Prime 137 := by norm_num
private theorem pr223037 : Nat.Prime 223037 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨37,pr37⟩,⟨137,pr137⟩] (by decide +kernel)
private theorem pr17396887 : Nat.Prime 17396887 := certify 6 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨223037,pr223037⟩] (by decide +kernel)
private theorem pr15100497917 : Nat.Prime 15100497917 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨17396887,pr17396887⟩] (by decide +kernel)
private theorem pr13913 : Nat.Prime 13913 := by norm_num
private theorem pr19408913261 : Nat.Prime 19408913261 := certify 2 35 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨17,pr17⟩,⟨373,pr373⟩,⟨13913,pr13913⟩] (by decide +kernel)
private theorem pr502628805631 : Nat.Prime 502628805631 := certify 3 39 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨89,pr89⟩,⟨373,pr373⟩,⟨8011,pr8011⟩] (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

set_option maxHeartbeats 2000000 in
private def banned : List {q : ℕ // Forbidden q} :=
  [⟨1723, forbid 11 pr1723 (by decide +kernel)⟩,
   ⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨39449441, forbid 26 pr39449441 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨281, forbid 9 pr281 (by decide +kernel)⟩,
   ⟨487, forbid 9 pr487 (by decide +kernel)⟩,
   ⟨3, Or.inl rfl⟩,
   ⟨4499415031, forbid 33 pr4499415031 (by decide +kernel)⟩,
   ⟨5479, forbid 13 pr5479 (by decide +kernel)⟩,
   ⟨347715281, forbid 29 pr347715281 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨307, forbid 9 pr307 (by decide +kernel)⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨11899051, forbid 24 pr11899051 (by decide +kernel)⟩,
   ⟨619, forbid 10 pr619 (by decide +kernel)⟩,
   ⟨163, forbid 8 pr163 (by decide +kernel)⟩,
   ⟨114547, forbid 17 pr114547 (by decide +kernel)⟩,
   ⟨12655807, forbid 24 pr12655807 (by decide +kernel)⟩,
   ⟨1543, forbid 11 pr1543 (by decide +kernel)⟩,
   ⟨439, forbid 9 pr439 (by decide +kernel)⟩,
   ⟨1579, forbid 11 pr1579 (by decide +kernel)⟩,
   ⟨394699, forbid 19 pr394699 (by decide +kernel)⟩,
   ⟨15066043, forbid 24 pr15066043 (by decide +kernel)⟩,
   ⟨67, forbid 7 pr67 (by decide +kernel)⟩,
   ⟨15916111, forbid 24 pr15916111 (by decide +kernel)⟩,
   ⟨17284807, forbid 25 pr17284807 (by decide +kernel)⟩,
   ⟨17787307, forbid 25 pr17787307 (by decide +kernel)⟩,
   ⟨199, forbid 8 pr199 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨631, forbid 10 pr631 (by decide +kernel)⟩,
   ⟨1487539, forbid 21 pr1487539 (by decide +kernel)⟩,
   ⟨19443691, forbid 25 pr19443691 (by decide +kernel)⟩,
   ⟨2179, forbid 12 pr2179 (by decide +kernel)⟩,
   ⟨7219, forbid 13 pr7219 (by decide +kernel)⟩,
   ⟨691, forbid 10 pr691 (by decide +kernel)⟩,
   ⟨354391, forbid 19 pr354391 (by decide +kernel)⟩,
   ⟨127, forbid 7 pr127 (by decide +kernel)⟩,
   ⟨103, forbid 7 pr103 (by decide +kernel)⟩,
   ⟨22292563, forbid 25 pr22292563 (by decide +kernel)⟩,
   ⟨22406023, forbid 25 pr22406023 (by decide +kernel)⟩,
   ⟨5647, forbid 13 pr5647 (by decide +kernel)⟩,
   ⟨1291, forbid 11 pr1291 (by decide +kernel)⟩,
   ⟨23790007, forbid 25 pr23790007 (by decide +kernel)⟩,
   ⟨23907211, forbid 25 pr23907211 (by decide +kernel)⟩,
   ⟨907, forbid 10 pr907 (by decide +kernel)⟩,
   ⟨1627, forbid 11 pr1627 (by decide +kernel)⟩,
   ⟨24735703, forbid 25 pr24735703 (by decide +kernel)⟩,
   ⟨155047, forbid 18 pr155047 (by decide +kernel)⟩,
   ⟨1747, forbid 11 pr1747 (by decide +kernel)⟩,
   ⟨2188171, forbid 22 pr2188171 (by decide +kernel)⟩,
   ⟨398491, forbid 19 pr398491 (by decide +kernel)⟩,
   ⟨2257639, forbid 22 pr2257639 (by decide +kernel)⟩,
   ⟨1531, forbid 11 pr1531 (by decide +kernel)⟩,
   ⟨30266503, forbid 25 pr30266503 (by decide +kernel)⟩,
   ⟨2389531, forbid 22 pr2389531 (by decide +kernel)⟩,
   ⟨739, forbid 10 pr739 (by decide +kernel)⟩,
   ⟨2371, forbid 12 pr2371 (by decide +kernel)⟩,
   ⟨12967, forbid 14 pr12967 (by decide +kernel)⟩,
   ⟨139, forbid 8 pr139 (by decide +kernel)⟩,
   ⟨3847, forbid 12 pr3847 (by decide +kernel)⟩,
   ⟨523, forbid 10 pr523 (by decide +kernel)⟩,
   ⟨883, forbid 10 pr883 (by decide +kernel)⟩,
   ⟨223, forbid 8 pr223 (by decide +kernel)⟩,
   ⟨803623, forbid 20 pr803623 (by decide +kernel)⟩,
   ⟨49189183, forbid 26 pr49189183 (by decide +kernel)⟩,
   ⟨38112103, forbid 26 pr38112103 (by decide +kernel)⟩,
   ⟨2659, forbid 12 pr2659 (by decide +kernel)⟩,
   ⟨1087, forbid 11 pr1087 (by decide +kernel)⟩,
   ⟨331, forbid 9 pr331 (by decide +kernel)⟩,
   ⟨45717883, forbid 26 pr45717883 (by decide +kernel)⟩,
   ⟨44269063, forbid 26 pr44269063 (by decide +kernel)⟩,
   ⟨40825711, forbid 26 pr40825711 (by decide +kernel)⟩,
   ⟨43158331, forbid 26 pr43158331 (by decide +kernel)⟩,
   ⟨271, forbid 9 pr271 (by decide +kernel)⟩,
   ⟨46696723, forbid 26 pr46696723 (by decide +kernel)⟩,
   ⟨47851807, forbid 26 pr47851807 (by decide +kernel)⟩,
   ⟨211, forbid 8 pr211 (by decide +kernel)⟩,
   ⟨1471, forbid 11 pr1471 (by decide +kernel)⟩,
   ⟨52265671, forbid 26 pr52265671 (by decide +kernel)⟩,
   ⟨52613263, forbid 26 pr52613263 (by decide +kernel)⟩,
   ⟨6967, forbid 13 pr6967 (by decide +kernel)⟩,
   ⟨569659, forbid 20 pr569659 (by decide +kernel)⟩,
   ⟨151, forbid 8 pr151 (by decide +kernel)⟩,
   ⟨110969, forbid 17 pr110969 (by decide +kernel)⟩,
   ⟨62047, forbid 16 pr62047 (by decide +kernel)⟩,
   ⟨4629139, forbid 23 pr4629139 (by decide +kernel)⟩,
   ⟨4715467, forbid 23 pr4715467 (by decide +kernel)⟩,
   ⟨4231, forbid 13 pr4231 (by decide +kernel)⟩,
   ⟨62433703, forbid 26 pr62433703 (by decide +kernel)⟩,
   ⟨261427, forbid 18 pr261427 (by decide +kernel)⟩,
   ⟨9631, forbid 14 pr9631 (by decide +kernel)⟩,
   ⟨65504743, forbid 26 pr65504743 (by decide +kernel)⟩,
   ⟨499, forbid 9 pr499 (by decide +kernel)⟩,
   ⟨67856407, forbid 27 pr67856407 (by decide +kernel)⟩,
   ⟨56431, forbid 16 pr56431 (by decide +kernel)⟩,
   ⟨72275503, forbid 27 pr72275503 (by decide +kernel)⟩,
   ⟨762031, forbid 20 pr762031 (by decide +kernel)⟩,
   ⟨5701807, forbid 23 pr5701807 (by decide +kernel)⟩,
   ⟨75160231, forbid 27 pr75160231 (by decide +kernel)⟩,
   ⟨75368443, forbid 27 pr75368443 (by decide +kernel)⟩,
   ⟨5813611, forbid 23 pr5813611 (by decide +kernel)⟩,
   ⟨76413823, forbid 27 pr76413823 (by decide +kernel)⟩,
   ⟨76623763, forbid 27 pr76623763 (by decide +kernel)⟩,
   ⟨4987, forbid 13 pr4987 (by decide +kernel)⟩,
   ⟨6024127, forbid 23 pr6024127 (by decide +kernel)⟩,
   ⟨6456391, forbid 23 pr6456391 (by decide +kernel)⟩,
   ⟨349183, forbid 19 pr349183 (by decide +kernel)⟩,
   ⟨309391, forbid 19 pr309391 (by decide +kernel)⟩,
   ⟨237571, forbid 18 pr237571 (by decide +kernel)⟩,
   ⟨817123, forbid 20 pr817123 (by decide +kernel)⟩,
   ⟨643, forbid 10 pr643 (by decide +kernel)⟩,
   ⟨90658963, forbid 27 pr90658963 (by decide +kernel)⟩,
   ⟨90887623, forbid 27 pr90887623 (by decide +kernel)⟩,
   ⟨93886411, forbid 27 pr93886411 (by decide +kernel)⟩,
   ⟨1204507, forbid 21 pr1204507 (by decide +kernel)⟩,
   ⟨101, forbid 7 pr101 (by decide +kernel)⟩,
   ⟨41, forbid 6 pr41 (by decide +kernel)⟩,
   ⟨1395943, forbid 21 pr1395943 (by decide +kernel)⟩,
   ⟨1424443, forbid 21 pr1424443 (by decide +kernel)⟩,
   ⟨1482307, forbid 21 pr1482307 (by decide +kernel)⟩,
   ⟨125539, forbid 17 pr125539 (by decide +kernel)⟩,
   ⟨1699, forbid 11 pr1699 (by decide +kernel)⟩,
   ⟨142591, forbid 18 pr142591 (by decide +kernel)⟩,
   ⟨1886503, forbid 21 pr1886503 (by decide +kernel)⟩,
   ⟨158071, forbid 18 pr158071 (by decide +kernel)⟩,
   ⟨6079, forbid 13 pr6079 (by decide +kernel)⟩,
   ⟨26839, forbid 15 pr26839 (by decide +kernel)⟩,
   ⟨12583, forbid 14 pr12583 (by decide +kernel)⟩,
   ⟨2922391, forbid 22 pr2922391 (by decide +kernel)⟩,
   ⟨57787, forbid 16 pr57787 (by decide +kernel)⟩,
   ⟨48907, forbid 16 pr48907 (by decide +kernel)⟩,
   ⟨3894703, forbid 22 pr3894703 (by decide +kernel)⟩,
   ⟨4534771, forbid 23 pr4534771 (by decide +kernel)⟩,
   ⟨352771, forbid 19 pr352771 (by decide +kernel)⟩,
   ⟨376891, forbid 19 pr376891 (by decide +kernel)⟩,
   ⟨5168803, forbid 23 pr5168803 (by decide +kernel)⟩,
   ⟨5333791, forbid 23 pr5333791 (by decide +kernel)⟩,
   ⟨150211, forbid 18 pr150211 (by decide +kernel)⟩,
   ⟨7450171, forbid 23 pr7450171 (by decide +kernel)⟩,
   ⟨79531, forbid 17 pr79531 (by decide +kernel)⟩,
   ⟨7781311, forbid 23 pr7781311 (by decide +kernel)⟩,
   ⟨77023, forbid 17 pr77023 (by decide +kernel)⟩,
   ⟨1483, forbid 11 pr1483 (by decide +kernel)⟩,
   ⟨8746807, forbid 24 pr8746807 (by decide +kernel)⟩,
   ⟨8817931, forbid 24 pr8817931 (by decide +kernel)⟩,
   ⟨9250723, forbid 24 pr9250723 (by decide +kernel)⟩,
   ⟨379, forbid 9 pr379 (by decide +kernel)⟩,
   ⟨9843907, forbid 24 pr9843907 (by decide +kernel)⟩,
   ⟨56911, forbid 16 pr56911 (by decide +kernel)⟩,
   ⟨10378063, forbid 24 pr10378063 (by decide +kernel)⟩,
   ⟨29, forbid 5 pr29 (by decide +kernel)⟩,
   ⟨8011, forbid 13 pr8011 (by decide +kernel)⟩,
   ⟨502628805631, forbid 39 pr502628805631 (by decide +kernel)⟩,
   ⟨77053541, forbid 27 pr77053541 (by decide +kernel)⟩,
   ⟨547, forbid 10 pr547 (by decide +kernel)⟩,
   ⟨3931, forbid 12 pr3931 (by decide +kernel)⟩,
   ⟨459007, forbid 19 pr459007 (by decide +kernel)⟩,
   ⟨492103, forbid 19 pr492103 (by decide +kernel)⟩,
   ⟨579883, forbid 20 pr579883 (by decide +kernel)⟩,
   ⟨598303, forbid 20 pr598303 (by decide +kernel)⟩,
   ⟨4051, forbid 12 pr4051 (by decide +kernel)⟩,
   ⟨735307, forbid 20 pr735307 (by decide +kernel)⟩,
   ⟨5503, forbid 13 pr5503 (by decide +kernel)⟩,
   ⟨811, forbid 10 pr811 (by decide +kernel)⟩,
   ⟨5023, forbid 13 pr5023 (by decide +kernel)⟩,
   ⟨14071, forbid 14 pr14071 (by decide +kernel)⟩,
   ⟨19408913261, forbid 35 pr19408913261 (by decide +kernel)⟩,
   ⟨89, forbid 7 pr89 (by decide +kernel)⟩,
   ⟨1768661, forbid 21 pr1768661 (by decide +kernel)⟩,
   ⟨2083, forbid 12 pr2083 (by decide +kernel)⟩,
   ⟨571, forbid 10 pr571 (by decide +kernel)⟩,
   ⟨10303, forbid 14 pr10303 (by decide +kernel)⟩,
   ⟨12936304421, forbid 34 pr12936304421 (by decide +kernel)⟩,
   ⟨15100497917, forbid 34 pr15100497917 (by decide +kernel)⟩,
   ⟨10332211, forbid 24 pr10332211 (by decide +kernel)⟩,
   ⟨1051, forbid 11 pr1051 (by decide +kernel)⟩,
   ⟨875335231, forbid 30 pr875335231 (by decide +kernel)⟩,
   ⟨5908670381, forbid 33 pr5908670381 (by decide +kernel)⟩,
   ⟨727, forbid 10 pr727 (by decide +kernel)⟩,
   ⟨86143, forbid 17 pr86143 (by decide +kernel)⟩,
   ⟨8971, forbid 14 pr8971 (by decide +kernel)⟩,
   ⟨113, forbid 7 pr113 (by decide +kernel)⟩,
   ⟨991, forbid 10 pr991 (by decide +kernel)⟩,
   ⟨63113, forbid 16 pr63113 (by decide +kernel)⟩,
   ⟨62081, forbid 16 pr62081 (by decide +kernel)⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨262209281, forbid 28 pr262209281 (by decide +kernel)⟩,
   ⟨22199431, forbid 25 pr22199431 (by decide +kernel)⟩,
   ⟨1394714501, forbid 31 pr1394714501 (by decide +kernel)⟩,
   ⟨30103, forbid 15 pr30103 (by decide +kernel)⟩,
   ⟨1205476469, forbid 31 pr1205476469 (by decide +kernel)⟩,
   ⟨251101831, forbid 28 pr251101831 (by decide +kernel)⟩,
   ⟨17911, forbid 15 pr17911 (by decide +kernel)⟩]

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

private def small1597 : ℕ := 633707740800853798616231702276227407380660310732103729442596416386489433912146953842642985575777745410397963228345918680946592229455076758430349531003267903830191619903181866908148814266466201408942178443481493165239959383690347861900647142097394912037169973204173817452976851607153868070009873975012521567
private theorem gcd1597 {p : ℕ} (hp : p.Prime) (lt : 1597 < p) : Nat.gcd p small1597 = 1 := by
  let s : List ℕ := [787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1291, 1297, 1301, 1303, 1307, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1433, 1447, 1451, 1453, 1459, 1471, 1481, 1487, 1489, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1571, 1583, 1597]
  rw [show small1597 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small2819 : ℕ := 1440218606875375700204074194684049858092071083376684701860184413622659920926963788136544502965297679892977874452119679822885922744160941390722947330897861684146996821474771873755895329148081548998281251863562176321855245475270851167429688808233161735809908584567338660016435528731626776555633613023102583492251350617454162063718374021
private theorem gcd2819 {p : ℕ} (hp : p.Prime) (lt : 2819 < p) : Nat.gcd p small2819 = 1 := by
  let s : List ℕ := [1601, 1607, 1609, 1613, 1619, 1627, 1637, 1663, 1667, 1669, 1693, 1709, 1721, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1823, 1847, 1867, 1871, 1873, 1877, 1879, 1889, 1907, 1913, 1931, 1933, 1949, 1987, 1993, 1999, 2003, 2011, 2017, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2129, 2131, 2137, 2141, 2161, 2203, 2207, 2221, 2237, 2243, 2267, 2273, 2281, 2287, 2297, 2309, 2311, 2341, 2347, 2371, 2381, 2383, 2393, 2417, 2437, 2459, 2467, 2473, 2477, 2503, 2521, 2543, 2549, 2557, 2579, 2591, 2617, 2621, 2659, 2663, 2683, 2687, 2693, 2699, 2707, 2711, 2729, 2741, 2749, 2791, 2801, 2803, 2819]
  rw [show small2819 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small7817 : ℕ := 1183630254220799632483925607839459381232238900411404877757264522726601481421502839646957411830404315583844450546686060521413482970305107349693459215252606941164218756789665779743209294943119858921368446362763043570119136595541056639732466060953967465185129676363046701636938695777340361326074872857743454086855584327486965450797906872791929630551772001683204324957
private theorem gcd7817 {p : ℕ} (hp : p.Prime) (lt : 7817 < p) : Nat.gcd p small7817 = 1 := by
  let s : List ℕ := [2851, 2857, 2879, 2903, 2917, 2927, 2939, 2963, 2971, 3049, 3061, 3067, 3079, 3119, 3169, 3191, 3203, 3209, 3217, 3221, 3301, 3323, 3347, 3359, 3389, 3449, 3499, 3527, 3581, 3583, 3613, 3623, 3631, 3637, 3701, 3719, 3761, 3767, 3779, 3803, 3833, 3877, 3911, 3923, 3929, 4001, 4003, 4013, 4133, 4153, 4177, 4211, 4219, 4231, 4241, 4253, 4289, 4423, 4451, 4457, 4483, 4507, 4561, 4597, 4621, 4637, 4639, 4679, 4721, 4789, 4931, 4937, 4969, 5023, 5119, 5231, 5279, 5381, 5501, 5507, 5783, 5821, 5981, 6007, 6011, 6053, 6221, 6311, 6317, 6337, 6421, 6473, 6571, 6599, 6899, 6991, 7127, 7229, 7559, 7817]
  rw [show small7817 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small85597 : ℕ := 46550140503614827269398521375442577644493202300436419618786924307430495043441523870713053441729877167058218467001200361401443224206743996740588251158736272424437891146400185991120334948224673839944382954163984274030893049698124312465270049854239445640177335991415207299396051875563677987642160485933082679288558286061352453369253161361483246697324450379148485543636146806295569554248174219357119889773123719615418352500876494293
private theorem gcd85597 {p : ℕ} (hp : p.Prime) (lt : 85597 < p) : Nat.gcd p small85597 = 1 := by
  let s : List ℕ := [7951, 8117, 8311, 8369, 8521, 8627, 8677, 8699, 8753, 8783, 8803, 8819, 8831, 8933, 8941, 8969, 9187, 9277, 9319, 9467, 9547, 9719, 9901, 9941, 10247, 10369, 10391, 10457, 10529, 10531, 10589, 10597, 10601, 10651, 11003, 11279, 11867, 11887, 12043, 12973, 13093, 13367, 13397, 13457, 13781, 14341, 14747, 14947, 15361, 15683, 16001, 16067, 16561, 17293, 17659, 17713, 17783, 18169, 18839, 19163, 19391, 20233, 20747, 20749, 20773, 21061, 21323, 22691, 27689, 28031, 28493, 29683, 29879, 31337, 32051, 35863, 36691, 37567, 38959, 39521, 39799, 43397, 43781, 48341, 49019, 50221, 51613, 51647, 54437, 57073, 61949, 63467, 66617, 69313, 71443, 76441, 78173, 80747, 85363, 85597]
  rw [show small85597 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small672817 : ℕ := 1573754216719009175733500260607688902997773014063
private theorem gcd672817 {p : ℕ} (hp : p.Prime) (lt : 672817 < p) : Nat.gcd p small672817 = 1 := by
  let s : List ℕ := [90089, 111997, 119657, 119963, 230063, 309479, 359477, 630997, 672817]
  rw [show small672817 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 7817 && (
    Nat.gcd p small1597 != 1 ||
    Nat.gcd p small2819 != 1 ||
    Nat.gcd p small7817 != 1)) ||
    (p > 672817 && (Nat.gcd p small85597 != 1 || Nat.gcd p small672817 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 672817
  · simp [oddComposite, composite_false hp, gcd1597 hp (by omega), gcd2819 hp (by omega), gcd7817 hp (by omega), gcd85597 hp (by omega), gcd672817 hp (by omega)]
  by_cases e : p > 7817
  · simp [oddComposite, h, composite_false hp, gcd1597 hp (by omega), gcd2819 hp (by omega), gcd7817 hp (by omega)]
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
    (narrow lo l m v || composite v && restTest lo l m 8 (Nat.sub v 2))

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
  have test : 26*h < 27*b ∧ restTest lo l m 9 v = true := by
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
      (show 2 ≤ firstExp p by unfold firstExp; split <;> omega))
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

private theorem last_two {rs : List Row} {lo skip k n : ℕ} (len : rs.length = 3)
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
        route l.num l.den h.num h.den k p n &&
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
private theorem c0 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1806323 :=
  certifyBlock [] 8 24518245003942928194849589459058192247755696372453849084 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1708031 :=
  certifyBlock [ev c0] 7 748243166386575138658842036700728512474557292995063 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1609739 :=
  certifyBlock [ev c1] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1511447 :=
  certifyBlock [ev c2] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1413155 :=
  certifyBlock [ev c3] 7 748248875377345962499633920463724006069553088946679 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1314863 :=
  certifyBlock [ev c4] 7 748248875377431033092631805698707545335861295964663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1216571 :=
  certifyBlock [ev c5] 7 748254584368286927525153924077568882301240053064183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1118279 :=
  certifyBlock [ev c6] 7 748266002349913645797200275600308017810114298765815 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,2,true⟩] 1011033 :=
  certifyBlock [ev c7] 10 95404563713849133526434954920888723912597738117386521713842423472886637047 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1818655 :=
  certifyBlock [] 7 365350320994003537220501742646965268965856098300 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1720363 :=
  certifyBlock [ev c9] 7 748243166386490068067111802084862668822699350942199 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1622071 :=
  certifyBlock [ev c10] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1523779 :=
  certifyBlock [ev c11] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1425487 :=
  certifyBlock [ev c12] 7 748248875377345962499633920463724006069553088946679 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1327195 :=
  certifyBlock [ev c13] 7 748248875377431033092631805698707545335861295964663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1228903 :=
  certifyBlock [ev c14] 7 748254584368286927525153924058679416369761472209399 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1130611 :=
  certifyBlock [ev c15] 7 748266002349913645797200275600308017528639322055159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,6,false⟩] 1023107 :=
  certifyBlock [ev c16] 9 1895544104452935023396164673508429202397857369587382186999233372663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3251,4,false⟩] 957247 :=
  certifyBlock [ev c17] 76 522631430156354893862264006338537612544568966006874501262056567338200880319608271874710235934113095536380815610005488974913941478434575560920704414804586098918863708589130844759192347682567354850146345753972085488371002505080876105416248617125937151992311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 1513949 :=
  certifyBlock [] 8 24518432076155294143572935858609471896766293376989214716 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 1415657 :=
  certifyBlock [ev c19] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 1317365 :=
  certifyBlock [ev c20] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 1219073 :=
  certifyBlock [ev c21] 7 748248875377431033092631805679818079122907734204919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 1120781 :=
  certifyBlock [ev c22] 7 748248875377431033092631805698707545335861295964663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 1022489 :=
  certifyBlock [ev c23] 7 748260293359057751364678157221446680563260564955639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 924197 :=
  certifyBlock [ev c24] 7 748271711340854610821452628595035198427351002112503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3253,6,false⟩] 815183 :=
  certifyBlock [ev c25] 23 180871046324945974240089212561342885012560724837141955804702931477466820698530241077433094239813065849417922243693658279342503548434629255671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3257,6,false⟩] 1141087 :=
  certifyBlock [] 8 24518432076155294143614474234096720546660599659251185660 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3257,6,false⟩] 1042795 :=
  certifyBlock [ev c27] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3257,6,false⟩] 944503 :=
  certifyBlock [ev c28] 7 748248875377431033092631805698707545335861295964663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3257,6,false⟩] 846211 :=
  certifyBlock [ev c29] 7 748254584368286927525153924077568882301240053064183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3257,6,false⟩] 747919 :=
  certifyBlock [ev c30] 7 748271711340769540229722393960279888844014479204855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3257,6,false⟩] 640899 :=
  certifyBlock [ev c31] 13 16227973041722251148477446061421146419798588982356034504773273804231927678366116995895265257841143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3259,6,false⟩] 1006465 :=
  certifyBlock [] 8 24518432076155294143614474234096720546660599659327567868 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3259,6,false⟩] 908173 :=
  certifyBlock [ev c33] 7 748248875377431033092631805698707545054386315059703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3259,6,false⟩] 809881 :=
  certifyBlock [ev c34] 7 748254584368286927523886273458451186968264769004023 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3259,6,false⟩] 711589 :=
  certifyBlock [ev c35] 7 748266002349913645797200275600308017528639322055159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3259,6,false⟩] 607157 :=
  certifyBlock [ev c36] 9 1895569806045607440281044717704456780223094267491872242250234716663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3271,6,false⟩] 577195 :=
  certifyBlock [] 8 24518806220577238447952889080793836529792018905651001340 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3271,6,false⟩] 478903 :=
  certifyBlock [ev c38] 7 748266002349913645797200275581418551597160741200375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3271,6,false⟩] 370809 :=
  certifyBlock [ev c39] 11 5144642389977989309372621010235936325683953768964922920226788247703618292115562999 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3299,4,false⟩] 254693 :=
  certifyBlock [] 9 1234090749249761759221412236838362751256927290915967072601520124 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3301,4,false⟩] 252105 :=
  certifyBlock [] 8 18389385273753568453963971625200876647592481148541384700 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3307,4,false⟩] 214603 :=
  certifyBlock [] 9 925558644752222607180293944392679263095506640678723316360495100 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3313,4,false⟩] 185675 :=
  certifyBlock [] 10 49859893105373960143746332343788274747999835964886284121139213487327228 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3319,4,false⟩] 167135 :=
  certifyBlock [] 10 53379851005714948542605645520631054232872211193183981366072955246039036 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3323,2,true⟩] 150795 :=
  certifyBlock [] 12 163423221929289242581258203020711043549398192944059041014275512336187053165543719843836 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3323,4,false⟩] 150633 :=
  certifyBlock [] 12 162209053848127893462084321302575298160731016877675834998942451095893469317920933623804 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3329,4,false⟩] 134231 :=
  certifyBlock [] 13 6795297017229746882117783192441289635772309869268830562490577090553425126652735781190402529276 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3331,4,false⟩] 129291 :=
  certifyBlock [] 14 374002759661736782257974653943550416464498390137375608042733638440599066494238538773353182323796588540 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3407,2,true⟩] 66083 :=
  certifyBlock [] 38 11182946016525262204776106346954790847440981012364576577852795348161854860700511802945531793290772922584231169521546199629575919554870169918776711956044169244642125142126313553916 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨41,14,false⟩,⟨79,12,false⟩] 8893 :=
  certifyBlock [] 337 42012153144116412177346731288417575560015563653376880423230269918409385885834732573316468040195998753290325110028334157454753081400578921560323090014755571738084027583631417628954283543210043208664033872028923787717202679889840086903947153532613904359958932546943752650291332359008584370330766897289312789132905305609839254439228052995855697880601050249950099178884568852604034941351389621364775586565962254173792177518928037376743268292296424099936415401713820396006824512438330818598036576009573428125645335519426186733444266347824717498872858523319231423157697335150592161042795091313510041386504995356607207876551499665492885941133501645263778531650759418137299174530875255272202770540275054501994960877125311075389254945676915090591621161687661661426827979351365955022425413689627286492295261253016144963679085881644604867624517681167373023277769656802280515107328099316197015028340646649263649033086530670228198238407309268279113609270688494522700229543962344504938588354035889531978816592227897921937128359067641252013547647890921990267928376620818544923063811100485154633293145114624377712 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨41,14,false⟩,⟨79,12,false⟩] 8389 :=
  certifyBlock [ev c51] 287 50517016766876537679238291394083368940817525866826592900307150485901750780511783347647159664481072431472584042386892473951079798574987988318896561841679613804219743595957667693725093741810790009280405566639885942364806503197033705459944270963159772948727850268417370653971381319383566873249024496478103708414974357242794329270797658304832416856155811270753651834860607162259085821076351113456118332610471363575516280912022677171299375310189687585380900875584535131809325598801319859664676475119258835153987321498413052558399870846139985044654718132429506891920390622673331557205910772332797784143367617192838602610359260605741828615617915194514463324635097129216081182790233012558719630298598640808819085966178883890936097948679773420211457505453208845916500509906506667492313281705971169479627794005649099856178726343338249054738504749464818609793951303348064690416062778613894911456665571334601577382634142084803234807428437419515388822659364742661654876549105218099669046830750496559489471410247332675741301720932685596116117630522591863389088389614121861329537314599658999815772195359130453363312038331834486806325889078529578366826740413960624184056047838795657976821960914862725348916424311113976349175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨41,14,false⟩,⟨79,12,false⟩] 8039 :=
  certifyBlock [ev c52] 228 504055126824322419455824228953653533094464807062664778610714225233583167291133381349314741254946804344626036515229883201228948938567566807072248829717025725302767556760771529424062391397032248630089690693906862728499943495036674130802751365479000310644887859090131863346381762778589717716977636714421577865145384984230188589071778190446005606733751237503493282561555303507546219966423714088237302291388861168943835291694928466835307119516095709070186180299417182184675630648255274190588331119573149870451518878107282253629703491418879747446301296771937220140588502664147926057853113038049244378047443152713569045990135475178489117592689549950360197905757273208750797959856230556242910407099201862183341533357431805628433371205060227255018936671306429521574485836667048264827145839405053892386068453870842812728529219642898093940485256692590150884119015458801712304970971515467679222899526817334430897263997645009271322191080294585980720252741613384228483578334660074927496162242513739652981191521604906133198421309421411069945033747268816564946926413332489641747583676154359 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨41,14,false⟩,⟨79,12,false⟩] 7703 :=
  certifyBlock [ev c53] 203 1412624231276486373473784027582541068069407817802396769527100344192881722164863013234563513444491789996882841309449439412021522618856346332481053190808310642108263821651777038063975343075520303826459494241419603694912176450220233408285024844242740311389458842327355184279028289963423273419233038836302434203981231416832711195559674630800122391286757811056551744358130478482650147496107491427282025054320567277816958786228961542368349305161277319671077909970905452558368234288123127791302626798606682745214845052606956351695921652476296320965598686981925118918859931997009908496682204686047547233930475442475454888064544840095539054984612505538329428158858777759799722767009080713371389876070651172398806802163884122991780739717273817173895625992951283176966908126394387810253525032524266279211369451007458117763788780657901947278539749282782181467500860492988465120398362051644433099507864044300006647626171789518197509454768545598382531566218721055737786182859133001034504150240036041872701102443885049119466615568142079952388599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨41,12,false⟩,⟨79,12,false⟩] 7523 :=
  certifyBlock [ev c54] 189 2265155627870313958040382615574811103429659174271350476066694620143793772191721754283628878454787757178073292068802827737966129155804638216681599567694482840189957051283507468255275239596633808549621184846769568582991216230691038885605917252643135059049646034962618442787841260052310840127854346531647979171030480135819375101273234946556061700447448705324973688469734138766819639011414433824782100954430397908414318818373608310666698677246603957520972586838238266302093921734923190567883854634895797373680178475715294852510064206929018050304805946631025053082354746282076247396650229794847718264638292981993215210840713168743132718366193956094109296424922560812417043820069258969683613995730286545709911007804287809191727816697718430221313579114716323707521671954556179182502482914192474364660115699742016091230553096166067545739623735838454160917520568687449138238802167254160687950395391580704181728950582738281577777563242001526153505347440028496537670260620554859657342680107217383395478209821714488358008684107453081551351 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 7283 :=
  certifyBlock [ev c55] 190 504048113243008964218044382395013850463177335992702014479026235233217782637264212136272301038816960945632122664473873637211653385274027804051064769328207266240439163170867901091269901254688311662487977869349577528768572891131420213357298180845344789479532006619038562102904678423239643740839771125424052422212614088533298322035363209737068039455001268304385548780565373194093378877092930370967791414710195393032261776021240176553615514008136646909242012892336050377004854507402743837158722800812254670385552968861508528542142133257978774373815804812434479653421640886496714702786975724238407503002322581592298095133993244769225105079334721407795859892582699067874087021493129037364505221901174134323175184780402351888450541471976539825440451563673187272191613092551893120667092768429016649466554639388835986728432991086664194409115343315007064480027546163612495986398944719585282099499527950457184525462413666386583712253612901708713352421501294718581853198589415067335218130689145460298484198331445102036423084876857885717660662998541943035931576090986035443363993505202679 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 7069 :=
  certifyBlock [ev c56] 201 10220628474925826541742353653619535106142283133192886640354946239793399143440367776888247765346278387152670305216118547460837457012689966098140279739286441023254617706863399560352310985930146770345724238500706165375561549469639201090037924084561177799104990361501327128046228000146110293497077168587426161393210598328562988283548320565346868435186842898578904770736770795301686399882522304882635817385153705563588584497641606052225233393774502356154434510037010273263791100573996094349201681242274126475996246978415531921735204117152632309986555300926824859587530154289119807013367519938662546457439761978134588943993530405069767816487607536902055976470150453354107238612571235340281094997892198376279656873819261765103521171142929767551303121038128349376690039285138422352925027237934411297634426652292264572736681501099736105220332163127141143563000609027723187245800129013985305756322266466608972925619593778262752686039534017855051479159232409106820562725463241233434830917542342274865392723373127521122664199166092680039260083478505812259403994508802811055098780489951801362757613861311100225895355203917853727808899350459358077845812466899976695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6907 :=
  certifyBlock [ev c57] 189 4694354129268079710774074728887261263433142364062227064600921818305597013509245244562893712143595887280002149595792545042615791921031968948061245537081862104082385640523489792362918659066192813540268866096466176798914906436711177043958270147176993061055189313056653235092565838160621526241702390999387574959589247231866274692568719801526101309671886050998061250711675300559577880506456524757634354954403945462198800062278535885343578344698560178279366456760483077918769315312648076597191764928154082136113492215079664139437234648102282942441787863226658586713839971505420082992321181090624824256717498725995517583635796961225839050831166900850001573890859290322150650012781424323930469605094914726696404787520007481556391038239961259338506272591639573179059292766595081098656300360892560701260903593130413230489311219502032360959047123097356413539949443157054226175199604672618091568050659320291873832938312308651840982195558843608047532813513572718338863355157224187873219490211842857722554969754574653611262627671663649668691666816661461342555895702480433241289393558001495890930685673975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c59 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6761 :=
  certifyBlock [ev c58] 191 22361050743656967521550393259321397798439999308576431514456242437885725782744403259771139552015542306852819332683475815884201899526643982914287095548941184015066564418493286598317760785337329221764403807087403735998817658757355741282445494220773350255885297426729558707424644671823585708183004439853711517218221680775930957313161502031884689443102641131184189425177919556090962216404515231312635119877556102568142493926599541236963762045524467625997391561033285181633965367137760102534710566406011329563973501393604115691008917737499042803651926984169793897829498745483208777489132360090272194089797617508942858196664557250978991012127332560311251825593880655859508377433676760396095301298675208449679657709185295491855768134775993593995256431109209357804895593066573380816481959009593452006902786018000480211895876488510117879786058732996051621886666259714220636005687249983364565738086116686165991063704102099419416559892917857550500374957360800814183862283705595629695106582832744973277870077123442825914403786888515736503779437032423373155835225193366467032371543274956889720243064849796138916247358120840130897870447411703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c60 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6607 :=
  certifyBlock [ev c59] 171 544756937968834495662217079735456259209909523143711562205787007960734967136765095684098397416331012644482270670464687418295594647724973903280184984193856490762499300677556413290507516997937006550845409961266993056656535590759597855996163239844625743973138125803588890336239027181933684431607692970859551468775767518853269882665705611260070835466047212009969546826314541917668601752463339298795879061149859343830640868442110452744385462646316365341059633983376928746522218495029515141472031162899944190279826982377410271220003647979554823618237807503874717453910676371064107261665452037903803190542030525955749474854853662816038467002410126270732227390122257910792975077833731157447871747505446625468964333452204059529878744287811895483301327277195184401852177537568533839593863763937568433555817100830074446902455489676642620786678846442516028978901404556370802309841476124755786925320865519185268116930078640630349194105024261489486657912311509265071133405524022659529394707853612828276729993520600990897797699961335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c61 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6469 :=
  certifyBlock [ev c60] 209 1012476727194378874948709486276870610576909950848486067918241590961144983074991908349883745709145781315360396544146660680114958570993776982600079529690526509603197047788560848985456337618477608583108891140207888959285870277087407381770424437639169832600892278147633911004497905900641530162874382186710123489640519530773581878521587751198766467360453951182276994859500301305333792364467869302605347469996728047774740712872504889516189051637391229364034418718233432890853495287030497653924665290491353880237263789166714125307871440853204388816414342794171829141166759617783600080949858631075143603892078389999404512207957134963711967852522644377036578113879158525461708761857982354238483099127378223499674169290184644054533354721157460276601061980145657403317124485909357341280882259474171022126000812826716603760975604200419853984836935841235835612419274361610069552093591387079785377929673757152076817731046872814343430995805437073001415414390690216847594044314861580699914659192928785712196454091350543286738954952716278507155646922497166343159383823620268292601437990426547644803248695773566647794382033841816850491190372143223917835553898286816781779567095 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c62 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6329 :=
  certifyBlock [ev c61] 311 43487803968533065345848895215255052612687063566499119745440352519607806316593326320967980675372652093046637314740886913235887383371440621012207788620444244632954222089724567491159161303931783662417436219566938706657844780560338121017640057340988517341747089950298626814184623099319677345676749881253462125110215504631133241687854341222373463657002624932491291045989855941986457841776792209126783360078791726873896194711569283064925956800451364879618413818875567262382905996094492519569844630633849554517778990740132316112080137640005370822534397163032021891918109713081336179321737759361262053539709324727318863471440894042847248899602244332720243712346500222972867197832928707255282505043509364525153820574847546247352419564264987608028589892946690264088582165543191749744634764485280584858414964057440508503421243030125719243575394041469421455485426240866768648923425137957418893988770228233684477602283844723806191085317376706782759613070585594299137207198428370105572248023895181333224022967402006350504981684154655845337912961202304203793774939989869036807011811963852947371668539644979242962456996392508934744394341078683898874321503227058364719485849937600487537750124925234399196952506101546879227908065293479424765267777406831086212471231627948945254645155905618242624418205668715792512720600951128048509953510137308245384756929204274338522670172251062775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c63 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6229 :=
  certifyBlock [ev c62] 335 111673347327265352153985294807708822112869852049486467335597218200906238592594402407421685396910023940234727613941884402642707722474441282238532169589915334949174149865591698617971273381015591891505235189479414911293439639432224184319535510742560070464922425491593396143524750197444274873078077452510375997095792291452466420509977119056560947650307826800371103937018303945501325478015661510641599289788202450298167408172889042545794499483916269485089514900045573038737919772282698374110177300803500049231292265301193845490565666298481772166644925874623290435078911178652360695977897864419902614739517273961444646874883386704502852541427068065558326519844857333417523589439252876030057867819105459858444546484755144695629100697814524425652564047761154060357251807267581942939260199455208675589349416658828312552619071733764783510655017630454458074451530511540850406856016887347615812647966287905703974211699962132123529604991029987070281320880543930858688019642540854976374640680144695220483299227696850174349118161420042483202478708148188815421783929340506508892332975182254323073555273188360784139875327960417506750476469478659188509449939478743587970246614530168330425505082058380102271556220633469269686607895476002261921346224560956790472361425922266286711493814258023426196306398727672892138322282634251547281710065706183677331551870719498637811185273409013453776978423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c64 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6113 :=
  certifyBlock [ev c63] 326 176111500480061647060831176845242714994362146560429953072049559990011170341724518862380388918879387820407176130614928814030922649642480035695770951968717573824266955548916802904085351472247944757541994797867181625755139541723794753358693707753269314687068593631409393922301737850670065142707501336346270709257533776290643063217173999704566052213849585495891275309356075986761565779499496531883158158375298562954568691547181095443123899958765577228180562816924879401742317730228037030495029303792068663473989185327332664450373204044733825343378105718358245382335803364737301628016668275016284937225306877271273175208949888496133013039109308683893747573060208475078607869990416281076372639808325869248273970545006601713679947820124576956151586757332864891103970461017015644300524637181497458639907576686220225397823203575811874500192251637383172599672350737181371420200230603984305486003735229927077330304886188501685667062292207338825899511857004101204855311330866012538218657560538692260450841194223456726940984828754940566593157839684379922187969079332567794378652738879655622835494644201972253443439858441640709221470976280754139831130092187975690967507001532813982976803791992976752916486418797654412838806148497473310105251817069178977713277150626957992233962948082914797844210701029556892798414234219771853967129306219462272181808559253122151324589728378880503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c65 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 6029 :=
  certifyBlock [ev c64] 333 4197276698110170930587635560794440627830774178862524707063920131498448928412410975195438128603589038032295283169701663092810125626671743541794960846326173119719779795791509760118902315669511881316949173060944526782857289379053760205253667622704325024800298334331612613530804456194582662165266420819078613405371107969072418492776576993373356005335350069667415522364069269728691907808003407662260398953752408782282862072082881682772127849430125743385704691678578511371042840846276904422370830107462717602839001398362975102475210848187268780412098573384556618266683712213531134436470537266038250540626877576872242417866079020463163609972738213426297322990921310775702449770809509706648535465615730630140140363555955753804046527831362563156743678979321268176592154630397131400284582737921768323774479203587937130054250749515966650684481490324919141050004477243077513199262524137151095623336053156838812510939918450825033057349137754904350058508543711497937186817338746479313534879183727504774468523061754511331240403917459916990428140184642244005492508937260041255386840754047878382261616759734768693708401307804378442732923865164212403179686856723846307230635064234833685916866690842972885625912588795823259197759627866096992893064677947572727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c66 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5869 :=
  certifyBlock [ev c65] 281 82152093969775246719647578415018975058906609855069635419214549541194051016624531371999555302079956228485675399221357354777775106984301686608873847192411130449457517175385923648604874548201850335325997614170345768973389086214775410270424187624513881557873568359062590882796765198381281061438898850726205524891026214982197487449327364944994322818492338255278410133410177829704246001244977897460668078543016526445981313180308014246797575403343396610000991438295512261026474388822230419752673574277845163687728478912118426115966050785150012224943838840407551070093532512960195866114247846448358448907609506131404854978926606305694865545123922502032530795109082052196670092314716177931139680089282575678729445212832238436809783591429446903785264276290051454567167958764491061011392357287578557841664087432152649092351032424452906184329380636162411754197657173855081333804734397533479689360710344249397636841512629316714649215057123852991020149902505019827977368834288535617090091712162031325619365229144953335750627801767270983033332212189207651715181494782851877838383419978309746955087190877414070227583428342748560958669899431626096026539102715422695951643248827414519537845992790046064187254269751753514964921230503261572763978391030301175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c67 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5783 :=
  certifyBlock [ev c66] 303 8410303186962981714488948145890355380839126504995694680080168291847732665549865365033221614040646065655198277951350622519022422002151077793102636043787824010496139293903215086754541926664393709991670534311012362540918983432552838611649011416445281907618308264623087424239638948893779787231467145661171745403101924604311577967339848792730103986836508497455915318433026002907212750529006767937145481521147384838812309778656692070920098177077381308327007686227916294525418040851404374095312766608222293221381580691784376035252430915386434827381552833124272121987744219321017593270314865582492054151981652807640062489805263696567722381740239312762124768671864529170308520217575619794371271315396889382597477831357224667749412031713058663454639751068377310858697881198352579501136261577470020560405005208419767548756499519940378679852197124574911347091526202666378424120409432538585926667363824188298834041610885272160057033338463965777235611724831642403807816687870849544774869041718869670864997977096802135895056723801193961453583825078290044510044431993230468911630925836796245145642439532123983883190100076504561771749578319925690719689158106150254963705165941816472806759318278112662295037920215221300909843644345717914970101725084266062962699979516946102255232381421845888566679210415676513945197498468814985126576064429719257591 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c68 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5657 :=
  certifyBlock [ev c67] 314 1490043139969352888822366039733404819408351181224856698619312695491222426717052374741071765187322578678090645976254585236291246672772746235628635811452848889284100857977065276755259781386463157228975554463959231698790257888209681047840331108208527189087450193009051882748817665153187738870657120640227586711925528848432229912011754186728741663609914855303380958514668811497039523839456398289991036565616990946067903815873582292383168846122058234035914481399586422425104171988354859550878120889015635601915458684031830468727862967560785974841310676674636747306091236241755438284504728861097381358637502727201671176512302208973043995217539159391192446219700624221458657660688624821905193295935608734510679915688322520005327553161902104697332740421254527658477040892812737429211832568059858804994105518305006044377492684015343566984570079443899627497324461308695731313244454027537845700767692518324752785264495731276906530583385178776836341137269050250102626961993631260154292646914410478336450415065272066286738625337765062949179874278469485836289361313373736563515302236732235020917030694505056670046806203324292882030458776350974215522246003000981960802330998138448337211818521082542262409110059552949616274523986741415122532295908250509381320938449479382986150550639296462009896672383765464285641349223264780791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c69 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5527 :=
  certifyBlock [ev c68] 297 163531135359807531073595985848552047212473676363464857043135924462888662791187453106054689501320651107073435266121079491396141575400721474556705777625882847954533699404827387658879290723361932619528361415706375544420468964543188211478122134610696913645842571613622877969104502066804327881691805764578883896111546736043674721965771866035850034677610491276776398514080280138526687494020138485122683349310070849087683294397548776724427366732665686159465421740904029026738728246239488628041839239330439280427920726439303145237414722640138856215521356184424833405022338935589732660706493696968356448729147478340566556131365089967537750738666511978546381398289696780576925206794817777685464797778999535009092104281937093513781473533041783115886075866489780384175304400388860288059150239872883179300380574217144097071847730942067069647061621040373445116243998282663149261428564977481272252286968404582100962608265267114822619502297186060539293413036126878258418154898837742705285161223238519325263938508994690528011270071578642644803653602152184555771080649342235490271125207112369911052974406389634123088678536366230605059757408173017863626410465122759739798025256201497324597123496703846568730916887226934205345519143392720635437681431560957981204608078991010814990479695836579070455 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c70 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5443 :=
  certifyBlock [ev c69] 280 275094753634057886688858116422421167587572260999450724822542092327814254956033151336428876001019972690540125233368657804486897473636406177633197411698462765854784354424013530195761955443525187444206617982953242623397590509306079206969357187062779123953309624343745330351221419240294586649107434038401842597782221836480564608881377196590776563546276905535714481070388125817088834855213754862462569925020744724991660766881192519151319725068422518734083145571087652324056595100009926593447887195411199866960103379810374007593549120458483909900926578219845345471555130582353406106714294591376631355759632675065512995827635714950677786835312957243929063744708813097633212830398544976683436093692581959918456629756046184429948487445465881780429941266085849174600104369027472023635127561204248251002957201677966627517951742002131159025484176587360816092670222694293219415259922237712448959776265824230822002443757393733906730501576659340114612015180802208867954469900022289981191100240488187770249660507484252317592591189823265409233538398899049388312540903419187181689485053624233821598823260842340034020995667280039722475946242643179827835144775477124049732775195888046165850899693550082344707237577207 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c71 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5351 :=
  certifyBlock [ev c70] 319 43603358606678170293631161776511965816330304665448094835089661150756125600670273936275333039392772526998837137896645449117088005711030649578531397925660990079086108694052298118850165080445407685448169847156798136822778997524534580262229028797409937215411768171429850902191987237578005433585472091385883284294903613918535915568944432009280486435752275794557449280768556006468215940277875964918628004888592579385142151576414672329504863068468436924783488564267767748657628593954430394582186966203800162525390771397390782928699121178954345061390568746041028171079320611470140420033923382458038631627744881811997708625500605359716146386144344870728742821815970719922781049945448104291417634245855727395492469151338730141472691971714240668764266503289097041633949735721470656713076277358132308902268197369377196692615151323954101392917069043989768358031232396671284589988177678182119305147534927662476812231463652506413905005827789122639505181759874915900156225767432981856334660583693382650207120348690041429073281831480608782163918329354508690532500742942730456637999820891891396170872092416226944777596503315383507337072152045520897883270262526833339675388384856852205615773366895323333963355956233350961275028454719518075726171578107284007979109214019842959517487627012780556791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c72 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5233 :=
  certifyBlock [ev c71] 299 2188258597583033224940318905738143125707427943403707591748059758423055994230464033661012298166816485627076194153944019009518497824830749922625150673376915333777082772997368741643298511950126029639395596763666835587312724286692304879897948938793936401456207139520840946537924108743554941674750242424800015850567593817994101976869019634929366939548064164093656643653850107381645626971990764413523915763863660409610413113889079250702630482022503041320931581979090844891982368689769122468263176456662930173641864783326639974500769146274190066570710564895709184782675201112305006450031044581059682148040787858383585815793212360166066169745953625930978150384621380665189115088812592942781519333945078662529522548550672500917402651651159532231045160607867027914930648742207996977527923779742173741115344518665036460343134456786027557098668991163307612458450373427504346807695140011768255496578267302623836305288217431536822745860173686003717595935469591252408794235105144289641984348621000697209641087880670768590586270810984891277903950445372076507790611445688505975943542920065615528338206772360241429180414517223729549801110752139320067248978168092904320964843801384152788870191728214351896894462949098275833583860277973080731457702527838252078710257844727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c73 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5119 :=
  certifyBlock [ev c72] 313 654482707390890916318643924924683286811627887251907314848584970943269304583905995221910069630627614753956157530383333555111969221335407409059030003442704200149498144790867866380111226104691800251683515672931809499067661364124349395723331012034321217702279934080948269263671507623356604130427817835254960776431766205831633523657143221885576139378804334069258520581336423137089652593854966172445998807836999818383984124554114365800317146790402995294657311747922433631867803637452476324264286159385101119083606721834841073902904761370243617015440474637765040632042694999483229112646538990864787797673420994382983412458649666891451530253287198418007012198026581677321944228900141113460810652874782460077757824488043389524973392123393478019145674893158177802427342861176391739916430995085860584647663189730307223731381546545635536577963507710289471219087655652081242161756509220184198517453655979709650300146215411114011560522683712561611431356773693410512877343461499067477176640545806923096465501129994189249594025757349325922198344358749906389384184867000789190856471470882083962831839140313962879008297196034121255988147285124012258650937533964946367088654424376858032940984192911168164037111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c74 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 5039 :=
  certifyBlock [ev c73] 268 774108249165334632530684285159141846057806690612848231201852863926080970758755625635770729850167215886639784360141948794289890557733175802357410749894280745222707776511198487648124374499272002795332356764043637648475844389214225415755048250162295339112967127500100940025484293727934572263179452101650284764800238149860366382488153461172249247839644150676796599143607472485642131299939185647818329743918962912175519769109096446206665318169851170914119214968556166432219106865203218093869719713823609822551689264814796748933499937696018154451512600959463864406140860843572249749117544407578188434370808618281283973305999614458754696603965423424957212340830129370466641325389310634129690470763316143278122604184130116373133984782001298403359923617618324560714914424786863651595285116404155948688316031942010162500404137820008012788262482685473942867239153265406595100099703768497456548019299085067902309712949407062394976263675420121617161197828536771097266070445695474104358528973610413448213206681252301809524584192410101035655885842005789126454931407735095257243000849735301756441505366251662571164639823704969337574431351208956316513789060390552055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c75 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4969 :=
  certifyBlock [ev c74] 274 20351635727894349931826255715068741047166171646097519381479581394186962215015695327362448433336210099112154773368986625433705942094724084060959801589322975155501628940615552317724787212207945008948981732449199584455819451880561661835446392946780557696383604300017248555518687051477004656065892982532104479331152939093809195175457317799834038031317283874566751294951660026417131791832640304866761628426960287500534812918914109319149884148814407460757662876953785300674257158804328491558208783900551490068260228140722078956130610731052455086697181182698010298997103044564579248849179855929165591740586295602470043526649273021722214084389194206916253162092650076048464106808189001348250893575516210117310146613781356381446743798392515651118948885674245393083959773342284110385183055844574413218873017074137846058680385975607108271173210389629761849625073431184926184944361120258058664362553769149073181968414761071111291771886828875341189677781947460039350704569429452490931980030213952488405520133898171059994503389814514955103848067367079293451666332597916124320737561982184666202107343566737594614263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c76 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4909 :=
  certifyBlock [ev c75] 251 562741267070452337226351749168318346971719349881536074718009568537173345610438925911102797837752443170456638572350775423240627776332198855209815690961518083870943847488160854272640536323484042471311560699238521572727459800553386783218378022074223382975837057709501190368777975604085911344592733057582856388791211616242088107807055131878905740452000817144922340909278590609203159321723521243806398731753843810289533174064656817749626054887872279911326956460419233738080624411259421942692787175866322871623435217819010025913463068627560775183570714963461694931841808701025926782422670216898852760573403178636398466815632468162068673677961632061934919965691102420388359796137326428688814541792998941178564871253824370057304838450482754659845744850712249634297507563345254327173056465852041261323601721541191817171812386896757492300228589349756363371419823447376435454179972442135314346904192907917205565216563549883715733821933282055886075370678815830871140073429340195149874719791026897136950430945408249373000328500872409007194778124100120314359 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c77 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4793 :=
  certifyBlock [ev c76] 232 73715397022652244931452502210402062112669490231209637765486053144645603172589421576290317274577195774532715340894784429369027946422590340374208754797775479280380426361612658876240899733413401217080602436604375593784016148780072024913356937961327183370659440918056821877274025443121460826417187353866084429952058315889861150328664691222416517618987536927415371711965241138379597051289333888364573205380615448557698207322898304165327415636124669683721725662161422259662712724593384048904407074867567175395836747612751589766243779253361647575646541182241754000494678155863583969050383779233994050617275195991094130884888554835784645488648864675280701400448749654551585118034957939639941717155267296324532570631806116579281090459445424860409705019862948141045050537522879561491663097227012673862167135737330619197145616225708649255225499706460662854398926798924153898488882287498668787004727004350282663312858190741220925810661872131044314224898657600304849605970049973371075346367645870719684376596751184133138930979874580857848311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c78 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4723 :=
  certifyBlock [ev c77] 240 872515761601475164764916816695553353849770348606183084329103119506044880908061072941110749669853407942142130266420428805428496210409247625285920811266088741513228252573564445675258882059170467557873993317171333873060984932610072445059091424032928665820938366988814832649543343321642327779857341803033447952553327403476030434256764992078021580654627908815046627755800088074858635739776513942452399187213731922225342090704398513602342803433273340397535264265817052846336157677746748930446413718905294881725365222935093365461213736619188147386781195076280801506600558315571230857760657156977475028488729882141557178155127354199606682662927475029709276393967420473464250966826539341561732137277865389453073298532538408286759031190055969557292938670286441835082972075143420653646717327140884138988765940800534414128005380067483649617725321651421870669404624647483542225825112723014023173899622068238967385379717079687534748328981248686969012055946754858693777819951635624944388802777655946678075895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c79 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4649 :=
  certifyBlock [ev c78] 245 11017512932556092155788149451750042913863047669694469644037796499039473695729229658383680297350275577313666734547754676004504696538098584683661050401831029352565794568799418229031577051301083861556050842169281455240694487008989153326105594503512538839790964650106294220742012317209905765943429814848957225505999728886034654658438666122807918879800165322460098689391708198961507881665338686789380842960848872062891658667469203970069002193717266080615078333956908560943298213818736772361830859123265048037316526208548607275042805983920996600367734672570880249802955475477909769257659851312380511515628228551224954650231956891148047628462257048671281887687751401037267795834778010586024785884861226877318703289246198374899687917592496660437814999140567819457051616751616674979182309920004744455051236285833000978143066219252502387542396736028109270513215964797652963705847308889375666660482431071155730641724844871774784588195607059624344007672947349952032443621133341745013170623930780402617989674050934016540560752845442876605979221244740087 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c80 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4561 :=
  certifyBlock [ev c79] 199 582137277955393072806416663507942383285724793409103471353874742429596278003716898688400917520879360455006682183987882559539463851215763555064966482381468798144861605522469348176758567766891483437800899145460566680522660363398278439087675726142678522839554481346236636920814603019124723957000716642137848132471812575539522518101058350401065995208031926587188178203003958479095924320352479486797725505417773850688765220996272381626538499676579112841495487897575012688704278125905160743941130485296075139246242299014809264599494032825786986929591545343293346551207308656095938940549367966910837991913263758387232366655985226127661515570843526616737968356905439670970081754308649852034729318166513074596576711696876093834068596627892797646081766047108527693335802828763151396669967861074080776294565981707709420411043539199196891605574713778394780161052190776276816123534737672044716598739991046816488362510117847553020575877841094064094544375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c81 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4493 :=
  certifyBlock [ev c80] 197 200507943270977294750692415395128825012914182795234245458494038646382986528898655388850682565007936021565174432040073363631112140363937257870276221999796234704540633927455034089191841048739882237277257474591926005609365425548251925079548062259705078298864054248816564951481481321043114068382171892112055732512650387607888381661603558183490034991949347829878979428380781293727161301862518681735514745714086265850205178609874717185766573973853261242228467906320665505800159899070563205075365964219189579087087860358100040384228289679178443866774910143734614043234595493835437637212695364644951100320060419180977105099967776249895590541323338757976332604206398381028835367077258700327490001418205421072858617692551476130859752973540000464952685243834424366507791716724128965844271506975333633990147894529219207512526793214467438096251775251280978840934565081446770060263927 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c82 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4421 :=
  certifyBlock [ev c81] 220 4627825439177085068554115143654135809161896635767340364562847471695296628157197379949334589897058596066518012216754061465855484078697483551834669840436761896565364092701147339638522546704135462751655920068674521033322965409924150539896649372290027614412414398024658608860741265353615278003065825261817137708657322861031786250090432059530860868676533500581155496813514360995048385853009742344800320275879103511297548236865925230366157518376213117744010970028990079541111577303848560591217576643147306322892291880637404620511176400941102473777132258059432915925393983571282738735866411773405109248690115554691413002059193796027881967508452542073119253771935753265176551950753347433641914079622859702329733074165314212758160107427661311128323598537164390084699643190398086552296469423731077904152851769146429128747453287182730802078715734717881128318330954406973595309631012419681948637093399245568570833513196230332478509629174678007 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c83 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4339 :=
  certifyBlock [ev c82] 196 6486664855705666856391507808724683701624511566776388644252542211597932329186011137452634865774741710025771455810452456683782116893386458827050014104666504111662375254447526331481123700630991683698193808341972004243453485533524024482240373932372660701610361365256329882605101472701201886948148101687044024020513914188240515333160917298594956559522368085334079285599893877138987248115455371474992067195537180214469812112797326021478162755075478935592445564390823855974670360625734999266599450077574607422240580889036727549031347315145423151420080853419825752925902067717946932680796497113803761803816082836653875050246761228104776233706651696760947743806364178622132735907975054813582857814948702624940889938510591001375307630741503849971735876779939341136613073778839575870472960480113419632688455648645277462635715934046633558519 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c84 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4261 :=
  certifyBlock [ev c83] 200 208311940139196257310540032695591416527694801494185238739063822568520267044164293686211130654746758961670464665582064239257493255933225298659835567601808604219672240123862927567795991641974719336188754733282228849179429666391930209089026894947788335648212765523059072444592619068439513294718894188275248080962340622116581711109160132308096397547005242772813564575982597631542609344805301579328151862999066463489883879351318809711901505430892519194154644058599558211868369338718574566545332940928200993981040135832719397933836685796894646560698576964074660643601857378401262462085375016437889534970322112207647840837156904942333717003733310189914903480365290057076030288030977112558098658828295730559419786483773489667552506812352251267977729306667228506743210367294392302572168511872580486053955353910363337081792891232372899414519 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c85 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4219 :=
  certifyBlock [ev c84] 222 40860740751429859358725902143053927786174346840896910677873686289760888811268235732672270786884936126822869154028415667501025486222715714176019009670688580826321707677179449213142150264855771852526876905245609531648074960225238947258036827800935248862390663159343824216669982915472796684185224134422789043644478438010431470040284793942489255315691617423800440958203326769872368124868845652508505287099288934881368421159114510634786808024651282006674139447194026353159775874950595857404777622863369207450671918957194869648041785055328424948273924433193498933438647691065920182065758800614348050929973155948860695834394390204701557722412196330445013568951529579309917416591311977324852078395865941609667899933267633943163459545670667693643626133193030636887853509097417550987375099581660773704355763288732683568929324923457406016842931270312836220056401211492323450488677538956419379724791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c86 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4153 :=
  certifyBlock [ev c85] 184 201005952786637527942656782083383547316997074151097384689312065287435319460298362389830423914346873165936237764887874808406461447408241577645984004454533821644533163205954378918817951312833429773538579068449208119883667188690250613849842416248296720205777809695366921038225982849244940024642725142014734784912609806135102669295934248979377894287552615973986685212069413732165945415237133519398869771062281528151559483385496801755655799393232496561076534853402092784338303416476246570476767490004838962297440563267303284474347145033473153861374631255830278379891002001238010186138678388809482920496208047984237654588241421619834368085505858328098647841602573199614090724494326361645374473711816845909808442810097978054200898778346359410697385024850777973270930010173487993291255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c87 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4093 :=
  certifyBlock [ev c86] 196 3094287432257851529739856745559332529756404176565595483202501279620372819216233221227867759861882146255001082777088934468517141410281509029835575014408994260242182244352359627746751657343922636981131122722004774694125596141060585276839916312860679273625577105533067369295654267378702355151935426804843498315298208749463011309903528374342439551959472131688856212203562690104225024243670783581381221787830768812847202052902703649247339225322008317445835276670933246887680686915297886318656277461857204447394786564882999414480777714026372213924629724399840251960060339365346827833595592636460822711021159528371852989470800945799937102952806583153447532781240597283134302367304791637315400233730370585010738659275803708048618547548449511412893291660240466091089178051583055308793160302554274401636960928247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c88 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4051 :=
  certifyBlock [ev c87] 168 5182032124099939974427975326357036728540149689331092287348336808488514820086545488537871617601251511455912562411118301882942807711935380561195689849897180300416713404417771659001380835893985028165223219650811592014508387325606648457217204718710030689302324715059953430279621589277601425600217409136530266154343468489731202510282785318352060133723970266219763753316370735279402715519239418141236878702007864057997753830906787691148996380323659785081870653842474710762920171807921866455404866283722741996111408232786535376425297211606045214067682207174519435087715855513092657093221208850575913768636173237456413883579059360793407501414110954549889532793030474121398673618254512511442548665844215 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c89 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 4013 :=
  certifyBlock [ev c88] 162 20962235190946304057285788536658037793143169068025411609988724697436695524067960146688310903266322063754788217251085805035787205264708475399009338060756852532135119924886241707296598101749650484348074544995410064882146826231437151303176488635309360119818722487462709449869051597113093547481234170552010346058911813254764278404582348203939134445040222643573622707148266341736816286529244175403100668221392332331385327310680125740302919716136968229194911893150817504295725905712120425821254206973232190180555369779714052159711837664978622559949378398664401401700017476364801957775263369678175586695583986338726146465675825066300650998382264035995550790784699116210514232911899025544318523122090487 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c90 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3967 :=
  certifyBlock [ev c89] 156 18238517860107637434620326271498576227664728330921505871763597240494131227012491133301339110147058500264397353915699439623129787031398671496439379005350274760887571271941916921215733277221893800659098961250736034511164831871487641163877855253803755638571177235118204242774447588748858519346219514611815028554492258683949866505920165665954045017256478763375842717002688644519182612250135377756067732947786248713747789977849606768899023737331413619947469884818194173456976283172033308567909776943706133801405688163468117454451069799629931177766523219650912860623639596250410798781647067001901966517595143320269815841704897779611191777272284250391649468941537919217613045112550425079 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c91 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3923 :=
  certifyBlock [ev c90] 127 30031267278492864357885301900184359605039103515486472028889380616232068754092430912155143029403925352966483089523219600186355376618910457948175741573306285180528131167118683994475616381100466614161359897190355315119433066690825988104262451960291257325151605459938113391118718951240114286671318365025916905287249779548079384006862546477135878343143945614639935865638625439991487125234289243611728801559120964057838633301885715603688225645833428503275489315027814340771526775208168775758393891173600264396232439422776226838846873480901380794680367241150837453718007 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c92 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3889 :=
  certifyBlock [ev c91] 143 18563113045988282239317303434193516493749375575640895635162091447549216836116521393804923528323320690088863104134728703617569453783220527943604651017943477067462467642021009903815605131039596406722836715733202767773239102829185246852223901747737188678544540618099663396315622764218121662778059605662052252599679372475809843325652193998071897765996584521710534056832532679320312064346005775991472302414396100954377247728282159883376549747757897684663430253801032180363243655050400891160834501327313339996807327294671844168660917602689615201281970327747487310071485137386858321085198044935181193966808065534205912971969015 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c93 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3853 :=
  certifyBlock [ev c92] 96 5337067692857948396535085417024280002924574974497820462479693515630905294721186271218336900104856989043676263411220361929097401714945341002066059414927941959631815812215422295319501052472624027015631893438215774169798069050772071488756224889858515596727011119694043850030910673230003264671498703251028122372013340568068889649569478495310459617170785073906061979494424452199570242106850178279407804647499835225644000853607835321672997054286511155147932151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c94 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3823 :=
  certifyBlock [ev c93] 125 7470617078228625848140785133551445497834893381548583745812807523803751812613177579983117544870804735229397626428679795232780726982467752214384114242774639050764066062449409490091954150984228394995375593286232069943639208003867339768776562530490466666273387789792098440791163702663179639234110289806182280906033393667046625113964613518366302251821500380031953513827771122056061701513894046602724563695888723399857430059832875196251267189499196058085397883590151837710361584052894372565238559940149881567974705558354069112710010147181457892858399486374904541409346437155728428648858103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c95 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3779 :=
  certifyBlock [ev c94] 166 39213401203783031136341787760222994751273705660166753883327111158125620764378047551536438796738191899904861592303229358809102470612076864174453726218036568145536976312889817309003130800865634348939599744739165232160680882980290978946005929287851298567939401461089965049845726097142817751651687267517276213044394679957658559018822037920909369356205068853529153836376629976572971078502961404553755449708141220148918396868417233340745926755012980458632901765467948308105708823084017525159214620618642136200737882390961525015694936391343575480234991294153026213215832589186632188981294332785332066976495821803051242177876881335486351446563363053310937466838001353207 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c96 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3739 :=
  certifyBlock [ev c95] 122 324434359115481286618854453354032448155570715807898817555659133296105955291170907629361616414815520623718025045475292664674472175359236860508634154509250864356074470883698207395949248822277417336331472392474633075521800041051806601165362570328449991297143764433005330908699697755830851201691580208028863379398207558945906466299870176023457443168594185252653782365964759536380525303806877774752320148273592484864642148335646730830310709702830563873665267677389224017232205487445238183831888284080229972215591280438116855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c97 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3709 :=
  certifyBlock [ev c96] 114 3486519955485588044712831805698233249503820211548504971171102529152050501255844357605782259342128879876354165413804678609179582875268375504106473722761738021967262725325399303287387072000078821928459334474578075036792565693446739756913603898047901053294326633290662108184440555405165581777051141588463150056720299152786705641069824500467397303638227217945222847989334548915538832399125501280538530130725755397341744942476178532799971785840337819617444676967354778980177721376394144874999 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c98 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3677 :=
  certifyBlock [ev c97] 98 1022242687723163222255452046636485472020878672074871937860238376372732015445851736250027996014929840575447220986828965200718003932071754050031229098273309207117148864471556982423676990634603686685596010815814828440374487276685044785269737449258229830117531234271573015101883310098464383315083988418227507903051108554964905967129441615284312709553789383122637802433194962820418379259627278466622460537406294999653837127705466305273796806895073527635585739119362551 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c99 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3671 :=
  certifyBlock [ev c98] 99 68092502828224169573190450657072994131352961980539329742201809861102197178547066584690124780207507809445840241471695140004458445632258647544291675800222433659773082156275108230514623116769128249477607408209635767920290190043128907764569034905436696696198638500853244790571919002911706465335867398616032871529584005506283919988039907133489101241914492696354735577898362850593026748363544910070263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c100 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3637 :=
  certifyBlock [ev c99] 77 739968098757529664707314322130570712539368135565686586870234357738643778760570480216207218395635265033998638254494956013911523678722050859151048597610584645260491142635996769830017168961094137468487111688057516588624593904610849100144719481599724845175398627169215829478467271943439417771990316527327541493706298173109708186229954760930440213398464137232887 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c101 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3617 :=
  certifyBlock [ev c100] 119 185317404381400788458788225291818078629494035036899943113586636976578109855068608751114706152181745134391722637910703150267201320650460055780562684795166419005237351289354474864863263393255070496263548245479447551572365222881237360200989302578635123075881128398050766518608290259305434399845946586785981283241803451770614962368059547432298166444548529155979261410917006970267146101320370654925382196327614525001438552472775987281533577283602711031 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c102 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3593 :=
  certifyBlock [ev c101] 84 1072638110559270200706545105929763553586437557199815430491774633009442818741565906081881276241640161465583714219716003479010888446113461449585944363499023280863004582555934784987799317409180254807686298902784635630177981022287080054558014141042753308424146431835171644121660878413916756796641498765937048260618416601735273507958083398843837207059490482449903531685658025908758348279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c103 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3571 :=
  certifyBlock [ev c102] 96 1837967337776622424714160106148082202474835604003875877396344930868244805505579704330204537603057674732557397384068609872575903366580700241936612208866829000837846078495417024280834458646975129651291791655137909970547523751878811885162364848505475267452042217747678367778865742390751989643096465070154085410298828337086391564703212718629609715601846178851198162058804380471741646429156114707036706330083831 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c104 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3547 :=
  certifyBlock [ev c103] 89 7477170026101862105022768568151306292795170195294853122025043598314291139087014306224648189046975274561062983554842506730737847809529147106580026546006415897975569686098255846857256528971420619356414950574851568656818408613135154228193145783210420944158141177674129522628333853463119840011033078834208628116153087704067967498235438006196530018714092920122625680007271103632921428269991456973108788118700392951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c105 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3539 :=
  certifyBlock [ev c104] 59 14676542531242374547937735698561649221152300149701433065494647566510900613694443071699668952589850214221258978588952593931904247439096526410656014525423697789851897621630184858775656572475031840024819737451630785306378690076775486897531896179282228985349031626211638814671351 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c106 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3529 :=
  certifyBlock [ev c105] 75 80435523351000747640766501342087622955807628091927902783964669049814275733529800612246952873209775205602431455218649150779877618199237822724690047729323473067583683386460459043763326774384554830156087522232205754473811682567214006273847026455530073502254426045993740470878716726552526417055324494790361591 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c107 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3517 :=
  certifyBlock [ev c106] 77 205794382918632668617797053256711052589923275533895004703222410252704769914383660349224936210040062563709671213976384683148564164373630872626357408984391868362094704667345286220463449972042704391439240245075421879144556601319870785219582931855232262877762783488563331273518692099646635044761357982335479 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c108 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3491,2,false⟩] 3499 :=
  certifyBlock [] 64 783910246897941043768228829048088325719412458465891686274146912057690354396184211077757331454358448142438761408449318743582835744013349927603213274021193477302652212396298104908114918375437062315755142788640166101314703190970326528112047358166606275158322916424700692188146441951214489596 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c109 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3491 :=
  certifyBlock [ev c108,ev c107] 98 123408587848887498104106885628600065771655919725503035927381095389367704261863849154899963824497156555319678777268795967474128609211025977009724380561687643192088570721461056655956678336915527895318530081633628683712263933065528101501925670497961339566321307027089834666910650046341370065295759406575083818901486871985235175551035235463093749583946077668343 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c110 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3467 :=
  certifyBlock [ev c109] 74 75482643156416782935313073111437803560793921433889629550146649632554616818097261360640095769337068753545807736556067781311330571479561118321674604617705750612733068581042058939645810760185775257238135627404318784246621209133007121008650372951715207016047303957709162604325948420438681405325147568036285750957801975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c111 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3461 :=
  certifyBlock [ev c110] 97 24917014329247338179499711952865746190208069615975064559843933727780802763868793335563925362255648814768138169683639055196551428302719025274578149819749848856565735631388184248401785436673550561928929703980817110255706297355685398211040390958523507789963570494188332376455999704811092152730243456689309385528842953539134075596531411428650553552191862309367 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c112 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3449 :=
  certifyBlock [ev c111] 76 3112593766199585393497470295249905484113302961086338243803540976003952494404457308033867349983363253847380792148400114834185792969801026755323230132139972526409302679613516513636405120952384331047630507746361323384671432557821180608215461397743752520943620407836882757787075886437543033418410696922361612917413256117959566262775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c113 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3413,4,false⟩] 3433 :=
  certifyBlock [] 36 132653952481711271773667054697520426694991998743364039365903375126228417104287012009629875616808870501413736218509303822743227643375858013125515544339155899144188 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c114 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3407,2,false⟩] 3413 :=
  certifyBlock [ev c50] 51 403008403314320877466511025779112342956568702612496471352933875513608016359876667817962071823133909293284319798478498849992288279628800824562286012889009652125474063536474489648845310499821286211138930684 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c115 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3391,4,false⟩] 3407 :=
  certifyBlock [] 33 7716072119160367144889845475648119081270644807102192633584424889191193328617309780375981681920895639428532131695741489303333773893018713079717190188345170982588110844 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c116 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3389,2,false⟩] 3391 :=
  certifyBlock [] 74 73616308831953977939955060237068609034973156910872748303089997344511763440773367058970677027473634434559734782065936470103540286973000374060112600971626932419177324677016527962085406617521032355850360669742472556582691127762638203792300099557000108028 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c117 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3373,4,false⟩] 3389 :=
  certifyBlock [] 45 5132081461477150654446485289227894314637106081793834503712774475942303800700277379622487902198977328793284822385419054285827165563816183650015411717767324624576435348293599281874644638077285234794492 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c118 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3371,4,false⟩] 3373 :=
  certifyBlock [] 38 70751985365874024339572769192824591203101249412637410276636936294961324149732451898927162204113510096771745596053276490851687473472470870951842032248482252873787722146977884968634364 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c119 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3361,4,false⟩] 3371 :=
  certifyBlock [] 43 239801669373623778701387896722361557352010001373068506655891038698202872438793497737130742792506933430256565955244302678317209564165045664187713609001357549149201872278719416628991093461115658236 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c120 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3359,2,false⟩] 3361 :=
  certifyBlock [] 45 16094019398023540469915699524003125334516751343414349941481425027212642000262011591657077458528859650679486682241204175188156978808623909041935134011507628727704873952258125233079064389613669127206262780 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c121 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3361 :=
  certifyBlock [ev c119,ev c118,ev c117,ev c116,ev c115,ev c114,ev c113,ev c112] 44 11380518869568240442059932009354200594935395029101351542910828152583432860821656366230998731771346194110270776823728915878095879397342085962514672232937437402732471024461814284955727545129149273182199 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c122 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩,⟨3343,4,false⟩] 3347 :=
  certifyBlock [] 57 1044800696888447400730995485987000567318973752750494525787133358893514145047992865984471944078216893987945809727194589632365341115742847328278542976617265381313594882043686813102510245286394989133901884108563167879091805046173799532540 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c123 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3343 :=
  certifyBlock [ev c122,ev c120,ev c121] 62 12001563843088830386980579161511085736296257371932095400512636730524904420566951240670432329387945287285327652568350433850371901591987531458537585408838611347477611469002595946443999890660249692014224696135539825850686183342641265780033520068087 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c124 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3319 :=
  certifyBlock [ev c45,ev c46,ev c47,ev c48,ev c49,ev c123] 186 24503118540399824538340346500031358730235107384995384380880859750323414863792072276985915780761243868211837888122583904147332749346820435673896212341353429665015000669395266590834440015579890349979616846824308651077477042229313949242853657806145863781476862433239100543425507767316135787697232309379034637846387649964361949668293527300425993431027484957360650539980839559206672287077674480762423406143653729173998026370596481837353179552182861466953707210714541030225204947314725702198307977928841887230245596861723779757953894946356248728227008590203163324878119818363843463407018055656740009681415768706808499480415382007973742688935789073041068512581842465093449649336198064573967351 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c125 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3307 :=
  certifyBlock [ev c43,ev c44,ev c124] 101 7022282998171843735274490198111192800941151459125348965013452104733174167693329482728680001204528539346814184392766296679289444936109896293807685058699279603679651108498354824675521879236013109610384305175551501164375655561373190660379288415444668484052526956750769930307192937693526753304583881212384698476713386993701783219618786111027670626854056144336920597886794392698886219255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c126 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3301 :=
  certifyBlock [ev c42,ev c125] 68 148418997974736000452907900663225429915427554550301840172011448270146550571493298725310373019472564968221433378714457368217406712173518059448939041718332412075670667805962495526462893722238321675189242932525151764235216980507795608773256183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c127 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3271 :=
  certifyBlock [ev c40,ev c41,ev c126] 106 2272378995075815807599693364648636000837093458514325147032517514007898740887537352555862773929336311327431053629612132557172935245880683682148267149265433297247440701180404656620319427149035431603453175585052418174411498104373618531995544822657056773541383070406544640330286925437890625479249469923010669687808043283414212365347740371770498521260719690921326444244520393884737092904439 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c128 : Closed 5 [⟨41,12,false⟩,⟨79,10,false⟩] 3253 :=
  certifyBlock [ev c26,ev c32,ev c37,ev c127] 215 61964237817750465906464512509261368549806762869478663888250312375510814667321344487051280473756890597275564852474870934651469234797115718002551551026609282217128578020045946919602459572999317824084087126960524308505459521701631295990091749517398672962173116953288510546135821451692493914938127388494536310144994334970233512393354293470079711035171178763952649147325714392630399768451442214853927437169129128473681515847220470915554022664822030946908769771986496441176650910873692661860582754705433258879399379772164577128141013277541123534445960203410845492578337114589167803237372790598882077775760092605751796718496909289463 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c129 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩,⟨1087,6,false⟩] 227919 :=
  certifyBlock [] 9 1234103303453419513445878337701028898112601810972536431935600636 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c130 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩,⟨1091,4,false⟩] 107021 :=
  certifyBlock [] 58 13329152489305846561814169218516303588604770940093892203602509958093197485840276565824056062984926525505349439070790781718094826998519121326587155614094212904450986075973233787956234987945942961588267759581682602762094658408444 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c131 : Closed 5 [⟨41,12,false⟩,⟨83,4,true⟩] 2633 :=
  certifyBlock [] 339 256690096107779060365272500931694516716949203758645787109503196089459175262265442213293694055073361741627596112380616405855963090610157598687848818166687286939412445181042878197500289029760596365380738519105995409404814959011395829318403605702614128480201633771247525204272341555132227184848808747580858296090744854476463226823337915647771016536131234913268171890792852419310138602816278028494220869406718007089865319859220875815209855421937993425239142638633615344567042219074163894698273471524287917668459388286094966196817057363134131561466473168887034909035264423764966562439410876487395937126865453318480049623744430012274975900281347151931049867795223930749938737927050535559139312855926499405677378680193528947410540253336094075957171159910067410359934681636847609649677293608026999758559718192133728878947105055237935901003481470018571317872418182485663905520607926869035993191593848977426383759666015887300917216070753413759552148852890290813650457843066088434294647080294019404497062070615491753304185248753202935410580550699285433900006804041365251026054736515772840941010534776572942184570959962802018670695015103599282302247528500308851184236213316576 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c132 : Closed 5 [⟨41,12,false⟩,⟨83,4,true⟩] 2221 :=
  certifyBlock [ev c131] 340 2135474446109280270263976513773476141186334398911615878624369080954287317976168166403173927816811362929556938786537116747420404934199122313195691273301987352904040623458339386777841608026265084559968310913218156130195047928478677135073668327207078574699748286556333058682915806746593601067028993769315684630963674596116796352871651837802768747946596768795357733710216121076024464713693679358867102366371005221761958327537987337123661040368479494816385102862363621585508367397184320135023783323006745696803833777696341523628512488949952447611572769371514485336310189547709162850442523476123099358669926729485897444017998609014263287020015418385188827519738674705638581018656804812238322862535696406484149438948278452002620486059056881226268771255656272664326916301492446148510152189056874227739757939023476306766004191132788393058125537303971396481546305962166987521167656811873187330947645580725662480094064235081927941286205714174299728247296600104561466636510730392863544961915797516854283649743043098126416794050626679080823667764047630883099500833237970876995311380106946473108187002461140378684602590337592701582228325613973394118583674891106946979139339332002545781366300254417556481249201069113476578352528569075508720257983227134081333766415962262186448756956221262359964641470338469820141349288013585401057945613929814374346953265456008970550715398771424946801933473212666671180006463077446221273597496249044743626839935497683037879652722441336562094155261148713510362230909964128154273677391422095307621715818987774557941374307863915347254681764364917084042164532861583136096759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c133 : Closed 5 [⟨41,12,false⟩,⟨83,4,true⟩] 2027 :=
  certifyBlock [ev c132] 336 75885299996587135036439502940816405637299564356505173816620318277489450094901429906078075197151410547445015767491999066566479644936881966359797026277980145632446289875068284659922609022873779841759211189713340610781297483895452462148533162495681387404636060172957738078559363179629552181578701090250142185306811560194228260450163856813863301307042789566604024178117567283111823600966881968102939844494890293002319070690938011189964473375146599987375588975093552879408339346494034118898054551604854065508018805350881098391786601927997801639423401905734301642372551375822396324180251777456881730456289525278878150646825948370762383628038128838944815102827013000522140386688873298817188498965434116144174249389632978294167362340367345053349608477141229582893505345113642110708504281438884438416011822693656256429536340421417480252526069935575956160573221859280056050133361835678956768680801810805664485988402436681805368474358838344726176215292092082751953178892252969769777900370340117972772366896630471673683535006080870378148288389772931571289738077047555756386828165259769603548643479022187644037858954568051755030761956121651441534914174124620284911381262329788699053446551007566642004950504931831 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c134 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1879 :=
  certifyBlock [ev c133] 331 1277910642023586569402868464941213238790555856121359927889636821262719930839356075315586235117524127534846568929584739977441606315392602535864362314013080206264401927600671784772541415687686824644731729673185442542255723337094299229881437046511970940986414445056681026467999130647583452156008353100831381608418415540285361436554017470175452075892578468787321008570069057582113521881148152777624583920262446732540663659747331020216820630750305340741480552183578253833859807123973303793119219059350452688425590481522876532672336051062708434617811939950777204003319716188856944284204547795100455683826261968296840780248807136601954340020650605596357742578542670623778970770989261474812667049561599753586116636890598122510021796682932096584269891257132135216316644470823525321995470391720613989385808319020640386038140977748920731532865670732203161499146734904537107075597680817396902346011515494442455700923907067933022899310966963516714276869965242523942498952270035381574152394885319123113772100328480348022414771429540900023048972122107224340205429410892888973368453214887167903826985731934962999577408379085380911662456568188739097897028953929908727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c135 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1733 :=
  certifyBlock [ev c134] 339 12680816059086205527483983327219045359238560349258205487157909075538500819893897696270098044869177095789429314728120017104700551760073910977850815039050571803304320655754728429731362564773472962419818800168009646362438183873735370538144571179581960204804760712377128126420638076251646454471964267459709219087463684693611801126470723652607963216691978307016980518979278697767454726891479032695470368642334915071442800176141635037937737350349191840735638752226489798055217606484005227519558183737543740168837502015621642761260561048019777976231343790824109283236206804822970480884220423173580888776025596285557764091444289223433894919993959594684599601334957103002531865009476809879155218899241388085404829897605984230863046482854171421662259289546133760237493957065636449951326117266423929506471146121738979508167503834059208062859487562579109120450438807935498523872058795356591978273038831276374162581736972339678348730409768749729111763331554017617200583041740114147109048172520660903327797436048239630435280124928113130427218547849990216446876741554756329415313640909404457202248168159144936682869307205746357581084618706292663291174517430758282968752963387334214936961922787978835824806157374822893453815 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c136 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1579 :=
  certifyBlock [ev c135] 325 446275857495213161293667733747923812097140868022441102999097130269617021756014999921360271139713397554935680655027925238239125518648952255203560756352492483927431368398421871147996795377536251691761810484652108209983761280898959787204617121260202593410087943073606344815862249447088818114774755084534758854292730644508575264055885009773951464800093578277890394447217443205698990753277941320352626369258623618971986981311728126165287956316906180161519128492952594827895807487160223780673558846713747928043175781737876856279749700255439265164640925161003191614244826464307591262752758819229061673959686912002924559056339091093207859990542205224592317137260299399895387641875910022149044308673017147061841770667480224209828573285814673447141677656283391841545218410072112401611016755290806142671780206237509157458816640795864995904086603997161202432757216381900905895482474125257310877138015381772075958328470269037559424263815633847223917816580612654410261426388604038295052140894135998446104753374105347975135840503375310151049015302137022496190956776590557432128118009810723962461826604239231382039373508231175276930836209387896736572747848356606737961343764698341069419487874765688987779765303472042263450038318296048813612750471357504174611998262457847946036126310540089656601349411112201180959806454575989889401335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c137 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1481 :=
  certifyBlock [ev c136] 324 43647875544796348999189722807749815898299264936272911648390458767199618741082160410748122321283804570274144780077409254932636368591485916717667053629082845921078831702689365972751906586593287551458657855338277490831634158432996436346730023828956357771929479075251067279416106143378232315193638930459149846625130342038053790023352913225639366122291485492986833538758879864340361131838693744796472115626897193982390326796236493023641193186305401152620200346419939182312653262007766902603161231876971668397980662984564250237744513072572216621682779154853873786206251083883052836614626391492352134605950763697327746545196781259979221453799699705366252274327643896357484797307130556879052357200188032648934890686505493923690808966747819110784228490797997696938719278982384940797704221108530316243317550785835143749302979459037376283110767076175042988062908177989144545474003060803685053273402405796271820688174942025479042929713665835269448069843979298734239647265354972855048167838423708509261401312030654730538524757596620318991640100497356476069705460993555080387955806916482399683027680692965135538266412371568028934831076033616389412359200900548479066392151931486527050934931811967384308981404518490937502612816375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c138 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1361 :=
  certifyBlock [ev c137] 320 4514394264259592594648802905673711548803229401052133088297506195042339433182477603167014404969899701146455446062451718357308200628119215191761249223745158799233403161932875674578995202794213104181780755959227392871887598693301824862322354458850055815908710132589717218687636171052001914590119816124883251063317345257031103712308995876270650193892114409647316692464129478187072537771836093941658532197628461755534865481592984149832996135092261403638578507063651686367437375080164550726318229875835651467549697051416681092002172738067758177498095108970459231618721208283075705441494974385088134258852592787272127609129802698946483666947837640617611571801449750162063887270628864264876521014870436171148128102011940224697486759974357571096122411708550688946342250970119203816851491033364113383922506400168753738569863396895378728623959970896723730559683340856997517617230525929625929438805297942525319923150280203408035137196781426294419920458134108675485905928869112239904281794749173336392803572740828375757578177254917067439330518246638672819393542399553954418799019980545203134434424593883753935036350551128359995388057320453038016016310678921043583100441750380978411792815830632332180849970499122966423777525116861781255994229872534020859547326993575146539887977108188188142196340469760503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c139 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1249 :=
  certifyBlock [ev c138] 335 821519238023536832768914474846899278644581019580874357429274709996455435532178314663635017400658191078995533410557301635855412228851499986613833260245755781179943754222928480281373184876541264156479917347408992777442400936265971324853981296709014612734999465220589702537733420305178019517920169049062806911835206205287289480458351012010000813595397138602296036690375129830783436555844556518356994572865369447453183783802475885125533853288311416937730762998820324031382725146908228537769346463659504481580221318545010551961751942445969513057238101896990336731230089524656449643655210627308752182163919285924172365618802182912298373431473929687412987641460584333960800752491568778373127187064823557414650293293746173855302154276853575161734977380546700227734694753701950200962973980198110873934558664342735503721347792564372110191043318947383600841524896228081933779691074205220449593439171893484334676357932105565183973181774247295039236933641402728827471976319966275972256992351202104867917694800105710882982439261286626955150801491964377889382646564323784434516097110008998630433221974864262838741313967280500917462442981931226991961191739722005473133809248765822590161437568934945659675567092182594163548428284616117323879297765065700794573376402396572390276053235539616987677376340669051188383260235422200891358243791799544376252810112646306323780043255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c140 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1181 :=
  certifyBlock [ev c139] 251 32014005487538978526168740823536205239155912241504884841414947722836680313952736762033274133966765943913844011196848154590410012838490054280512826002318045915693035594950015573496796414301189053226112910126208864635860421609701379096730019782320586129788502531310398278716101775845188415816410735005363265136789511820632157466666403609595849660306125145609546310084967657003402169589722752329047021219227867263830090209917701017284659650024533075337968961882223657979838590253319121754907400696030536891525989089195389402560264966862531064204583189701821434074303942539980617124713994801839424886104997742768973926008278882339307569650418849546700325456598136678696708352849939111795174798001244631979838740800784018342411710507326799745664007599924345862260072596894784614750541137001091698674435157141023063628811859142975360572224684853967012436800496503818344623634906744832695007108294073335192070133525245531588181079297167283763726039976213128708746073897860922890162056460906570684177314879793977505055223 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c141 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1129 :=
  certifyBlock [ev c140] 164 10262430491353969643817026523504483862456902970579352253117497081222242688153501139723766557731717975973160951776912809998027990808229910389739951193720799227227701489045271104148835623044338748469202123049968972951404545006371251487584716837262503146264637328697864630891483282365814151184254640663704594522255553660412784970960517159884589294484544329437493670265243151416467161452307474635640478116533294812485749213384897987527533087280990415692233142087749322318498198503077350804305075139707066131523557235183101597481153631474940197363884886267748553279565789695296882046054108425366382020255630500431577282106173242536963344560822003020374868879002047049518672063008982147944267273699831 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c142 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩] 1109 :=
  certifyBlock [ev c141] 148 424984826586240254352074427818391271188425813638067975983066863637280727878417149526572358209114331997990159185039634790916350774264316873513604487045261902465683080191282325647222620474981347532555524333742768018417986858222134174068158838298498345438946513842046371330933471408157706175293442362615980676774913927593507156557413185135303179771160840361064964431290741329692710710389602659431166009561943766801718416876020679996530584754049813711055952613824198197476412200921039812242462373730267397101899973111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c143 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩,⟨1097,2,false⟩] 1103 :=
  certifyBlock [] 46 85523630488324959896375041095559665943001991694525213678356202027594599637368511024084543507731169291821977602368972957085316838322516650206562479288972232876970709255607415817406023490856259741692 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c144 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩,⟨1093,4,false⟩] 1097 :=
  certifyBlock [] 46 155013490353367711149517848824297287842884291687444394499470173139277645403131866896113090997058661599334705308426897345064886825496013606643571539666303326005974270810419166678483620727647009471739944956 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c145 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩,⟨1091,2,false⟩] 1093 :=
  certifyBlock [ev c130] 64 1609821631059848846916881054428227667544930300823033240361088107009609202405331566386887612358545052919698415050673836491205304214569336359608714852743000887378714559508161262713770122509859571127916571869377900388486271412525467520958967 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c146 : Closed 5 [⟨41,10,false⟩,⟨83,4,true⟩,⟨1087,4,false⟩] 1091 :=
  certifyBlock [ev c129] 56 14298767767452962301988144629473432321920506501128429715162072828155017173703611407683875906663421917736705790863397980917763261808607204370364094070006077598886029906456626515721328947886643539337719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c147 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩,⟨1087,6,false⟩] 225485 :=
  certifyBlock [] 9 1234103303453419513445878337701028898112601810972536431975710716 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c148 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩,⟨1091,4,false⟩] 107021 :=
  certifyBlock [] 59 3578017191572806570020345671769262977811201975336824714413334820096696965897847184665796153327748583465420866621175533904489247329830298220163875634910165022114130897872691287109592450513031334158876012488496974426837439105478434314236 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c149 : Closed 5 [⟨41,12,false⟩,⟨83,10,false⟩] 2633 :=
  certifyBlock [] 339 256690096107779060365272500931694516716949203758645787109503196089459175262265442213293694055073361741627596112380616405855963090610157598687848818166687286939412445181042878197500289029760596365380738519105995409404814959011395829318403605702614128480201633771247525204272341555132227184848808747580858296090744854476463226823337915647771016536131234913268171890792852419310138602816278028494220869406718007089865319859220875815209855421937993425239142638633615344567042219074163894698273471524287917668459388286094966196817057363134131561466473168887034909035264423764966562439410876487395937126865453318480049623744430012274975900281347151931049867795223930749938737927050535559139312855926499405677378680193528947410540253336094075957171159910067410359934681636847609649677293608026999758559718192133728878947105055237935901003481470018571317872418182485663905520607926869035993191593848977426383759666015887300917216070753413759552148852890290813650457843066088434294647080294019404497062070615491753304185248753202935410580550699285433900006804041365251026054736515772840941010534776572942184570959962802018670695015103599282302247528500308851184236213316576 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c150 : Closed 5 [⟨41,12,false⟩,⟨83,10,false⟩] 2237 :=
  certifyBlock [ev c149] 340 171131546692999105691514445707452435407852774662112950568809972026032650011201268813158298311451199922623883026834527278496303549157800407690651706239066231551954788823563003313733274967924830061575029649830054933551240923307269590652735397263783811879477020632840373438278097577230247569223733171000187188881985790708565831032254196764897417686031994893855155293976251191809984766840016470429777870686411569889937852787820016386974774490237590774347612761420604405066653455388057418520323913421777971111964625506239128914218977846503553150024011822594153525350909703726577846454129712665964403561762556350226377206584861777792920082709966378647259832805718487980144203837896382346236975280672833694465627419854549331291611904847757691900126180665862237347478067942051766461831508472096157465669701747489734650192047370351261627017157807219568771170939909705344407181497470401480336831060796666130544545373622342440793228740292699521926394875017210165014412971304148146689418687283912970653841502868338827487938613937349055657513299005690599553753834576288502087460338124030645971867922539765026595871217552126023626372148553898552156434103962399435058283275444394746597653627173176648843123563786287808323172311548841084919543203645149924419701999625729929015583881074196320779403132673514908284466849673258725036811326854834626668796411526307375432543396742716279054351477734683549984228057670509071633075588924713246055804623829470458132336619954079409277355149264761386800201313727051143357463014381287050386103215438011171332274072074045003210587479021519864311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c151 : Closed 5 [⟨41,12,false⟩,⟨83,10,false⟩] 2011 :=
  certifyBlock [ev c150] 325 1516551025420535725152361630125615415285746596306740355793059060556029148445684163398111221999949022427129379345902350644620709092565951794694443217183727628106626572230592945493140812841635666070702336298875633906249818443134517900790730971082292730736155528051494988199754616853279137852066738143839936972096714627837478826096463908389037221009084259289613102934186137660809851113329539781074220601644384433357788749411842079668264161176028209638920639151943374970983554211092205378204037193006254826973200036135082752275482856759881962140670639273403836091504674003389714840724754217095595334003371070885939191760442207778516153111275250383278078474966207374056628753722278890230679610880352485254708248047352725447082150268787860993461458330350130753791793364011072545972567090851608068906631696302865199254813361666255858503027270435689735313534369823625335962941015487314515230698293922895651394703647163701445430920836082068206200647786372074582332907208587659983206734595142854513234169056363866068112088778992822070376725352554455883332139245556508711861437397022490054726348224242738308953834599644483818945449067675974809459946594689546313144670208791064503267855609368155891836042677723808075812556089625864988893218410489414135 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c152 : Closed 5 [⟨41,10,false⟩,⟨83,10,false⟩] 1871 :=
  certifyBlock [ev c151] 338 161730922028035626104666798411822433829462589805129471498820901039319740535462195572311286113997240566208859592152816383561226719358353609873474568846207398243980756346745044297523066974700080387453179025683689394777605186760564871258398996648281084951762165982990848460269921687566714511809915325834364273013160183625017760916676767873539495183204869238235093341821405682906921026051993945187149937305026506786840830582864403762396838246469502328001006636383173150030841173375614185780503352278755774701658720329109376063368173722619800168383516126260193745623950753484989667737061104718944313354004877810410873720982755310471134667425949166513687899340149811822566201471747206216899170573047858841441409997502941492806597624902038645296552448665560216303344932504225630880037239026294019847959438705446522383868101382968160188834593729515604665305837519468737043883181966006880874602038174175303093930484778096364449230492379179926107023768500702226392102892998900246456306386694595641173492793315980864394216005929051566229713835288540661175957905956491711798577103167630140839253584535594216981772494389675347543536442742399735367965703414834840018185046707311872361437461326195333368807214771569143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c153 : Closed 5 [⟨41,10,false⟩,⟨83,10,false⟩] 1723 :=
  certifyBlock [ev c152] 321 1982081165045530702249681266346427949919330890589644246919665767505155731877410627021799916381117500894020517097857474158289835070079766256235643461846708081662848579129500995498991085272854568644237563643546457941654936467917608828576657462314151675492251528244073431321570384178717419723843161574536827434343959251623524497498648666186850064926082710039867266303773006636965781215658028095756495228048594399876913726072634337242152452795159146886793039023733959073198679385606323114036197206368164770722252172164276186500451767197464580663641495187429860896238365797268359245947252478635890653178113022962996349481400315578999801047681845651024171357869223646700472998831319696006921678722132024589628360697519504194915971517326813570568003432507095387923548653534876907026820605383039203804417713036030977438564797245108698440957699059624821523552568709276562817819972120857767960476438889134516955924687415708788748430100650255191132275447886948704918964377163340200368893025648971640445165407414341594267283769740886413010613696470541648954219707386599013912861209357334531101221674056522592756446121256504230391 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c154 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩] 1571 :=
  certifyBlock [ev c153] 336 4868310024170809322536236564747920123371679779944061089915219475204017996696515489983526800634945626725589318117621364988488192028516626865209473395162090761445005079674631899693120137637198237507826586277434264429648922233266580297436003514730481979112026921632312392727917406623350928297873416226674485065480100764473612434957349755581335384261618975263959494424076574384122063542160656885077740936569715729964870833872842696576657987023019620072143404045733846957436324279976396369213100735671460317882832451472907858332600728271728453986928236822602192406720382323859068545189515172447409811551116695133613360278055343981992794261158472678982027906184699159237855687677622949003846392122385818748323074478315102821158650578483951754049261579874858010590311117648582596160245375071752348091790493956240709756192933098459441493981831281554864151500693696657707766470596873672611692679794489209840301018115968724804671269729781909081711935278688630947257869169203542923138855687960616369924459808312783398041297317873280866247150350820722408644517421385428940303092855356019042600878493464394888944742942590169681283088680163836017639435305553644097023380597999292552777820824268372485619704146791596718476066445062905605431777144720307904948697620492547039122649460539139797629078915730125801562570702525920228104537044516512003945843778170094071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c155 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩] 1453 :=
  certifyBlock [ev c154] 319 127411679161640960512792108354133224372712263214792655404960926186144557525300608315100163050137909327609959462655631809422472518286998301965019058224331288429724870600243890539579939419657106741417569495378753535486423269116539295953935331553477520644269199456324140260171777197018966265500396358601060559851099820067175455284681520263680873217975277704576913506459636050929494142251061687975595931590898182380814184284019126048316549807510076004104361861882434543505352113729722086039170550724298759846607661992622798491741874365458788166790785881131285804754456628133225821538351356712265048451677045910952657390442707708183983309457657839392884234148941880034656920978113423323094430589947881400487345182347677757867523387378973023397602866339299302793307895219008437957515217977967342071235695127027589252759020202825578778938507715155384299977417277055753139500717797594588788610406156952185557891820655418910637246582384310282238274520034500909055588339301379720651047006852717028887186806391555386278474439171465550442658706813195825483513115872163334584417318256459681011707361510157421670434566583724920588973123149337058074919328397324429974230000836944127866688234348195901065519639740359494390767039462241095026105269411658666358115517948632197463881214513349111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c156 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩] 1361 :=
  certifyBlock [ev c155] 331 7508636515304878189821876500561765568329566532498929086751209742011115607078572620286370763671710411647741610111151076658618193574031898247928275613806710411195494608345147414960269756454571326392007395682270639449474975876880614310113485843649549719927822701968563668088982058402654591380420367168513626626374930521304814041563929775160021904826951364132330871838029219256050619357697627474855288344770103130720100274205449933085943364916371481739060948921494881724694694556914002189280601659350044591664403673767862463815572531856843840174948404674013388111137776191912045987928787436402056985651567894955880679953789567386851011593327804976448575145150382624596002848317562798681909823503793854947980401647382100310827395804167932520851263851252848495008065507620023680659662570633731189322877829444585272283297501019101779701296822399431056254352683527731397669752952783658143160367344779165812548781737916680463982561438141254938070024452285159657797827332217688542951197471540963123836404292843713317444555915480997989444581687112287287680020354822001010039103240302700592345282012989985631420438760745815589701193049842375913616036095558026669424900173590657748177296261623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c157 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩] 1237 :=
  certifyBlock [ev c156] 339 55587589953387798295086044339073243457506724671422264231291114193088170386708732972341683123208711411442403569805261860733261477212874763523364699457269990345182405055806406281132969250327900254600835634900056784397836552176471924941605527466484329609592090770330018309459243217403022236231726149566206464166721213078026622464278452325741601979195207511405684587252992158688855696941588156976719395535403268201997500725936330647902594391490709009677434131443783306530095827418191881575556555502268104259891406301663326236144232951488785620803083218438059740429185302341807125803628861293077761539834537796936706491128625258661042913651745074932387339292010884850634191768554254595503912910264502723075148000874720954137003898539337201612859374341324581768712192258752459096928809272560210366032128792388236721658003958283483993545931062250394421014390467762890344997987027848190886334341694451829099120361739400932609067731306305865047581444903339212931295536853695519171054042836076051859731627929131822193238592319535572199910821400930111360105200506161593040732447347086397905381895663966189869020979061768158250843237418516291417175699419099100478425556866505287889281819094066811667835085135160728058153545831167584174748879221593546856754169382586755469106172395989225878263903095389730540493708991385545453362004163122291346282568095151894572119518958318491085508069137133419803998037202605684479331531151130629779718647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c158 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩] 1171 :=
  certifyBlock [ev c157] 300 568056992311866273952655620460209728445590850858087554443212026115077007309987369739208692918062453912564787255909149932140200367569067856035763817912995516083119470492261091060325369050406648316130739158755644191969042899367731571981406220670314593682187109749997990338338569888706420915569108465493623387570409875676752618254210891881471048913203117268830941273167315722306530649564691751819410963077862275796682110782385324385331229761516831184601152456794537329242893451551287419975519686901497533194438223937889150910869550261670628924018092633965215836339708489380301952114133622354367268419667437120328611097449613886607304009783590432040796198159762404786423847829140127489315049617255918213541539092797258688800515767310341983872129054972990239539734707336487474146626899420498911865709704700663307992156514819147531117885451008047011469997366663702472448462346976500946821108548361164883207945235020540605298940286385547698422429761176778616164282439435646477410115925598324059666744956591266034249235114876112125721883141090067236855800734940987561514875871901708256941451357490299056982218954175626259337637724046015824375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c159 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩] 1129 :=
  certifyBlock [ev c158] 134 29609919148803011116473644131224939390690010596391662497746484410760760972698160941071198432964229102306031666571977067303953219068823237943156559001264408397420087295487565014026017233510888676544013815831200056584013034708970644876891225858439522803386381249370328642493060168159075315604820974532914899416208808804576989811904545972775543383260466104341749302479203130079279602243902157318247052087851211876023685386472036144231244214274323713975832634084171836016735605071945913269305308178936711893370818353053275641402887669861703007073545300612329836856181239 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c160 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩] 1109 :=
  certifyBlock [ev c159] 143 49269698654188332471757901669564395695497936719600079109129697373546153062491566300528044565484471175833331199066836877432274472342357207133572738068136384133573246126764349615429673918016378880101282138860875449529287001599840832527581292869181943695073061336192727352219541772087871725019569607478174735390665406691658088970338349660933068492450234805043947686434685950309152344451767721830573235961421352746693608866171613454075916793214811807089077307790721183012730636551639939457434333741357957623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c161 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩,⟨1097,2,false⟩] 1103 :=
  certifyBlock [] 42 272117710316104464591932941436103813866536376561067038015796404909516712169672846449924179181542897399230638301942693802280936942577518356843347110019925951685020233666716302437018307179894360060 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c162 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩,⟨1093,4,false⟩] 1097 :=
  certifyBlock [] 54 1083349051376277278530495795255934680693127813952179192861782973317992572491161572912434766504066688466458029673765656655220707027261967327802921105411310919639239502896683450483662220265771574530883154994979123257340 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c163 : Closed 5 [⟨41,10,false⟩,⟨83,8,false⟩,⟨1091,2,false⟩] 1093 :=
  certifyBlock [ev c148] 55 305068163671601842129882071502546959498636502017522099205885024633709772593274575006030547808677528740008050410693254794099572858584675713766060112494238225222345038977334693903864386215118357930965489025516384839378698901626257911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c164 : Closed 5 [⟨41,6,false⟩,⟨83,6,false⟩] 1087 :=
  certifyBlock [ev c147,ev c163,ev c162,ev c161,ev c160] 121 32860381482161011184652303355249317338843467154772768766005533542750419472788349583212120450695019814743743481214250953992088467159501768932542340861997676203941015554130661849534039899763586735457454704493374267462858130495057190526817299338552503276047333786740763613665716793637791838425831034894044251115886562014239944004270093310584003355612196882324179645717710354769782461879136404462518261705253221235489680339396954489905411514141175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c165 : Closed 5 [⟨41,10,false⟩,⟨89,8,false⟩] 1153 :=
  certifyBlock [] 335 5650420085074894255213799175718505002636773064957295039966108157402659008377834358025802810067322109954497162404289432729185633039173562480741144862902073471097404348285975641835014305664692607075475910168361463993247194556717842391567263402541190499105681762298405650262839685985839711184744076255689860980443920750954681823089403334438672115286255051110937761924881441501091958450142359611024080548401784509873514947164860286107518527553128000708915699008758707964401999625914593602466311824940662667990044076592030126779082033629568297220176396138796035079318236267252531678971187518442694034158659581334577849821267353666183537845625888798558626946683857240455397685925718373799537365938799039115220404123192627600284746243057079528544972345130808088585231986806278579740922738076816070332047858575377656074785944431737600142603408079349569231070367806139001953936506595403310610697228254158991252949691877729710461445476181381865937689460470287172162822858000906800941309609545713450356977637462403365741894962876479345233632253677738064324196448898297559326201005535968 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c166 : Closed 5 [⟨41,10,false⟩,⟨89,8,false⟩] 953 :=
  certifyBlock [ev c165] 329 319740005933843403486957390808199214217818731906036518490451131161243714918278344789963303243723094607026829719193287871508636767109798745771271431861190363265090990701091177097561407373346202589537854259158664588375336480992233342205639966109160244004883507124437569093827921698857010680267685527438302988927179765573318227613683909814087194211591289604379260173420331596955505633216685391753240684995823790655400194558107128009706995300235566910354419668205551918980989189766577552233994488003587645979018762250096877271233109188455433457145220445632371710818437168785752155292584137901716904314746764491672167588959944249275696595855077564622126788824616495570912953182363546100462247212406113484546928183668937653475021643058097514243430527885982860101765393619846121421459981860399397382281370415160719617039356889472220952159934653913689261165675552777235314532770260162987620678660313573024562295828137828735179243287971037035307123401180948733332445425254715410762872045861879250995758663243908911629177946615 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c167 : Closed 5 [⟨41,10,false⟩,⟨89,8,false⟩] 821 :=
  certifyBlock [ev c166] 327 9598148911780207155196372943853995921980741504979159017468817586432332814382436870621066276768347499729577097584028237716911456762532228920375969292942996049615219660938936774310575509833228297236635553297804739648775221017669664951477338383733693430071839621037341871868760300842573071564901375337826937214213614359648621208176368532796935462966566695256257584773172214039962911917796745354994255024196862305711000456744614308010262894031864224541552079606747854341416930278347590075061004065144821576008630895905628064128879409767875280648303979195426229478797048593062110886987240940798777152862274252284715081194525922562885842073737515862168980807390862438729264615435103018290697233777068611880876445336128653262268939450729567866485567836575434624746941327073251857641123333799577253264514316604177409005349173710168040594674512848396620924106906835126118789192690131555860569555370858129002102957633940769964209191793738984430688475807467015795791741383302899058686460532677389623579569835336158051874097126753665527 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c168 : Closed 5 [⟨41,10,false⟩,⟨89,8,false⟩] 661 :=
  certifyBlock [ev c167] 312 1960703181502507643419847721678347663847265109783174887398601294837179187652624236913319354217315691997098479210356262886888056527051246254278463008613030425492032849938230714882785401563103732642220752308619192364302944416314979789027831168451608803011084105270972978344190927220029523763919471266277312986177441206595288523189669611730991407152808121303580544903487213661882254031272485792107123843449275526050404522126054113096173628482787901959259914692583867099057686734704663143426069498706301731244292748242677505146674202718136942295279674542447148367769524925840888451105304386375928703412098504020095731936254611037889625726066863399649711078533896762547992943625141511569711535538311008938656145268201546347020626739814313411950821596456380572040193381014230414795470639616816088677604990533702550892938344583531661960329052696847457796269971896077131572142094028546881513611922220042201705906150357099160094567893285288991878541163534296796353814927008557787449888871654201131695151989472875106833648798606235998923693665905173507918176247906496275768354173525781682717741425913744512274091925399121607118416724111912769122034922343749705034823165979587393405657514487 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c169 : Closed 5 [⟨41,10,false⟩,⟨89,8,false⟩] 599 :=
  certifyBlock [ev c168] 321 27452845550615041337784415425811047688763789878898426428569922616010291026215791506064824221507020330439228325275818633671341457876885541560866652471371952199566435251940944112314624149525312944881951070608353150748673803766969910177673605007422317489916108753106016341146701920926460856340050021829639881270360941412285080851284778069943154177161278578498061291204558830990609712076565423319059351351841497737262325674596676415257133815909768056321707968102497741138438165526150482414722564653087516805586468459094965650260177084699209896829564678231344284000943552513472968691698560837055740128940640460759836414750108004954448224438695811347405620212134564067390473165211238043053774681443454290896214176939003704848323138114564757516284288155365297964325347788194269174256616868047325611514985974336380917968193673736273690985658716647036529805168127900750424904749296660847157263102313674064550415016268055503408498669017306060516995396530791964214419740882015343641383608733884819525667098023232843915959826344943498834347054270142140860118804710427953170976223084300482814216123689743124049517288251437054823475096094655633437872924403317541726839734033882247274483738310531024969231508337752214190030125025708965300030847309545975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c170 : Closed 5 [⟨41,10,false⟩,⟨89,8,false⟩,⟨577,4,false⟩] 587 :=
  certifyBlock [] 51 8049663433021186898086804447152489847068577265674368462195754094997309139537311778556724094932136923069243438432899337873599436243725613498812528543301531568805142075984310800500519093536426541302736892 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c171 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 5405715 :=
  certifyBlock [] 8 24518245003942928194849589459058192247755696372387788796 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c172 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 5307423 :=
  certifyBlock [ev c171] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c173 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 5209131 :=
  certifyBlock [ev c172] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c174 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 5110839 :=
  certifyBlock [ev c173] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c175 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 5012547 :=
  certifyBlock [ev c174] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c176 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4914255 :=
  certifyBlock [ev c175] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c177 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4815963 :=
  certifyBlock [ev c176] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c178 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4717671 :=
  certifyBlock [ev c177] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c179 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4619379 :=
  certifyBlock [ev c178] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c180 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4521087 :=
  certifyBlock [ev c179] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c181 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4422795 :=
  certifyBlock [ev c180] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c182 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4324503 :=
  certifyBlock [ev c181] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c183 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4226211 :=
  certifyBlock [ev c182] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c184 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4127919 :=
  certifyBlock [ev c183] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c185 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 4029627 :=
  certifyBlock [ev c184] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c186 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3931335 :=
  certifyBlock [ev c185] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c187 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3833043 :=
  certifyBlock [ev c186] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c188 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3734751 :=
  certifyBlock [ev c187] 7 748243166386575138660109687319846208089007553765879 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c189 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3636459 :=
  certifyBlock [ev c188] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c190 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3538167 :=
  certifyBlock [ev c189] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c191 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3439875 :=
  certifyBlock [ev c190] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c192 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3341583 :=
  certifyBlock [ev c191] 7 748248875377431033091364155079589849721411030999543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c193 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3243291 :=
  certifyBlock [ev c192] 7 748248875377431033092631805698707545335861295964663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c194 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3144999 :=
  certifyBlock [ev c193] 7 748254584368201856932156038842585343316406826951159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c195 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 3046707 :=
  certifyBlock [ev c194] 7 748254584368286927525153924077568882582715033969143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c196 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 2948415 :=
  certifyBlock [ev c195] 7 748266002349998716388930510216173861461972245012983 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c197 : Closed 5 [⟨41,12,false⟩,⟨97,10,false⟩,⟨373,8,false⟩] 2840911 :=
  certifyBlock [ev c196] 9 1895544104452935023396164673508429202397857369587382186999233372663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c198 : Closed 5 [⟨41,10,false⟩,⟨97,8,false⟩] 691 :=
  certifyBlock [] 329 12265547457031941386541665061511066737608840401728038137609584024033507081903298076032486786765702447000784716229921231308066541661943269248368025876332844162318913379928033958064166192801166501785982818176068111337046469905724510718625963815575501176430750900457468000889368464282514370234667725992692332423140560138409841271865753238313137537590958264773650193792480629819739534935694312016320675710645639722459969690227537714161075683885491818082399776377135578571284094497082596102651287159979726123087651706195296133866122144542443147785787702682909355586418936102971261161225597936756938048921008801458692026855925308747526665804198968630409351838099918564894834904332997856604119821125115952969249419497120623086414073011294906802775618627468975758161037807528196327042637067800658799022958218221615734240149527662733819455346097699804674764060641577959607640214499994362039384059283403769701136764920304 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c199 : Closed 5 [⟨41,10,false⟩,⟨97,8,false⟩] 541 :=
  certifyBlock [ev c198] 322 18650636746801265990059941061233226133139994494062525733497596060641191205261998598153545680423288371112772008586503098197507799050023033585786085371522346342842917274907782542531360546128728383422560744188212944782084181515593552183112015898781718427546170080107628954801618811122990735553429962173003278300706601557486861321907797995739954442694988653199632412399993895460748402654531583905524960424509479607755609700714211690004971559471195627335702352956847316495132523078102079242561305446688676259275851737392419935035265360792232175444560156491537645100502140611190860845407379401732874075811152956451231601797607824585685707464517942595753039701662684206767347142457984845836288902375669609058092695997733991924103344237297192436760510315225241898865562138725876069673409175192363029168958735004580213104571242481477787252417630197541419121109074423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c200 : Closed 5 [⟨41,8,false⟩,⟨97,8,false⟩] 421 :=
  certifyBlock [ev c199] 315 1561986052135644312780018340757652761325848530639414592715958785446651438724766153034050110068165282816986309116613727562542409088921012081226139636549435981117973218215479892303202368051797904863381840189014451469143164127758020342696265482138165503214941813230891034724374487421421422876555560008147614855950320121968181749252879530145326189201474796984248109384825044002514517187284722263822467577661355995057582783102446618947387672569272035273943227626844231434540778226100979953691610238589705559389276155432467452287867976313125470135499693263497349598611970994856885217418701524247774629698182216921730539994504270319871349605098395076635580056847918509796408643243891111061949348665158952571718037858893440860058649641520411765646319506078622477875579365719184608200153605492809880740238231747593072109507143970895716018153958375688089743644097898872833991773259991019358941189192979226745094270893564281741158166463379562267003926127672879238614815460367068073726399853995309258338216411639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c201 : Closed 5 [⟨41,8,false⟩,⟨97,6,false⟩] 379 :=
  certifyBlock [ev c200] 240 1179789696435226838860605765631034011457581699989878024989774658760391371393708768090139911866049050653796364102671988672122496278752564302519060108705295028635590020137902162168041637205659213849087113424584846250505386244248022771515591677131211013537270263300502903046886375651006896061612575046057255199249406169239109878446642380417177277603075214886440712445100506126947978155991313476640289161813477104178121075923422712248031384310208395428013745375530751047476753068677284906043775480585065769865855042605247144717580670675347882173199185774517660750320506381992089066111096297576846891503033918142038627328640421072378333423816925192938220580685017246658686671843830277539426264969988144619145745763776077027693072455032933427775294032730164248408321286594360104221737365795320593516431864833151376941847727741774600954197462240593612124346703850215888955388955025854670952962413791878195870417829420720506087583212062813210306500583997177377817079 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c202 : Closed 5 [⟨41,10,false⟩,⟨101,8,false⟩] 569 :=
  certifyBlock [] 338 1012924989875680891823889383423510471375523064408521986313367316138876466486169345313263906592779797986298880636530890722252462960499113058207566457255316020420045711380590632177990026779507164376876472405539758980879628380340414676162731537377651411527176630966000636274880197291824496590075269218435813033539115807796068199223644251595759965112011068647642011373951829437270774755042728834418982481407587609476161328042592379835153934127200809486215056961925090322995772010037905644944158038505782120614686287217649552411887233009664860345967730326759534249994887432389155633525655025906253100828176895957713015659269050562885678194250603631493861248384716372814900270637588299153508825375490995934862451110513895968412018860031434428248161845862747800469910351402902281587416787991415429804412626476488258712665129808277523514060769293856753275445417108331842302443760177773105989275514544738076463057826016 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c203 : Closed 5 [⟨41,8,false⟩,⟨101,8,false⟩] 421 :=
  certifyBlock [ev c202] 314 518946302927717846929248039602223117207622879083908174952813653167643581019651524848222141202647269972397257333432094600076727788405698558359765861097506325972543516596628431237602585371638519946617438530304276933534377080263943024044109366515153239903800594774413989024266272026149055944461050639392495772246996754676397843049602397242452986009267365868182140743583030146077882858248097959032035848218709424119323930123983587940081886427805717679409104853052768506778059684038841742041665813199935476860550212515261594260226369576389746515665858096220086595787808144801000054718817877108875107261845915390276454947363965776063427429107795385703932929352712231319429129294914881020457934912973117602245072504452188820556334339519875277189935605462746143165721969742720525200220888196061307261032781461238324750414132376402492461284158901235544769688527667703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c204 : Closed 5 [⟨41,10,false⟩,⟨103,8,false⟩] 499 :=
  certifyBlock [] 338 4686767522508145263536019061621229267897373291124146922989126071432952951497948504743734757339832765718674131019437576549238517589983054593906219048437904704135369433922377930718782764596044866395447323582243651442438800055959148020379159663545148907147756956438624251038887227385060052077842959005248465011397378243667590542373186002386636871543602841933242090798594915769164678246897507127269568111635613324717684070883743533984967843510476525930617854541428608256469915574748089017992881403172564056418665017319087952350072749457236475207910466070679565930402477594843335997414477629976806398101255594658388189771121939885452340123062422064724502747714045368775002151763265958917435136223074593613934301994407703071626698894657362163666888855600570477163135264655176357139160584811387136652797372571969188525730685126681290360461510738486734858722299320426118608213780025060925389451077010397864115610698096 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c205 : Closed 5 [⟨41,8,false⟩,⟨103,6,false⟩] 353 :=
  certifyBlock [ev c204] 331 1222817909578870776799459518827551394245893849468488727940630484174299407837789670024606713450155024791133113810232961712154351071859765541974310484089135647897219730342340038918108199987506958460691884972411417139326491669355477477938865367457230187209816547144279950157612568141731481145737505261909283234361279770960586730744932155601275858407437120924014658334582309028027867016186419466378840534296316816085937393825026726396070368162226056302035421665755041578717791126008211726590787396911976365850279275398748846274557312007952335370290681541210956392275825113748135656488190021318571675307462630751485446181950223573342566340893833268267444346400722476327111129946662171055338845308563765317851669715642578988276592693979065978179689009803666332291447403773905096946641183453573255236181086083113987033770355749904352948586962201386937519691706660802065797860103414723107847481693270558918072608953822083036955646800724146212495002213515767 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c206 : Closed 5 [⟨41,8,false⟩,⟨107,8,false⟩] 443 :=
  certifyBlock [] 336 10072572502021715210450009705691076990903240061946630566757411518416771580497278134542196526017188513412161378708320000861198956888201372751655958300987595184983014649325618313180886715859793339307542950041551485851022382499654753960411790330305812411755149539310928502800563310715292076712804840243466390680357233587927486424253647359310190681639086416127801119388000036961650871741619621492011752507555665232834907310948453770839349848379323910471594232004931248230750198068643279951585138473251800698551627257286433920569572013196096672006594040743986875425549092918769124734368332321736286986471044461295424947295743104518069432372137283073031611787574176686420051655074998061392852358308576982255102990324663551400999101104181787950967810276025100325522166526644935639196804120366637831104314595495890442761234612422239268654644694737256952636564882411183456752 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c207 : Closed 5 [⟨41,8,false⟩,⟨107,6,false⟩] 293 :=
  certifyBlock [ev c206] 330 28028819956991980187543710079478100193701618085470754253427866908440644193688409329090026166723727194962336410470279362883304075162242601597861082082326705555359787914892901705224227517313685027942271980061645612761347173540024261380138103204337232452584506082667295580850634367025252674940349300180841974199730016108645949569037414127476403810224499678839027122095587983506598593782693942762727167159133895607235188321490847998345535469349312360261707339242947011841111822679714910580495885862195261639287513259349163313793073361210306858764846185273264891551970869068858418430482189714334565974694263752032343774694478504869191735965380249934103265968714195210488546350550421293577256634877519082570747688572237157424324124682551019878269378156338978522126148450020149547990386977028449297131185940814593282085882254444442296917136645136891654375831043538365103516865010554416450560487006808124365164196704627989382706818247935581767399861698203414180951753973079179767 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c208 : Closed 5 [⟨41,8,false⟩,⟨109,6,false⟩] 409 :=
  certifyBlock [] 337 304347056515981623170254094402141746448182517078951931047589565321840201970013498495674635235129373336110629472737775244514836797296272940285575397286867666042580664134566176926167161315771614399723552503662235971008756654474180768882930383262209717292369127976050876734884727038563549334881671126090340076738778936475988789582358250807540814316402785777680945165397148707986829991694685190216723549455679658405242345095802794778804102210454502686248027742955297837565716790246485795134591498557102600135430123045820277271921063266418274592224063635851048386255889514146181855577112171234553700155230421355151400804313453897826762620960811860806279243628722823712261653307850350221388279611162701370198235307590949888741471361405767471623488173819236334034852366749057773394076033897640373278881321512109598951379361858041295087693112753496494431869292366280280291741580410904944 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c209 : Closed 5 [⟨41,8,false⟩,⟨109,6,false⟩] 271 :=
  certifyBlock [ev c208] 315 47305454322630810381663250241319947384304982541109935492334636481436207370843836078155268681847586995915497534748900181848544839409210981600821023497335996963289345156892943984053487122073609709365614220577529816401451116239604711220701878436105843643423995888120090793015128344199920667890385424571338911848986177287341612253348851279718101738389321888871770871093337082057182343099445432163438148406628833824646143405352464875249181312267726965189472828936579685440864121505103087509440376650134770430889188836074933880019886102541073935959315727408088707485193932913665186089757809944229344199754059422547392076976619217723447741913768312617236512386731460881393854779893566489193861971248046123784485885026127781393811292285954379947619283356938326833714465203787819021763074433013601881038318251053102818652097884810301945296515044818458576553673833189277425947950540075117482463352957977681855193207021717059784065250425720210461390792968286183704122137898150527205879 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c210 : Closed 5 [⟨41,8,false⟩,⟨109,6,false⟩,⟨263,4,false⟩] 269 :=
  certifyBlock [] 82 260450514877267197056758590663739277088306002839856992911124501566424553601073005309756175733438496344579103790030781568877053474710297167816874582525462615535243253436382457489538298200640204693447063305313991962177793934914412038110565518007220209171667385635225022542277743825970034312692326499259967703956956660268061421534519716659196 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c211 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 2529149 :=
  certifyBlock [] 8 24518245003942928194849589459058192247755696372480391164 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c212 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 2430857 :=
  certifyBlock [ev c211] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c213 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 2332565 :=
  certifyBlock [ev c212] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c214 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 2234273 :=
  certifyBlock [ev c213] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c215 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 2135981 :=
  certifyBlock [ev c214] 7 748243166386575138658842036700728512474557292995063 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c216 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 2037689 :=
  certifyBlock [ev c215] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c217 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 1939397 :=
  certifyBlock [ev c216] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c218 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 1841105 :=
  certifyBlock [ev c217] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c219 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 1742813 :=
  certifyBlock [ev c218] 7 748248875377431033092631805698707545335861295964663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c220 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 1644521 :=
  certifyBlock [ev c219] 7 748254584368286927523886273458451186968264769004023 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c221 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 1546229 :=
  certifyBlock [ev c220] 7 748260293359142821956408391837312524215118507008503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c222 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 1447937 :=
  certifyBlock [ev c221] 7 748271711340854610821452628595035198427351002112503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c223 : Closed 5 [⟨41,12,false⟩,⟨113,4,true⟩,⟨241,8,false⟩] 1338159 :=
  certifyBlock [ev c222] 15 67149526131776299503844985269093174352661348300672846971914931897558469060356802780041367183677082266122357563895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c224 : Closed 5 [⟨41,8,false⟩,⟨113,4,true⟩] 373 :=
  certifyBlock [] 330 29591524033975555574893120570762053891860909597090843495027394071647562836293344195669776489934629099026828684579815444368508153899113540269187270287343235570405518818732913736342280225665467712204450460026856245576169207956785266792163760972790927745756876250714559318742141600262082351501772849444190928335424885494133476111468567573963467262300654376610630382936619077505143014254149067099866172663165643468539638948969936888124902216669938247411590635649158700203306191526632181544384000756266743238067133405241823162305144606807890286709831666820396500191588562202587437771306699340339681733133209975040963413083709611375783857634116180717829695642555082106459897382035062355187451546018391066824604145210522857904926645851018724039946917383192615712877159268655052518174070614562988031634097596401812795252687337194451424 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c225 : Closed 5 [⟨41,8,false⟩,⟨113,4,true⟩] 251 :=
  certifyBlock [ev c224] 253 12515547247267150456271362070601341113779746633866630249054856664433564105648872817170282934689774472157460385569186421829881853186606795259602502750879659884464254120452909320512053498695461561272840357779773162602569620468376075354661405177304629087677677633677805227142772118028455889350429718962199401916695028476692189267522696536199952852779042701659381466959176991002019571601585105491904641008463945060043213736554470691365453513174563969344566595708838451540599028880778793949612203924697627363639737629152122972519265182947912261218878147334113259210261641643012265086029990607168076435721071989634894487753262390774641698098696438946646444203088187573737379456257874929711454409653373342614555275946422490752335935377702832204381738467944214429063654349933702178289628233713997535901907124727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c226 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 2542201 :=
  certifyBlock [] 7 365350320994003537220501742646965268965873072124 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c227 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 2443909 :=
  certifyBlock [ev c226] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c228 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 2345617 :=
  certifyBlock [ev c227] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c229 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 2247325 :=
  certifyBlock [ev c228] 7 748237457395719244227587568940984870842153819955703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c230 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 2149033 :=
  certifyBlock [ev c229] 7 748243166386490068067111802084862668822699350942199 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c231 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 2050741 :=
  certifyBlock [ev c230] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c232 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 1952449 :=
  certifyBlock [ev c231] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c233 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 1854157 :=
  certifyBlock [ev c232] 7 748243166386575138660109687319846208089007557960183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c234 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 1755865 :=
  certifyBlock [ev c233] 7 748248875377431033092631805698707545335861291770359 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c235 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 1657573 :=
  certifyBlock [ev c234] 7 748254584368201856932156038842585343316406826951159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c236 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 1559281 :=
  certifyBlock [ev c235] 7 748260293359057751364678157221446680563260564955639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c237 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 1460989 :=
  certifyBlock [ev c236] 7 748271711340769540229722393960279888844014479204855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c238 : Closed 5 [⟨41,12,false⟩,⟨113,10,false⟩,⟨241,8,false⟩] 1355445 :=
  certifyBlock [ev c237] 12 319887620742690238330868956707064024654806592006485039014008434859674621451033775551013367 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c239 : Closed 5 [⟨41,8,false⟩,⟨113,6,false⟩] 373 :=
  certifyBlock [] 332 254189255929446008115192863093615750526664254600635419104393992323661126439969830365746229679797810316420349253730013670556899786612055077693876724767303439002600314744220218514445231128717504732581441778997697406790204890167674476412368588530077216982019686830200235878896024939230179464843405309467044794071682789238715857165927739249520562989300719992791427700719721999138637025782208878668361734884813436209078306807583383343071421642757308685819250069112349032723250508812933817920737615049795842338901898710126229358470971007303831197653419512397181212880688277424767410128129850199203051331082152895234627306346794279919122900524876288214828334092795897637932868089988799324832614264234908374480113979054098426786517688507878451752634031553150046104479087607365751343149778383058368838592403571784776952397206876800568643410915808 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c240 : Closed 5 [⟨41,8,false⟩,⟨113,6,false⟩] 251 :=
  certifyBlock [ev c239] 273 37460977242057144883616884195173685934557104952363124543878897178683447351369141859400653181521349066474740244130026073628097713278134450214999134779777456020292228237443550010943451475528949971954652269205722071838943722906503471069354191810609713338542111695814498638516320253457148408565313874728141847746721067987785859675041393559593888955247018610153113139018517444922853122278045283954505913025781892913704911232019517207430181243168384574672538466567327213654673046976667932989400842618752240202516139771710161569805751339772558717740964165042976173978261109445263055298816879384651775007216635243056045534465457414176867834010007952520571036567154969346031712244032046130931387860557244423931555816905475970655960744415759458865394432478494429601968134687288289198328515267989312233454917165906462415564342291402689340061158289896782656767754743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c241 : Closed 5 [⟨41,8,false⟩,⟨127,6,false⟩] 241 :=
  certifyBlock [] 332 957214181981437487001919282424177948187677442776454730452830934686279070605382952507196399435663415355835771426578158625589226133962402232595701992372919877917363423818062670689398164327329792931277793603064279649290940493015415467780073865360897236839194001690570053936983137788943898211448669340681378651777688613337144990029299077055269950936150579653605104698032491559070556135813240888404338168449276156015936545740547132563194937496086010288441064315015996263008697102406722664759400118034866153768700001736417716886351670976312356654227269841523541811133460891052753658913846860394187564968756203164600056734688334592320559875036639093438064102552204197576567860819699867479908665711379926560470837947481875798889006454138924888394365138231733297127429615746657115473490124908893665820589183804619513528547753541275175891415722916938774770272 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c242 : Closed 5 [⟨41,8,false⟩,⟨131,2,true⟩] 239 :=
  certifyBlock [] 332 15288775242786907180291999369579340443314435650419479712020932168288288110595770200008560804812528098019178232426899002580508088095429933121286370475679127696500821672607505577291199521635699299200141798060217967247679727396629232457400508096507114033164646607356224973324672583170121646568282020351861989157389086500113929182611930654887530334410843984715837208998596672326782605626145277624395512854669010322949873325761922538290723328764259357585616400871997403544473572340576153774199426246286562213465783122373202319033555980404915460145008501632003012877208506000558141069099186652062611480129404255149063834673990671603525079694740835710631500383359018511855301488643309669940269142739137870029456540415863138533851753089918037777778494053568325794349501917226565407482521052191363772584911266279490220869627986544 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c243 : Closed 5 [⟨41,8,false⟩,⟨131,6,false⟩] 227 :=
  certifyBlock [] 329 1270150469542794723733914847137159481193286049364635827647025669985470628596464143129696045622762998147009610512819061779749606712905216997918779071239550879230919638446778608290975641296190707143935604320956303171968762118805727076960128908196359632333291494737620714392194668850004661154818425630882911470280058077673077315313959201276328625665000596619922227606046924963772710925746349019668755123865711478243982122881233590766147007549349533629679239795836393960231961744500338973561593076843965138894946063861091473777361216689762384453631910771963469333143679986612414872801178985668403714567380796800457040276680196760513229667971348913048091340492374881766037696959690722674010925575968181165194557723099673749719320367668788718111360995759168208133420003960150959818913161456796029737369972504058972758301701068776229272895125246131537244777136752 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c244 : Closed 5 [⟨41,8,false⟩,⟨137,6,false⟩] 227 :=
  certifyBlock [] 337 1943612315864634440672473886657512768501574718111037005861257290130977513966461934883335632826209523627603256088816560106629449410237348547793389810410752112195796081695276863412643656149778868708087340672104473517355516228650139483381213310821145940446654498047179105158201843674955681031754314157913232071696647050558631732394054399120659830782192484699319994634325289886176900027118429686489032928158776019471553838797967319791819768351121348754134715487145957950322680262740323706379425758415988310514432585031791377032828950956298448005808494577542189443897638275498138306278074616769003970733924220692357497022792895845091454196320084678675930066442458892124398200718444487078038336528499090396296527949480955088874030893983236774597449872348613312720993363322538440356730218586566372673747109383079243352793584 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c245 : Closed 5 [⟨41,8,false⟩,⟨139,6,false⟩] 211 :=
  certifyBlock [] 337 28471630677947608707453702481488206077504408303674223265293994131497019667150709867200065669254122144680358022017695939074733745096283872854938757372670620206053264547629200243786736635147727079482877558981263624215484772479151897416247123815677823319076063760382087459796126337745140184888127809052609849805297808251467021877622751605904809777197777855464018613311913790195116604066725310995226444321698029383515157952239230583149538088857048204223322876435116957089691365115545455528478581463839641171550762875855566777269174972700467822463227085587042868784122264660954126086297752218650396700972336061600471950545877518132691636795739433494470342458510609096468351883955428189848353296521060288487471460887905544109629050194801118551312844540318332826400036465044892333642519751066368855894964414061008752069571296 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c246 : Closed 5 [⟨41,8,false⟩,⟨149,6,false⟩] 179 :=
  certifyBlock [] 335 488366961519599562115452858316746165951763068240268365710670146263762533998048852957392514104202049925029338764091059316779539527106076561781628120331283567985813480199851300562550450145637166748324801980822441286777409046103956537911505875716152442749621103771001600364056049136481810961914346343674463977799399492974532240401239819730775381139268173770604981626557296571056402977848169599722289413876173144764196547615081092014372697597888046602846484955367642730235436928321376356395183155199916039055951896758627845958660930256408644036207488728553560991709966256533129056112678913340219387765693191252645923666521015647482479003393918732066228385394439914730156508941018492794680636858991388906427563894640829292413305812307928550474236067553500000034466395338238788104279193982102619115265780051589565914189816048 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c247 : Closed 5 [⟨41,10,false⟩,⟨151,8,false⟩,⟨157,6,false⟩] 74771 :=
  certifyBlock [] 56 50479464588597671610245108934110974998831215078056770593806611800569250263121978405448358707779491925996615928328557547751294895637637995908662391171774423359055871592919378263916396006728180161125582453742600906748 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c248 : Closed 5 [⟨41,8,false⟩,⟨151,6,false⟩] 181 :=
  certifyBlock [] 329 2507078494684008356128709045731928871349437754093747845370581012258519480515113474691242387177689184750864901397149116655307887838965338497258937851853142627521115538224444112721004044904897972516577530111931220583271473935313976781666639636931021444418194586290575876805512639113330737092690983387953632317216456279258297270825729738691244644467478157223105412027541654895858868607180839375767539326733945650987593799164589031312584352349042897099412206343334000357823495992344453926416710272023165584721287547052787979521465998130961162922308507708904749275554638752260404470691229163288755308096261635634612985803578529828981256534272568594637607355972608643421793283776104742069625900658610450168145842770999777569486945945278364856492696131843208060779325325742001320319672861061509204275936 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c249 : Closed 5 [⟨41,8,false⟩,⟨157,6,false⟩] 167 :=
  certifyBlock [] 320 2898018544462284210997523139708182331011384921084798834067602039550052931596084447296990594779605941523222438584416872451006206940270864407887389123417901685627566310678597790332849758450858194675406956229129108251819129563086437579551961780485150643047941785520641752565328369188137171416554780125153653618591727502785201438265084124434030336080540919620882696128201934519129828830216078534259856894712743722414664509964858133351174887939257417767080832263423195958637510166103732676240440153760823899586920317371494755933642391309771831048919733098675772992745933847531118827667848306188050636773918645156582697089863169294427169319339585780507830581630337038140712916164554944122974301919070529733309946260523812453467791560395741974641572963444975225068128537979105044009879691435882738144 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c250 : Closed 5 [⟨41,8,false⟩,⟨167,4,false⟩] 173 :=
  certifyBlock [] 277 3664978911045707427287400556071390775343317416576451666770511274794922682778401682271270243228311210032080515523833006491811862036262210780342540149751524003335145734926222574444141994447732587137588686715749287628293792939990402934562021724038357765527926208616785759453341018860077065350464802204580193940419324153167690584693004796242717719888105206427592897298167698811483211229570677459171828062722846533297376209094358181664578684663736660226096273784553887282687006334377143566833812279268860640356247436761105872625274794246098761006852738202995093663568475488868669143032825870531443800483085734924256581023854542308241413088102804225254832140896 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c251 : Closed 5 [⟨41,8,false⟩,⟨173,4,true⟩] 179 :=
  certifyBlock [] 257 80688635312311949282417101112616880922510325413414604877120153054298352327086085374818668555561044015542859485765456859493512198405256141871775411251190761546125869530378397997664872139684580799776133009324890097139996621538559765284795689309964822142900140883635212009256491682667128395169779839850830189447352315350617405487523936170532250258180978902080148515487274043591893495112001098164844761208018942821603173413413625557029998653417040679219527119092923467015724408705357642534710140680311534311408236618239404828363923340729622969432300767131338753283078435552586242294209976404800096 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c252 : Closed 5 [⟨41,8,false⟩,⟨179,4,true⟩] 181 :=
  certifyBlock [] 223 34331338917593447826300528239512595411607796866606270726936876514489150687278632974952340331870872723887661886556564453332018666925644309823488321223949782804575994028885357494426140471818506609741517491553873378288856604783673336334614153748484779290086391239235951266657453044720978234263756931427488186660747183279536892520511485776846158847684806721830147502410225991684412767772427867531206004354560383808005029210592968745325400584341549184361922251066041201219067401857435498144638148583851043863513922695648 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c253 : Closed 5 [⟨41,8,false⟩] 263 :=
  certifyBlock [] 263 79933535320913020045655925885406299452198407207602575829570651772051916741842077809710002316977991016356613468554788383556187077537130531132166332881297430625514126050384801397029698399471670323834725890143983568866153157715169768269359045317272344975345026415076752818127323460699895450563960156084938023548907142226806584244144575945448896331310723946770125382288080621682210955449819354550055839883101586226922084106311737000463665510372859197904996166107493300499621632081564485167581240340621527190786116356032 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c254 : Closed 5 [⟨41,8,false⟩] 239 :=
  certifyBlock [ev c253] 323 179998425232854339045789546705111300549709002187556290009053366511639294460556872067152722765270237002169456720948096780483267072156384963983223365408494852450357963869125066139689404190043770827413081429296673456698115197867975221750410890314508035815457687478887113592326967099880930645878134305365643343849764374238047789254477041054434381519085922908576155933968345278547900527755729544291246002537302864497038540298288217343130085189972890272240035505293080448043540245811051838397982842265650453715783790340181262509627262827137659429166560769965902580785120894755525445565040495514441523921631193896404308866950833362031654937160089973185940071727942826523545330230163530394664189166071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c255 : Closed 5 [⟨41,8,false⟩,⟨227,2,false⟩] 229 :=
  certifyBlock [] 246 133157487279346317600160093669422613571885501088517741075972537401219773013809086694531885887548402473631552431413842068327686719923804459351688775723758047407219750159580727623649519656872516966012620079399854426286001123171179164025737136938049842399109508683341051653417395688280850125599378467947409783473610396605904093077630986565986380978258344892897937091145374965650565113356332413900994526081791905003047439860743730221782820527475650177499010066199008408683584263615384389373101915951270634490703519883429257466174096341374829758403174443568018693711537291694228670240939885168 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c256 : Closed 5 [⟨41,8,false⟩] 223 :=
  certifyBlock [ev c255,ev c254] 249 3101609452473030130991661001519482967777364258517105610327502291499509961754334814190994545536487292374831343047182280403430699812836880046716152066785205705789737403882522498610043750262023993118461142730766929321837339604552006836303147903829006196166560990094010239804729522360977968278174340637396602430408596733036767732943757618035999444370207025909775389771574242580700021044925116525124102043247030065916698040156127955970561750833345180587094561786248911459588206764256663025976176394355634340122879549719270980162071500758089793336777962151401026138707957542527929470808927679731945178103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c257 : Closed 5 [⟨41,8,false⟩] 199 :=
  certifyBlock [ev c256] 308 11593855915406726239645571538687196328173673021894429096534936225110121334986093387558252055366900686948761410027939874323322809459564469103877446465682424180834861837663598156573907122722240007124773370606987324851448933646750030213551501218985641933524587618704944853349415970808449799656415777703142949388207409823581913217408954592419490006516805356110767701317621805673520014697169104127078498560080949967726409886582139200724334451589409197316935580760328725127726499571135913793856878567834420580979137470406051131830505483309028113280313673733201168969786303381136107822783815830376792949302481184703201024624287991787623852735303345848515126752335755239978988295650146977283743431331231181832695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c258 : Closed 5 [⟨41,8,false⟩] 193 :=
  certifyBlock [ev c257] 334 110588278251870246305113736606637094386945134471306655861768116664825506063507195936287287203553399274151053897419139844192750161317162202673959977354119872548744352577557280470860782765287405850698203470727170265321592650261347344467038666687300474875435868160990370635931008749097230556481118608044533947795385389085140116679146120730308554493976394226941142837313232330318988107062130542782002964785312466944571505091547136815242156955583867488959489050494254312709518456776712744436761471028404659925879907459204963752080470470892051716104120225676130894964200594975163584772698252890549412603097832577429529701197330082170728864141140620387509866346804268287956099416010358346411637738873799117456509682975521303142245327280076392569622425396606187409055520020058131958788775624835575 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c259 : Closed 5 [⟨41,8,false⟩,⟨181,4,false⟩] 191 :=
  certifyBlock [] 201 12946197342245380762373387302817972398306604535089619746979440608814759561284234247085467663520435470150824184410681611174130771711872366049810376786366567105453220092831313566061153191580011233354758838637139606371571437264459935293728777524466368890615236319296141042812447955871507952594034582934638324886784743315783884308310765190429752033381699101009773392835190910592883413738786488672584607773946294064714045104807531552337603490262382262301943728982060307809759456 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c260 : Closed 5 [⟨41,8,false⟩,⟨179,4,false⟩] 181 :=
  certifyBlock [ev c252] 225 2393092785726653047963267431115201858552240666231717486141606355455250595009596685992607655847640627992528310701937514726830168897050783156040393549784749154693830628148777007059920935672188590657990082777931977840876976465200537129750356452663639931470259024217684167550576685779359262400249841094295627097433095687197031543266559172682960584094990877954963098283209782394919862881078688079074229446423026593921113751520792998142998119392263258847684045864451594950443116452402145442534516858467883956329011681779937760 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c261 : Closed 5 [⟨41,8,false⟩,⟨173,2,false⟩] 179 :=
  certifyBlock [ev c251] 261 39455143171929364879532355441975420047466501707504155871283079504971177048166099720991693432973508453083211229644246494790398058545976080622984628027379734641460216603413035750627466737430583860289331432266121567965849678848056155723620727174257103914880187538635328401195742404470359990651017835593670301933204293137797416211058188261351379304358625254403674079202737915422095077012800230695798660466738480170255270672487324677428550795231352923829389498722548894482238277431359340746753626868082023344054389736828346096894646060444124879453266737654283518250911536104063213516829257955070638758941684320 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c262 : Closed 5 [⟨41,8,false⟩,⟨167,2,false⟩] 173 :=
  certifyBlock [ev c250] 271 52256256374412396428086821528406265890318129451604232626820287163158369102302850466526907818938854871281320139106409070589028637636691747819315264872636193321638339778931464395725028238555316536467356316043095693765764321252945673489242252528434012680953617756877368242151125122340683513047287157316216338302422097994579505772732857546913701159791753295956588914705221198108206907997938710631406418472674268771952665037992315199528272339950131065771921472165286502026537712659044694475832488342450224097721320813308949641543029077658370359755660763072410612167804923382400105615475070324816409499734287204906506946401916360734588509086286327 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c263 : Closed 5 [⟨41,8,false⟩,⟨163,4,false⟩] 167 :=
  certifyBlock [] 269 8146543754153996975384426779179209271387389586654628753768174244748017530115212995261199915670365351770398972893079542561534451544334167047695718443728780863288654363605239358113877224492213856032413552159273825174610414562998703496310275927934643588099696267653257414655032460062760347270000958233826012232415370892054253013268346915957121978970496364358084940670061911409059888983563144278605254627059007543789205544926238446279517252374728594141319680829606531001240660094662499826717142762036577378470983294722195553818411784974668697339248565966434614787353753569673206652909220318415525585017095572549176407482406711819166866397262245901762436415264883712870667293684064 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c264 : Closed 5 [⟨41,8,false⟩] 157 :=
  certifyBlock [ev c249,ev c263,ev c262,ev c261,ev c260,ev c259,ev c258] 208 2618972679183151299143750365132755765330666175211579605741798448937406715120282676805293095340818609553146800946656833779887794147492888840892193270610731496175227062582928275848905397677092576172147485590016742170444016931614847210506063377635920569551551944129909313487588477753896469529510470223628347775567233639545305688919245030013514131196170593560535000298211735724618080788194566905138735998188715097353323952457811013218869896745655302834589528340587140866546449714440393114450916060416356685081157748214468087 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c265 : Closed 5 [⟨41,8,false⟩] 149 :=
  certifyBlock [ev c246,ev c247,ev c248,ev c264] 236 7589888389442842515477716070892098301217374920581989712512147725363065887275212846590430253932900497356840314708638717037082075659072206529331392156522593597631361009623673185854572087164822223163267006520482254885042439215873172088894466795918808127551763893465488564393739808097614640685036133224983057465180149825817465214660628799636034728339121275729125892605231361883614880827891836197166745173245599910248101393207042993925631304313461095279646929907930888515945538616024443377291587761506458297955346219019256171933660849582301502534109566012996847006466623163390782682416848833998033811217149064222965526039859778413962076140445156557502845955618151810691063988815096950967428890467733464251352511784428805170666025823875028103605340086937675194383976269598009181293065294408925658839872670519391674099703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c266 : Closed 5 [⟨41,8,false⟩] 139 :=
  certifyBlock [ev c245,ev c265] 247 304003347525884186714090249218846580463914697846341163700627748610143477316000055929769913280280357871346711733602215645801129742688130355631456325241484775668415863421523381143315479987171210543171189538261650946069465928000701237154283029512924339926432638007221967701199829681388583753461692936578343068521794841921044032729197088052676248475783028684017552754542950348263743049498644980435737605910546576403719600514374783150895473315550593028430191574555988627520916025245207917003544668307659046416499470894931263015129624305814594266722195363626704338280625896447457733641846066233373974474955333815348406115106070907969777719134065025115725170250282698463961895964617489087598032661989334473085600041184465460932784833959033082879694397671836059589369841301087674774022821169000801271 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c267 : Closed 5 [⟨41,8,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev c242,ev c243] 277 25756813437959643287815405021816817520639728039567392677504620991595987171608012882565291317432172028819045503676301950913139061029361644263447964719154540675178737474737153623729390793196376103362562325044148429006646363876454512151598411488414994615930003468740956199132427742493526318126482439128986681841475211214676075422388583694007563651827519251532980657516454259467760530034728245264635648220367217699282124303293649601585045512622834844368737230014297475110863983187679823503846872358824875522474379939811640017984542276017199116004568678263251391657272502273241906708852122450907680401579156938706428610338366330495184573146105057751071073523955669131450933374742453966739826807077467501778209492314250623812772329821188913730043154866223042323987292351795234023760736705845222607221953502645206740313340898346066495659003305343504807827052636603143012845267024383110915348469831000934145637268484972611151823863 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c268 : Closed 5 [⟨41,6,false⟩] 127 :=
  certifyBlock [ev c241,ev c267,ev c244,ev c266] 316 583813706662139955565437890161447921678435585098749409350969371804873595257726183007080506934683961953729083590139068989020390913988576504429389307672508229831859331953367068959550530750245871265908459302150741875769745396169490691101489634655133354510933895131410273283025746772577032929003221822035114136977797728865435662049380075765110327792218216654805161414773458789089018743788662402770738746694596097752236107624526401549218101286883398547491597167361078676181465452289409665958484744967029155001384193261321552213048679043885647652230391451904719679516799766056974256283647664408936448043049909978669711338864282859901761750263323711922099052781633712694547618757523242676185834910056713229621565468878030167018284718167272803537938792123564023520228463464628968183858402149571579429779976688772869958589840171482514347138779701378989219245073554003242748798457728199016625657697018910505201870109713889375455068427529720650617029586144442035540130664713989776381632743373731124575927776054820291153342230232963669454945486456300888943068677958886116001302112247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c269 : Closed 5 [⟨41,6,false⟩] 109 :=
  certifyBlock [ev c210,ev c209,ev c223,ev c225,ev c238,ev c240,ev c268] 277 286920512675502800639010137574056802357480997905921339425307068497482287692004043520350999699212647862373816495547869235359355995768482832049011729627500295576374471956949124337601775865628127727971343126430192132058266016184823185779800760305172494754603699776612836424905956884931232877555012683758759964869650748203135092910968689684864375795793858633057880148144219909720360733829365715630018784991800503128431615264214835930515606659480304137255878801512255112008427861064373035177589336702592101885291131199162209873970915584617860709593034359655635641304286388975649009346491682974413892014170448875351344388865595308384996829285007308054971776687981973004445919210529768986005113773218254200034098820748293113026594377788612149641176981902386777892691394830395434575713107694683058964883830230046597569213305384439 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c270 : Closed 5 [⟨41,6,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev c205] 272 74874506158694198676446210605854247380132543236550610618078946428577795532527069695945686276058122413132248280529635884061687618278305996083106457448054513895200921817452737409515809983073906145708741931688635745269760142071084640944300681140744740089789698366908989748370685057926266335932866017855045758655841648142443514536697131117661971580040805117305639737471077966286014333753960957620070899273328118494108056792443538228201680187063458512624787147962975959596942385332337191694070705399416742393717520915990891482371653696252213518783294313174103162720793717921687319555904091960492804855348174557825122684446274547455015690535946460987449958660840990490008548916629596807807237872550876242992811363541496428464056265590415227506169106177983238114170961642226995427173985085594247616374219200743668879702285740420734286425525205928914963999908708277569843572948514083291187727369007463516007534634767780072261868834667731632964787261845872060629495 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c271 : Closed 5 [⟨41,6,false⟩,⟨101,2,false⟩] 103 :=
  certifyBlock [ev c203] 322 11430555205326509546639893818370174740283829218542144145503786669984608410161143211016043637486513195450619518234797845063260180154740550783501921613266204060609755588910023261507701421927778225878376850909805591667309698165905106382453993044575246283154559764492735613198457276364719637795647387867207180483814104633838169835900616183214026158136876017582836435581604102640652342174549702454856578363447940082318191344764880687205092014469467367673341742739434192263721225623432283101554297228040288545761750580516487498303437361727930913683917627928866883667437043103336604162363124021024142533829832922987829925271813213006273333525263733364432186592833156487148447273276822347886679123349527934612576945449373974796673014622502972892848149016244124059091629272610244825653643468630134731662894593166216651678599337196382409953771968477259368699851925444369740491470827811799007616841765032070383477157653900088568959559749200617053264187363993971255674965758562254509057833056609083884313478199393944195210011362935488864994864035714540468382054545366791321287179453415811212226407399927 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c272 : Closed 5 [⟨41,6,false⟩,⟨97,4,false⟩] 101 :=
  certifyBlock [ev c197,ev c201] 168 1534395055942360495204322124274856254179814120902712970427258822996845429176303768636938475625426264022174777579033242290704431495152928366666801885646747414383592375723394041454419042694943866695808969678146674882591035916444206348422453967082040200223176859691886571859288593528258213021135555831680600307152931219752068242052676642306202145028212369900861386058714955403531377229186345527687317353130135400449871719975255222510587201907651911022907222829877799715534527424525951991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c273 : Closed 5 [⟨41,6,false⟩] 89 :=
  certifyBlock [ev c170,ev c169,ev c272,ev c271,ev c270,ev c207,ev c269] 244 2068131291373235078257585076888180050196818999025332455491405073201560489843571435801656751871727047549547212955366850086140607456412875364372602179140125587062032675658235156403362612793932705082719184034247244350696806393122468722416265857358101781263529262197276938527416453476471621714428443327522482220897073504329818709302697424355470285427785668686133344882183577608867934152037936646658229554842702203121034626569970443442889834236731810013656847150301211289516523502879895989956468634957878086979139149473829761218030546897678473960209104631530459602283155169412314068988736758368073890948245446870532968024976988141506294388733873604525990083050503300449866076355599707208271270213549657321702771771996486267108501469295541159173408590215660835239595390600839586979650729888952584081195189521820347314233573253570962116804429685151040949211459517623243861938507691149308085595639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c274 : Closed 5 [⟨41,6,false⟩] 83 :=
  certifyBlock [ev c146,ev c145,ev c144,ev c143,ev c142,ev c164,ev c273] 78 5191363348876759963144804919335962959658014844458494341423879239347344833786267903159291325035538942990334923617285405550883074387964213911233488040249832244847337888243001363356675650677164362612266957555343552970138015330256987334755041825321419468279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨41,2,false⟩] 43 :=
  certifyBlock [ev c8,ev c18,ev c128,ev c274] 91 6717858633404326985694782942175547902711885914884108444114556539268588058574671285891473902700600510518991424348912735056221599246077044137925928671088191188387426214621464379819407745622001805841857929432593588798990012666415725085974266304549239701650613556035131228110359336352308305846528993322999 (by decide +kernel)

end FivePrimeCofactor41

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro m odd card lb pd a b e n3 _ _ _ _ _ _ _ _ _ _ _ _ eq
  exact FivePrimeCofactor41.initial (p := 41) (len := 0) odd card (by norm_num)
    (by decide) pd lb a b (by
      intro q hq
      rcases hq with h | ⟨qp, gt, test⟩
      · exact h.symm ▸ n3
      · exact e q qp gt test) eq (by decide +kernel) FivePrimeCofactor41.checked
