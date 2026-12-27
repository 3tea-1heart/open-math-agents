import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Six prime factors in the cofactor, least prime 89 or 97.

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
of 240 bits each. A bit test marks possible near-integers in parallel
(mark_sound), after which probes_sound lets us test individual
candidates. All calculations, including the packed sieve, are verified
in the Lean kernel.
-/




namespace SixPrimeCofactor97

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
private theorem pr199 : Nat.Prime 199 := by norm_num
private theorem pr211 : Nat.Prime 211 := by norm_num
private theorem pr307 : Nat.Prime 307 := by norm_num
private theorem pr379 : Nat.Prime 379 := by norm_num
private theorem pr439 : Nat.Prime 439 := by norm_num
private theorem pr487 : Nat.Prime 487 := by norm_num
private theorem pr547 : Nat.Prime 547 := by norm_num
private theorem pr571 : Nat.Prime 571 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr727 : Nat.Prime 727 := by norm_num
private theorem pr811 : Nat.Prime 811 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr1087 : Nat.Prime 1087 := by norm_num
private theorem pr1699 : Nat.Prime 1699 := by norm_num
private theorem pr2083 : Nat.Prime 2083 := by norm_num
private theorem pr3931 : Nat.Prime 3931 := by norm_num
private theorem pr4051 : Nat.Prime 4051 := by norm_num
private theorem pr5023 : Nat.Prime 5023 := by norm_num
private theorem pr5503 : Nat.Prime 5503 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr14071 : Nat.Prime 14071 := by norm_num
private theorem pr26839 : Nat.Prime 26839 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr48907 : Nat.Prime 48907 := by norm_num
private theorem pr57787 : Nat.Prime 57787 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr125539 : Nat.Prime 125539 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr142591 : Nat.Prime 142591 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr1669 : Nat.Prime 1669 := by norm_num
private theorem pr150211 : Nat.Prime 150211 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨1669,pr1669⟩] (by decide +kernel)
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr1069 : Nat.Prime 1069 := by norm_num
private theorem pr352771 : Nat.Prime 352771 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨1069,pr1069⟩] (by decide +kernel)
private theorem pr11813 : Nat.Prime 11813 := by norm_num
private theorem pr354391 : Nat.Prime 354391 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11813,pr11813⟩] (by decide +kernel)
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr739 : Nat.Prime 739 := by norm_num
private theorem pr376891 : Nat.Prime 376891 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨739,pr739⟩] (by decide +kernel)
private theorem pr677 : Nat.Prime 677 := by norm_num
private theorem pr459007 : Nat.Prime 459007 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨113,pr113⟩,⟨677,pr677⟩] (by decide +kernel)
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr701 : Nat.Prime 701 := by norm_num
private theorem pr492103 : Nat.Prime 492103 := certify 23 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨701,pr701⟩] (by decide +kernel)
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr579883 : Nat.Prime 579883 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨127,pr127⟩,⟨761,pr761⟩] (by decide +kernel)
private theorem pr773 : Nat.Prime 773 := by norm_num
private theorem pr598303 : Nat.Prime 598303 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨773,pr773⟩] (by decide +kernel)
private theorem pr857 : Nat.Prime 857 := by norm_num
private theorem pr735307 : Nat.Prime 735307 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨857,pr857⟩] (by decide +kernel)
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
private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr1973 : Nat.Prime 1973 := by norm_num
private theorem pr3894703 : Nat.Prime 3894703 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨47,pr47⟩,⟨1973,pr1973⟩] (by decide +kernel)
private theorem pr71 : Nat.Prime 71 := by norm_num
private theorem pr2129 : Nat.Prime 2129 := by norm_num
private theorem pr4534771 : Nat.Prime 4534771 := certify 13 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨71,pr71⟩,⟨2129,pr2129⟩] (by decide +kernel)
private theorem pr2729 : Nat.Prime 2729 := by norm_num
private theorem pr7450171 : Nat.Prime 7450171 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨2729,pr2729⟩] (by decide +kernel)
private theorem pr2969 : Nat.Prime 2969 := by norm_num
private theorem pr8817931 : Nat.Prime 8817931 := certify 13 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨2969,pr2969⟩] (by decide +kernel)
private theorem pr3041 : Nat.Prime 3041 := by norm_num
private theorem pr9250723 : Nat.Prime 9250723 := certify 11 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨3041,pr3041⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr1195723 : Nat.Prime 1195723 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr251101831 : Nat.Prime 251101831 := certify 6 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨1195723,pr1195723⟩] (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := by norm_num
private theorem pr262209281 : Nat.Prime 262209281 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨127,pr127⟩,⟨1613,pr1613⟩] (by decide +kernel)
private theorem pr149 : Nat.Prime 149 := by norm_num
private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr1394714501 : Nat.Prime 1394714501 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨97,pr97⟩,⟨149,pr149⟩,⟨193,pr193⟩] (by decide +kernel)
private theorem pr577 : Nat.Prime 577 := by norm_num
private theorem pr12073 : Nat.Prime 12073 := by norm_num
private theorem pr111457937 : Nat.Prime 111457937 := certify 3 27 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨577,pr577⟩,⟨12073,pr12073⟩] (by decide +kernel)
private theorem pr2229158741 : Nat.Prime 2229158741 := certify 3 32 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨111457937,pr111457937⟩] (by decide +kernel)
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr137 : Nat.Prime 137 := by norm_num
private theorem pr223037 : Nat.Prime 223037 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨37,pr37⟩,⟨137,pr137⟩] (by decide +kernel)
private theorem pr17396887 : Nat.Prime 17396887 := certify 6 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨223037,pr223037⟩] (by decide +kernel)
private theorem pr15100497917 : Nat.Prime 15100497917 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨17396887,pr17396887⟩] (by decide +kernel)
private theorem pr89 : Nat.Prime 89 := by norm_num
private theorem pr373 : Nat.Prime 373 := by norm_num
private theorem pr502628805631 : Nat.Prime 502628805631 := certify 3 39 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨89,pr89⟩,⟨373,pr373⟩,⟨8011,pr8011⟩] (by decide +kernel)
private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr3461 : Nat.Prime 3461 := by norm_num
private theorem pr1391323 : Nat.Prime 1391323 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨67,pr67⟩,⟨3461,pr3461⟩] (by decide +kernel)
private theorem pr141914947 : Nat.Prime 141914947 := certify 2 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨1391323,pr1391323⟩] (by decide +kernel)
private theorem pr39168525373 : Nat.Prime 39168525373 := certify 11 36 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨23,pr23⟩,⟨141914947,pr141914947⟩] (by decide +kernel)
private theorem pr2585122674619 : Nat.Prime 2585122674619 := certify 3 42 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨39168525373,pr39168525373⟩] (by decide +kernel)
private theorem pr7351 : Nat.Prime 7351 := by norm_num
private theorem pr11016462577051 : Nat.Prime 11016462577051 := certify 2 44 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨103,pr103⟩,⟨149,pr149⟩,⟨7351,pr7351⟩] (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

set_option maxHeartbeats 2000000 in
private def banned : List {q : ℕ // Forbidden q} :=
  [⟨8011, forbid 13 pr8011 (by decide +kernel)⟩,
   ⟨10303, forbid 14 pr10303 (by decide +kernel)⟩,
   ⟨691, forbid 10 pr691 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨502628805631, forbid 39 pr502628805631 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨571, forbid 10 pr571 (by decide +kernel)⟩,
   ⟨30103, forbid 15 pr30103 (by decide +kernel)⟩,
   ⟨9250723, forbid 24 pr9250723 (by decide +kernel)⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨2922391, forbid 22 pr2922391 (by decide +kernel)⟩,
   ⟨1699, forbid 11 pr1699 (by decide +kernel)⟩,
   ⟨5503, forbid 13 pr5503 (by decide +kernel)⟩,
   ⟨3931, forbid 12 pr3931 (by decide +kernel)⟩,
   ⟨547, forbid 10 pr547 (by decide +kernel)⟩,
   ⟨1087, forbid 11 pr1087 (by decide +kernel)⟩,
   ⟨151, forbid 8 pr151 (by decide +kernel)⟩,
   ⟨727, forbid 10 pr727 (by decide +kernel)⟩,
   ⟨86143, forbid 17 pr86143 (by decide +kernel)⟩,
   ⟨2083, forbid 12 pr2083 (by decide +kernel)⟩,
   ⟨10332211, forbid 24 pr10332211 (by decide +kernel)⟩,
   ⟨103, forbid 7 pr103 (by decide +kernel)⟩,
   ⟨127, forbid 7 pr127 (by decide +kernel)⟩,
   ⟨811, forbid 10 pr811 (by decide +kernel)⟩,
   ⟨5023, forbid 13 pr5023 (by decide +kernel)⟩,
   ⟨211, forbid 8 pr211 (by decide +kernel)⟩,
   ⟨307, forbid 9 pr307 (by decide +kernel)⟩,
   ⟨57787, forbid 16 pr57787 (by decide +kernel)⟩,
   ⟨354391, forbid 19 pr354391 (by decide +kernel)⟩,
   ⟨4534771, forbid 23 pr4534771 (by decide +kernel)⟩,
   ⟨352771, forbid 19 pr352771 (by decide +kernel)⟩,
   ⟨1395943, forbid 21 pr1395943 (by decide +kernel)⟩,
   ⟨4051, forbid 12 pr4051 (by decide +kernel)⟩,
   ⟨991, forbid 10 pr991 (by decide +kernel)⟩,
   ⟨125539, forbid 17 pr125539 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨1424443, forbid 21 pr1424443 (by decide +kernel)⟩,
   ⟨735307, forbid 20 pr735307 (by decide +kernel)⟩,
   ⟨487, forbid 9 pr487 (by decide +kernel)⟩,
   ⟨2229158741, forbid 32 pr2229158741 (by decide +kernel)⟩,
   ⟨3894703, forbid 22 pr3894703 (by decide +kernel)⟩,
   ⟨262209281, forbid 28 pr262209281 (by decide +kernel)⟩,
   ⟨1482307, forbid 21 pr1482307 (by decide +kernel)⟩,
   ⟨492103, forbid 19 pr492103 (by decide +kernel)⟩,
   ⟨1394714501, forbid 31 pr1394714501 (by decide +kernel)⟩,
   ⟨15100497917, forbid 34 pr15100497917 (by decide +kernel)⟩,
   ⟨29, forbid 5 pr29 (by decide +kernel)⟩,
   ⟨11016462577051, forbid 44 pr11016462577051 (by decide +kernel)⟩,
   ⟨3, Or.inl rfl⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨67, forbid 7 pr67 (by decide +kernel)⟩,
   ⟨2585122674619, forbid 42 pr2585122674619 (by decide +kernel)⟩,
   ⟨459007, forbid 19 pr459007 (by decide +kernel)⟩,
   ⟨163, forbid 8 pr163 (by decide +kernel)⟩,
   ⟨7450171, forbid 23 pr7450171 (by decide +kernel)⟩,
   ⟨376891, forbid 19 pr376891 (by decide +kernel)⟩,
   ⟨598303, forbid 20 pr598303 (by decide +kernel)⟩,
   ⟨41, forbid 6 pr41 (by decide +kernel)⟩,
   ⟨113, forbid 7 pr113 (by decide +kernel)⟩,
   ⟨26839, forbid 15 pr26839 (by decide +kernel)⟩,
   ⟨101, forbid 7 pr101 (by decide +kernel)⟩,
   ⟨439, forbid 9 pr439 (by decide +kernel)⟩,
   ⟨199, forbid 8 pr199 (by decide +kernel)⟩,
   ⟨1886503, forbid 21 pr1886503 (by decide +kernel)⟩,
   ⟨251101831, forbid 28 pr251101831 (by decide +kernel)⟩,
   ⟨150211, forbid 18 pr150211 (by decide +kernel)⟩,
   ⟨8817931, forbid 24 pr8817931 (by decide +kernel)⟩,
   ⟨48907, forbid 16 pr48907 (by decide +kernel)⟩,
   ⟨14071, forbid 14 pr14071 (by decide +kernel)⟩,
   ⟨579883, forbid 20 pr579883 (by decide +kernel)⟩,
   ⟨379, forbid 9 pr379 (by decide +kernel)⟩,
   ⟨142591, forbid 18 pr142591 (by decide +kernel)⟩,
   ⟨139, forbid 8 pr139 (by decide +kernel)⟩]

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

private def small8093 : ℕ := 6928036647028174361363437913080694530590180096480632531982290650055454858705338406910898290061791333001413692145143215832343806942552909925212730615669156739181086016210538615212771809274642993131209056069540476033017070155037613441663907488070055342475546658982430272398687088107179638779815198745295416623689162935336494869773
private theorem gcd8093 {p : ℕ} (hp : p.Prime) (lt : 8093 < p) : Nat.gcd p small8093 = 1 := by
  let s : List ℕ := [787, 809, 811, 821, 827, 839, 853, 857, 859, 877, 881, 883, 887, 911, 919, 937, 947, 977, 991, 997, 1031, 1033, 1049, 1063, 1069, 1087, 1093, 1153, 1171, 1187, 1193, 1201, 1217, 1223, 1249, 1283, 1291, 1303, 1307, 1373, 1429, 1439, 1447, 1471, 1489, 1493, 1553, 1559, 1601, 1619, 1627, 1637, 1741, 1783, 1823, 1901, 1979, 1987, 1999, 2039, 2099, 2137, 2207, 2213, 2333, 2389, 2411, 2417, 2441, 2543, 2579, 2671, 2749, 2791, 2879, 2953, 3001, 3203, 3469, 3571, 3643, 4001, 4157, 4339, 4517, 4663, 4903, 4969, 5107, 5179, 5387, 5437, 5867, 6133, 6269, 6481, 7019, 7517, 8017, 8093]
  rw [show small8093 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small624347 : ℕ := 34027529362957010569465058739264025884481365695630889334580947674744256368266478318299242314738987084462657300964699591356920478621418274808141962759214196714647136793018372600464865251769491647593489
private theorem gcd624347 {p : ℕ} (hp : p.Prime) (lt : 624347 < p) : Nat.gcd p small624347 = 1 := by
  let s : List ℕ := [8219, 8783, 9613, 9811, 9839, 9871, 10889, 11353, 11587, 11807, 16573, 17977, 19913, 20747, 22157, 23053, 24223, 25147, 28949, 29399, 30593, 30853, 33181, 42767, 50159, 50857, 57529, 58367, 63863, 86533, 99089, 106417, 116953, 127997, 161563, 171263, 187337, 193261, 208513, 248537, 505493, 569321, 624347]
  rw [show small624347 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 8093 && (
    Nat.gcd p small8093 != 1)) ||
    (p > 624347 && (Nat.gcd p small624347 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 624347
  · simp [oddComposite, composite_false hp, gcd8093 hp (by omega), gcd624347 hp (by omega)]
  by_cases e : p > 8093
  · simp [oddComposite, h, composite_false hp, gcd8093 hp (by omega)]
  · simp [oddComposite, h, e, composite_false hp]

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




private theorem last_one {rs : List Row} {lo skip : ℕ} (len : rs.length = 5)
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

private def paramR : ℕ := 2^240
private def scaleK : ℕ := 2^180
private def weightB : ℕ := 2^181

private def bulk (g : ℕ → Bool) (s u W a n k : ℕ) : Bool :=
  let d := u-s
  let z := a+2*n
  let t := d*a-u
  let unit := (paramR^(n+1)-1)/(paramR-1)
  let b := build (d*(d*z-u)) (2*d*d) paramR (n+1) k 0 (scaleK*s*u) 1 unit
  let e := b.error/(d*t)+2
  let h := scaleK*s/d+e
  let y := scaleK*W/(t*t)+e+1
  decide (0 < t ∧ n+1 ≤ 8192 ∧ b.top+h < paramR ∧ y ≤ weightB) &&
    probes g 240 181 13 z (n+1) (mark unit (b.packed+h*unit) y weightB)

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
  simp only [bin_zero paramR (n+1) hr, Bool.and_eq_true,decide_eq_true_eq] at ok
  change (0 < v ∧ n+1 ≤ 8192 ∧ b.top+h < R ∧ y ≤ weightB) ∧
    probes g 240 181 13 z (n+1) (mark (bin R (n+1) 0) (b.packed+h*bin R (n+1) 0) y weightB) = true at ok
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
  have pass := bridge (w := 240) (k := 181) (L := 13) (r := R) (B := weightB)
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
private theorem f0 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨101,4,false⟩] 229 :=
  certifyBlock [] 287 95545460717503911417996854077495043928116374080282835773903841929893219433695118327530257837225951028281471476125392379862271570236892768707921948567790684047752199592101343549583559599859228933004422967084336397727102526214580376435536413324459911413105952929374402480248225163768336567423183679790939760652305954706944504421650382277396388439157525080763353041089690998366725220722167572891245278596244616021602061273340360142097731710489775098715652232641672136835308106471787940629282300991491960742956213329280352955850622258723627694895502531720778035065328060361091495195036729208343991680877939380551207852102537105713842567661086640651569335140535060350476491572970011160800 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f1 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨101,4,false⟩] 173 :=
  certifyBlock [ev f0] 294 8980236394986283418344318063995599132393142257715060912936404080092306664471076772735544367079909376410440075743890516458850479856449700637540024777861636825406596274718620274532134090667958237666536832691838454503705620589898202138559204816826279810298798151721710797066778511098005159164921393449676527032236982739301187957527422604100598562120722356556083991979573717030779393733188847193387209480369681407995525331152683171928857562027751295204953657447153618846385185093385176764818443950156155154729267070457845538357419712659204273162698459893648739575306220024257734464794770048774960214068642292147578452589966862697448746791895969665173522412804089802671048836131151383874188371539358617721218472045555886315004682656340554323901576447990969007571447 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f2 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨103,4,false⟩] 227 :=
  certifyBlock [] 284 300602467929920752631249194102941633337156336579285821101946892134697901040571492521360783997013640520270544228268777726361657665989677610397967298012969935282252065858872610457532955936813092988264415905146758794497885604761636213492532425194162947041175721846055250120679221314487736464412706482436287879685716513365115690882035222026761712057651604159415861227116171713536392983570427443029726148137383175445845009340271722490206065690967694030816422256998415749882671084968365526189079327615606946187608894496124439988729882569151551207154497271023603379553696146517638427262332223580421475582440681807338307659297962947705481188200281377455267153881381988740236604128 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f3 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨103,4,false⟩] 167 :=
  certifyBlock [ev f2] 299 26142029129648776224534022161507432969051961669631837600805739295899512347945903715963227062309728870658199633885300977337977548483427053076917968973592573787064767050995670567329887746513009466436731701658189571172574810010726512212540547503207279845758996507161132387416766600549822820054350262356223276993450786503912368688140476434665660193451888773592694438249766607371374008198720141432561485976274851257014795294659229863379314661106644627603835187986027529191702164245812643839586552749559909181314488662534119011385908887279243535524273711813557216344205223039655250087866721111584875060509374416848036478404012906002406486088943284314902515220655622396410018850521772540541520621259896113353454475063162951189389581434048670305348185732848768592210204220964566643775874078165420995300062252936913453559 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f4 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨107,4,false⟩] 199 :=
  certifyBlock [] 294 156680099300304985968990409835551919163011667551195074778734874990002474378250744261086651662704284718316862153242450436628468624302224142479743659025284025091952083118180418254034866583678090494869478338739978573322819527032655112724304508585049466634680121528017228833214415175590175198562645569065850374187672278837844956825158486235944986584195784736514033414745636797742451110302065607163479135662793990647904336885539992131593085750647617467873040906426852820902122566208457733325186441676284440134922545322772608917374291043933239836415325455539264191860650627820907094236527532568518531048837210647808024978583571150548011572537761961287072884386014854975159531653228533039472 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f5 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨107,4,false⟩] 157 :=
  certifyBlock [ev f4] 275 189860458078168557768095331936127638868785276992447429462767043545069444514222504817132558005368934014093742062376004799126753473748120558162029545255720306715217732128209384605726938152841061383259416149521768817361528110824055560153134051673887054794508450194885468533257540299694613089812248155171052866899330655785645819238629383336748681930117005138066213923106887392697545056901082315125141270240084311638267537345784995633048987319317566483145231809398456538088845632808659952219355398364289956731986284843344739436215513311193967884499060927582602549530695216888776882761499398212975197796999109884943490001127980447283494570742086837837644132543860272117609591466105222155257507731548814640944692298231 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f6 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨109,4,false⟩] 181 :=
  certifyBlock [] 297 5007744258789384858085402043884501906771311242806792234693271352398427541992570717993204068230589266823851502216509374892265943247184476144171133470817660712801056950174260503352100886379246674961935160320775875695069479785533951910771017212911758534002774898164447025448623700743604309397736759405640608192764179593760853842063562572356635110067290086569498492393320489086321329618534721288442813383374169458174358041055420379683786614811083729799762334228659562118033498266485966091344612133274862242146893015230932333353282967056469990086922243592143489601967141751157766612153356585692649036085377419822519209416490945236410934547630076406274117319412855550132799219709732643757097681461534360405203402992 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f7 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨113,4,false⟩] 191 :=
  certifyBlock [] 275 27905988796394199352504266812267864777930633852835676870964674466312296181869026905171398177547370017408122076530749657425958434668837439183898452962056371442073740012886642550132333003776391953620354041129424900162099902965203589315112768327728251099425762889945650648728516994154397251992754341701277292373352604735403976926684460816779601224189293748083853520746890042752396444782716585386959459336496467469607535708383832815567692015868195943446668561242406773868248169015456877730583930155261225672095444596385472600650680395846939186199618802416169600806309301018424129006363105433948450551234633469901338631397257588818288 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f8 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨127,4,false⟩] 157 :=
  certifyBlock [] 286 63887132739918095335581784033247373651368162155812675886341051549295901774951477317674003082458920906287093072359216069037547278382028159792975611401388578369221791862932024779672247244117690230194083432043980765017492412241911640712331697588958920244351205851133825475005571753344994729121236030942747478594129732319741538163015210538328411463429345086409793528493211343352350141368336576230383348988367601074848537582513996034584651058755778726123975569864371793876742189929510620131236399481367968309675429388520910047947132743087063957667302465247453236965980874270692727233290154456186628664510279619664561352633219959737698580930987225099158301399968891376 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f9 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨131,2,true⟩] 149 :=
  certifyBlock [] 282 263517281564331942037264051481643487535868159383427231196301905402116965530200993977844607043943653729035843104598114050707594788432492590910173682952844140034717075564806139937936909815719076680743539964938454298249449091229183783919735367347434777211183951148015572660283437960722420947277913126876346266061622255772441568499062902866562593535959585457527761146196636325311481274455111708354407526345545323654971619381239914827210509206553521171388432528840964439641696091666594862750826114804295945329481899236245962623051201354605820709699810817718039068384136050435702085377687195239204307476767328130012854113996070342613671278710412499971404128 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f10 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨131,4,false⟩] 149 :=
  certifyBlock [] 291 1305089326301748546256777162344696766277727334406518648439416374015741933063555300871618079685111087012820579056046412241562199224487173533655100945430122211415144755226289643185941664241689391579831106441256615062485574561334500069470840709297707575492156936210127766494431088150703934249860752197291097222605891347212534536424807118206551892987486962531955904719844056932582250039005341523166314789921072283405122926299023102543123869500244770382281884508602912074207604486651762413342581884737496994726439463726803428154542894615822134055901790664829432885839899282371851036085454385284629729261244774591773068510841346723670471188062754159408392209548048311360898429951865184 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f11 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩] 197 :=
  certifyBlock [] 247 969042649369550626503947343599861764046446469621414481875088843945696093160590986984895274884334164044348258624399798435674199032180809126100422573783353595435946597999966547246734298664473721064611029409642060579908291443720888358858632768514103784681297241821466843027069977175727613882688255766603497601038451273436525588493337099565249987208775162383544001380218697298413724681682091090025236169954907264749536246739854076421611630156690783609158873367880385120 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f12 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩] 179 :=
  certifyBlock [ev f11] 290 3179291033445471781063056817219760584281065460731370561234121911541010595853499967835833060881773873082837179490433521305511281225502912659995862038973508751522631744835272410457510230145142361659132498127715888406806819049085465365637849910578713592707457517808672465532763881034020739593705570293184441825519939862412452289662853933070573398910446955101540667427815855813398891793902832601490641894901391535807116285594737966976493108776928211033565492561006180158473396017206171978025046751330948427444148480386372891062438011028994429575914912767143561367897494742787773739407334071668768609758350286914039 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f13 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨167,2,false⟩] 173 :=
  certifyBlock [] 236 77755724124349010027436347440845158615105976755154523292732684019384259963962151866146929091644760804916906735279966403220998375819207157200738943541466281592750758077165280209579177517456040719439744759326578575441690026243386524863748327086083382240526819210320086022400872706232238418133439147494124492606259573561465729776569655037527099538586523537880968396160600197454206597938867756177618336933653013769229606411146273957352081444320221602802993474306449017140652362270529308271373387500854300278004670062635800832495031972704 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f14 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩] 163 :=
  certifyBlock [ev f13,ev f12] 244 4402422906320453372473607312419509420487630416790512660302152066442530283843496619848173194919061123302467246131939720177529387924139662069802675342446998379240301409907654526595648799860628682064510191017671592623911822048536727356221579811624449060289555055428679939697142522597407017089068532692953148230996216818660196546786431264057852880885629538144311263631805150034474675862464085416221679447545457618441899367470761884302975079595121205455657297498158236939936599449832910858874599877273971510825628804023130022659086492301209668803391274222583 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f15 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨151,4,false⟩] 157 :=
  certifyBlock [] 193 88407000849055565478182714879223071382892606497345163462209131155966841011046090356559012990467367653449713772790454849271932744668381100105820777677714995343766318878351528022020081123673031058579697914788268663579753009015396613330200380866374254501768950724908286915622780115701567659974489403725293381994928531325408078065092019620401158874353426099022118568090628919286993214660218754360075787455250919875986786020371557965837843415536 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f16 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 185 149670826016171489799269041116917980755127403658292072109136297838833061698112099979316617974361078455126257933778443485382559586522992999276455642945203538367753020287194143874166619921583766067938029894327505329103084897716348341226125876125429774114844848272552727355712205722014147477162770758732896122389394777186949902168832689833662399802980914777734637839914073910693145546825010095319666309978019081620516172640 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f17 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨139,4,false⟩] 149 :=
  certifyBlock [] 242 15675694086432742031032603379091568647014060245441196765131075553239918332645033959436801768304220304785123101924500444811035564655050544851496153397906257102096811490933912404797818516569284741221973564263220228192429626988892053064467058732247336204320310297073041573622207975825060621626791081857639427523223399401072891071192623813008997815878176241740417728149104819084956387637526856890369459950509254896954533190480485270849689094338477225440921079283761136634151249284210648580405830419924156318798159299604971363516536451397271748381721653856 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f18 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 238 11952441833015827143148569240459218085862087818844431161871934080322940010153093742161419947104585875491857491214011008887968096636813436913550805534278081027440689471116401762270431058734854075245038420562940135325469106909303682602460436867914076280592815043884292381759327968962416937454875668511670454837186313095174686425048311642113389376754637317447356240307406085908526887786266246337699737890407793065540166126215865900703297401531024055624768536421146930559606567526931459026146561447319315279879401628952590320434266458327999898719309696990442080 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f19 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩] 131 :=
  certifyBlock [ev f9,ev f10,ev f18,ev f17,ev f16,ev f15,ev f14] 272 59828436644489863454856442723436335552993776024617090717061333078915531853919934971652901348920795397964060298748867826407458623870759567146567067321710601846412234531277260924606391454880452845475445376184553565544285394222382019027844205577351739797839563458547206582010721284204481379599467338045326705309976856560530935891386957752106345874987740150284085962295423029072771251302579424986943229117951984197492676046340012567551400992445661139299195480903264199009287605760253273009794686637050535873458470286598374626303912374071746837642976387899467342218984008314287294525220846986130704672677865560556780396082598050451772221420789632666301107703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f20 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨113,2,false⟩] 127 :=
  certifyBlock [ev f7] 293 6097484282589888309232725164595364776246715572525064255044494993491899230188260069197694427740826307112697984894083434476328025979249837920416579994199129934198077671878366164550287842747543254692694071008711558436033727276141386424258501432583154126876389061408028957311398065983247133576560124091386318888059343466796344192886630985402448541553246843838703681633689433705449592239536046927249280394971436399703971510636954934426942739761877689561456017053598249091909345271245755725672381344035376590081786890180922293872914513045819585010277469301625390487685386133394644093826800945602660707568938834065819452812712273052071358917541711485110861875503147162964045860489680944627017583969953083084107992350674864608639831556910837629431 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f21 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [ev f6] 230 16397366697908972548238036274747367664469503996731306497407956695736635524724411370512500671046076127386245311113090253313555350515034629561875339505186300380629559027191324976586316441304891108703790463228285794915427939362619504141340172072037956008489520377741565496547010480993813734860892057269825640610019228251382703975138534864213046086650133843546819844423717367690089391998224669425185649686451196547056764388137378103679846318218838358052831701239382569570906410393945648483458042916496290191190842883371088313939678381736099137650968890561451373152830094656907138461964011743073185571517015767471772947467834163001469476844632767002520273157992425811945750928785911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f22 : Closed 5 [⟨89,4,false⟩,⟨97,4,false⟩] 103 :=
  certifyBlock [ev f3,ev f5,ev f21,ev f20,ev f8,ev f19] 264 351835815755283627018200137548506663352349125727010372767509448346769796973113067344498396338834757813798923494581905705392125872919921934099945173643655665758045827467494608651282985434838314145842783323156051032378884356533263751162617133526118407621905009572776320942687692483926843237957575274606423691484046338090350274633863645358984832456805844760321667940869681754725944653168697569469547205651352744254056863203532955337416287791135668597318215110823732066198821068639311660702349811247833710985217580708786093956463857687769535897381606624651722666079064165624880141967571013139983204250811248961020089325390522991768727008542146935054377783725898405787396320830762228766378334755101739585300708359853999994328477106507118845287193329937487365073911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f23 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 8452471 :=
  certifyBlock [] 6 5444144025355630177564944962366658000892 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f24 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 8386943 :=
  certifyBlock [ev f23] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f25 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 8321415 :=
  certifyBlock [ev f24] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f26 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 8255887 :=
  certifyBlock [ev f25] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f27 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 8190359 :=
  certifyBlock [ev f26] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f28 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 8124831 :=
  certifyBlock [ev f27] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f29 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 8059303 :=
  certifyBlock [ev f28] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f30 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7993775 :=
  certifyBlock [ev f29] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f31 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7928247 :=
  certifyBlock [ev f30] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f32 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7862719 :=
  certifyBlock [ev f31] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f33 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7797191 :=
  certifyBlock [ev f32] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f34 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7731663 :=
  certifyBlock [ev f33] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f35 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7666135 :=
  certifyBlock [ev f34] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f36 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7600607 :=
  certifyBlock [ev f35] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f37 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7535079 :=
  certifyBlock [ev f36] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f38 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7469551 :=
  certifyBlock [ev f37] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f39 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7404023 :=
  certifyBlock [ev f38] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f40 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7338495 :=
  certifyBlock [ev f39] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f41 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7272967 :=
  certifyBlock [ev f40] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f42 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7207439 :=
  certifyBlock [ev f41] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f43 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7141911 :=
  certifyBlock [ev f42] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f44 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7076383 :=
  certifyBlock [ev f43] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f45 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 7010855 :=
  certifyBlock [ev f44] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f46 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6945327 :=
  certifyBlock [ev f45] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f47 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6879799 :=
  certifyBlock [ev f46] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f48 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6814271 :=
  certifyBlock [ev f47] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f49 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6748743 :=
  certifyBlock [ev f48] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f50 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6683215 :=
  certifyBlock [ev f49] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f51 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6617687 :=
  certifyBlock [ev f50] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f52 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6552159 :=
  certifyBlock [ev f51] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f53 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6486631 :=
  certifyBlock [ev f52] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f54 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6421103 :=
  certifyBlock [ev f53] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f55 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6355575 :=
  certifyBlock [ev f54] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f56 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6290047 :=
  certifyBlock [ev f55] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f57 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6224519 :=
  certifyBlock [ev f56] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f58 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6158991 :=
  certifyBlock [ev f57] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f59 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6093463 :=
  certifyBlock [ev f58] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f60 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 6027935 :=
  certifyBlock [ev f59] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f61 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5962407 :=
  certifyBlock [ev f60] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f62 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5896879 :=
  certifyBlock [ev f61] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f63 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5831351 :=
  certifyBlock [ev f62] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f64 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5765823 :=
  certifyBlock [ev f63] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f65 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5700295 :=
  certifyBlock [ev f64] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f66 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5634767 :=
  certifyBlock [ev f65] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f67 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5569239 :=
  certifyBlock [ev f66] 5 166142090617542424852445830150349303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f68 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5503711 :=
  certifyBlock [ev f67] 5 166143358268161542547778805434409463 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f69 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5438183 :=
  certifyBlock [ev f68] 5 166143358268161542548060280415314423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f70 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5372655 :=
  certifyBlock [ev f69] 5 166143358268161542548060280415314423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f71 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5307127 :=
  certifyBlock [ev f70] 5 166143358268161542548060280415314423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f72 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5241599 :=
  certifyBlock [ev f71] 5 166143358268161542548060280415314423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f73 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5176071 :=
  certifyBlock [ev f72] 5 166143358268161542548060280415314423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f74 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5110543 :=
  certifyBlock [ev f73] 5 166143358268161542548060280415314423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f75 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 5045015 :=
  certifyBlock [ev f74] 5 166143358268161542548060280415314423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f76 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4979487 :=
  certifyBlock [ev f75] 5 166144625918761770777461777118519799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f77 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4913959 :=
  certifyBlock [ev f76] 5 166144625918780660243674730680279543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f78 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4848431 :=
  certifyBlock [ev f77] 5 166144625918780660243674730680279543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f79 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4782903 :=
  certifyBlock [ev f78] 5 166144625918780660243674730680279543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f80 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4717375 :=
  certifyBlock [ev f79] 5 166145893569380888473076227383484919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f81 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4651847 :=
  certifyBlock [ev f80] 5 166145893569399777939289180945244663 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f82 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4586319 :=
  certifyBlock [ev f81] 5 166147161220000006168690677648450039 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f83 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4520791 :=
  certifyBlock [ev f82] 5 166147161220018895634903631210209783 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f84 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4455263 :=
  certifyBlock [ev f83] 5 166148428870638013330518081475174903 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f85 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4389735 :=
  certifyBlock [ev f84] 5 166150964171876248721465507024200183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f86 : Closed 5 [⟨89,10,false⟩,⟨101,10,false⟩,⟨103,10,false⟩,⟨149,10,false⟩] 4313971 :=
  certifyBlock [ev f85] 7 420912466672926916133981697727955157001634882511351 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f87 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨103,4,false⟩] 197 :=
  certifyBlock [] 286 580023907902474148118086913712192261578681286746495694401174522680966201282933017782877123202251244649191849502437101332083523538172960498900030867641134995922812885691802922643544822648570343951850613901274833454174169020070199032346794828985595877945107475583727430800219901224476064398735644304547317247515155050473595963914146458085110067268916714811620490180381692951012401494383269520250601774312590880196282443190059571427958676483534320585567449182601294805509740930458623908910949253854961422711194535803832373060481084709246658836202694068725007086855107827032955544489328234323052085619813541939554328072372688711465749998470239681721039946900169716064 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f88 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨103,4,false⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [ev f86] 300 95292511567760283636916189197261670220315167735787914600119215413797554606087118517207047592100058851766857370739551258692059124762305273191979556055559679483345005727408961880335327235984263581469339336416247807274377897985041095965311189913404930240451370142076585195037055487468489518357814593749991200806598504063228514016042726134738949090145091694766395613520547996412582204495346636978616522123392237645163192934437589886104954965743758579939538909366815552465445580911274203834829458992492926206387818122707194026175034335276760139691730958637900300422517873121311725612951792670333083977616658669065694534733595039596809220504921787457513654581835280983442975194101032880424914999690206597021848344726721863860489139818270631028791960055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f89 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨107,4,false⟩] 181 :=
  certifyBlock [] 299 2223770985717797043624042803136815238099279669948782957440110967176436609641098013555152168417530806278300967234597918803736949752946162440660531372433279156487337709717300823836533261481379804090946346208519302509006824000005459395625543751600618730147162248629815745671152967865156685860350862809948910206121451492895034184371359340370378876526646196879529226415233906728478958033134864196445561131769663039825481805311610928740604288754199411652156010677148527188499437075562058640823931805508082513098480330048125446592689314955388746838473954820087573196971363860606183078201433626412702268211363241167892450069677348896388775434678328766403616091567929324665121940154985528845906218025456 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f90 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨109,4,false⟩] 179 :=
  certifyBlock [] 290 583553024725951108591402312894322101562307032132806768049984442542598562160562487206515017757127835466132184699516603856462456372637647590937545070849098597011988395471427053662798534264610514621754238255734980110879360938738809450577672804158118405672078138440320340921857637611064282119624734870541502496503752498404417504503543005146833588632497524521433164688745686072062372176692661234274322683264973464106710982490664695794150411316533450014248388864746053817892714896081230522232653356344451828520250772141111205406071824411847181332952679404844661981009465560562033997385495435954202222279706202163813195924110248289505267047254576181604372286114988212334326368 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f91 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨113,4,false⟩] 163 :=
  certifyBlock [] 281 18848263672004535244717838728715797606466355536094801526769067268473888851694878516532569254015541043777552580351255609980480587798863507673120171324362561786994556338875632379024408961137447386883814776633032369578996154335885868074980629901321610022243451857717604820738778307947985404209915063079512877356055140619343244830854924502793239743006830982117674774695432747988893508037642647011625386169364117404260344649308657023521242548693946291773850673872739667421779310065302539050615697364860456839662808523605304539310470923991688964521393455962743775099284944791911705265739824056407995524399491226704640837371571612469019527332869654004703150320 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f92 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨127,4,false⟩] 139 :=
  certifyBlock [] 291 3593064788140249568208189781926841878654511408290248380700251605917092074736191536258848120540553746117337670105948674726685976697051142268044218287221061375235059267749149229103615920504233856032518650699450729763101200978716560230331094663232134327417945391343688941238351478952988605909636267426522522369382174605394221974977908402411765967987172845139811796668528748819105091475134589382582370265058013741088600321357761958424657753606567425787027450488042321992463611736395963850550269883003213681277010285734751701060992378128596282876635677024918954829601700653793073373700061037096572581856673548482443787909177691738936882751953853184487797740264705618919792 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f93 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 253 83628381281872424230810222677650783463300570831877228842536462520422775389564402494782109134755296025083765046149000267143965477433744331565390413248566425618631779586385610383688944890686960845627358278910388262663322716093655196155334934285175574820676891548674411812098955933052720573802633216461773707702189319026334486190884356099413037453398568445230936999199216186275256158881935377042805061009573061096026618729574973801064507428281615733865201030168354769100190850288495629840281952533135458914558681073312461240723731977683499068851304274048069438690686331643765565659640336937568 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f94 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩] 191 :=
  certifyBlock [] 300 131142681005371483768243672738016814286384366646234045269242803791310468803840853402724094165442715989897712544930827229692822479881258732063265923209196758844761085535014624812042093696132301940845697989570560478499189301878651685220560793769418275450554185370152893078166473186586879054791029285439477296824717037102230832161530733369411762917690558797282802198980838800865314707288465377783095790186256633667799824984089451453284780063886226674058624577811693165912290433036339894500656948007776745566132700445371979079012640056147817749493750957683771544516992 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f95 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩] 173 :=
  certifyBlock [ev f94] 233 17428591678626283135551879377241033379123801529474050813121473259800559379699457767990915429371542798225406469921345800802022670765666432144647387653911047057292602471929429897599428596703499144591263568130502019215472424716844929364500819614068885298658582345723707358865821411955985245247339318640201378289552854160762898012418858128771542679023637079976366082050635346598184153029882832704528867261646599563437513932766339742463607001421944096102234860183692541289694035347486657540086483911159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f96 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩] 167 :=
  certifyBlock [ev f95] 206 6108558138505479366700501516276090042650809972714532204632641445693379680933509682775806442162977130247265268776819595237348664299977726127299218853480853152822701699174727023249580339803700061055686788021214533463347664364517699763258421599193589737324990710616028582092197223545308373829987660524224880431471117557035470312561146933958007880234769055082976029751749049626080985185600793881010721826443908261571062412310496325283031400593994298425847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f97 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩] 157 :=
  certifyBlock [ev f96] 260 8644876166420330990499014211528109717678426433239751042551219309303100661302361204265778428167204777160072085606334412303617056202722719977786716220068841735236844309517451601413222315686736630258069191146178102314029455471740862032450996065921377595443612275873786716667070599458028924201045939923542492888561435995427492121367531972746696439917272955327835352504789840585333334171644925433488809987286120812731778167973518445911096487142689100828900207450347209224125706162156309764502172589492550173412613412985983889858534917583256315397873576151460922405477190036275475359072759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f98 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 178 18246849131677830161054978183777030526059413185519568911195515980042817391274898758314155567773652985633803468347542293959555949665716477819383501248967493948725171129698495390415574903247734789169696861832798695990241267727085977161320935622504031541027940429288911071189556747017284861936727767754169983708323523677288553949292434520113947709379121146798909446795575712967793812623980859956569716557041951793904 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f99 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨139,4,false⟩] 149 :=
  certifyBlock [] 248 126786992409631765603638369759370310470553740485038045090234149651972604916875573001581080921561207373138446045435508623127060519356395953028637753012529685014219804078131141263988336247190102616144627165130658261313472307132981393312064988687679308849438957462681859421676145632359421090477346309238862251203804790639052075280444082437703203926321675875101339146873929483200488006305083666316673253962592703250021154951798396294724105102772673271581461884959707988628619950698044093720656817556558794871280631264389938073172373306592223772583961063645079925600 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f100 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 200 47398203214536218254364629578281548277209949190145741054826740915838228197939229167910366282752439256744938121972916666020240421257209452248259517136154193605756655499955736290273846210192396870835674187400789956882061622509258561940636385578008931653460395245551707333062284853292353249040849078682551169613889598064953090641993398666670671522839394570089217456413212100067250960904386285630000481221565123933521095197247474617339306625831224342210114754794209329520 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f101 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev f93] 247 221247342490521534870774431523447836596595925316801858644223123269630488393381998241285253160126123485910598824463089578557308678260969906395232753211790656024061912217194570545870163289743878136390547974313676015529059646995303169621288892595705074257030200542436199807473461788412508613036981168298609152452498801471927279225019852630000252864519945739590006152364045729112460858973110539048064647934662675696155251233070696620149159650624807772525893186434812930670990450652837925700605196415508096475367372500203748928344755634820398652219816352876004576104181167197784151687671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f102 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩] 127 :=
  certifyBlock [ev f92,ev f101,ev f100,ev f99,ev f98,ev f97] 296 48825855072344355231636614092828905531891971073962352794142338945778338801184745631560130279425585694597006179746851587298064951275028119561712888905381122429154786752252414633458052732020192309935948181649204390128159212821530776685721831873957088888830262569950198559438682287637748191193138154674616695922624004473364531802965441142228424425339070899185248895340129564030040983988674445915295274875719071687600325369610756141191811054082762352429327105944400786209253634619326822004254498112846754418135936145945154998078470470953038011525250488532433386743496612975170249791931326807615891863259666248476804609300031352387571995180464358586693350966758905851038843019028095437815 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f103 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩] 113 :=
  certifyBlock [ev f91,ev f102] 240 2171780802371287754251118691814521099791632806975033421812910079233120340509753071050165743136579811089580910486119896069705339699382613666144086781151691365344371457407855406113520862282542502091819823802670670745327200734799610188273226464423130986821125447052880871391300547541322479812180116021894837864678170811616307710566016547885195677626558327458732975925561424957660053807302834637654278818418200199509180043428633599161391896640583245876611417598743098431182669907543015210056862133230309620562734325451965899731433383774625023484047533182876819751762785684282757054031762885142144171036799104574684190972094327235968225183345573553143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f104 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩] 109 :=
  certifyBlock [ev f90,ev f103] 237 63824868661774917751035832485230564413326974888909056207465461783487736445872567884029768821687544042003548838892903736182108972737639720244676112051519392054119829924047584978811218911793689146318302156087088440788217660533914403799932893618992598890808004595098352810462828579658750065708335274932565454772132680176391637467547506868270775252074132155764613591181216973180481765123756623192670486423486609722184629543265242057341782326037888230950519332124015825189327840484946657759980738715095202767757441882408996438699870671058264042485312262873883963875569286171673871460867529550165207783144665561081047534028647452488164343 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f105 : Closed 5 [⟨89,4,false⟩,⟨101,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev f88,ev f87] 279 31186214852025434669226200388988093947739994152711445567905104312937776627806827111303099178356623813456477483900691342604843604777763384323266241809081018020948483219198531209874380538360172793852750712621977588600391638290312246105133044580466153226437515133076687628543269858927082264063641577116442269360838751418207711974815794060166829967082592985474892463529329326871039302431380591274802485229471942963317052929875674205769775751848093990346195736732703166611916052991767385789749823729972480977515624200839866346577894482242039307629096909905240391343763193327284760808687297959959154886538895258787800963347610157553039861680293644964029789766997190935089345961822062863917594491677094659262100585885219173021913563317507007331135441880573768897914716505196798960524821495 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f106 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨107,4,false⟩] 191 :=
  certifyBlock [] 272 3504166690484514134966988903988019816269386041933517400001948046675130754366376915978942004843237513619203162967826224012652085063872659324994751381413384017260543271671269143287830377873453926359668342275012802765061574860104284064956018106119313817358546191662335998387503645995947219270422762128802526553489834908787573563479906238548653126702384094481383457942726570528688720475592526953102311475986338367622994739185570226605109617412829125317123357476046171373666092547934434215606078599089819610545175997844680158334218416138927164833516766112037444646382335514640752572472048852277911952012395930385888797449299294079349344 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f107 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨109,4,false⟩] 173 :=
  certifyBlock [] 294 38401178469733293687039399301021271293971911984259035974830111480264324796946227123437784375294715347697183078744807071330036324537906102490509822958813935857433015693228875676334408611878267884182743541913778542287635476852481199944318951357253744709509535201380559193830980897026233488594244632656347548153229840633715164285091544090747797575564732392963236852767303818764344002064301380875841548287721336417339001730570057279165140704544353241889016555886920534917074803167552921372396582851865674309851677468489784129093415803261777588293232367790480544213271523258881561439599409021587557503289629043357274833303663153760851772582272839719125203245824713937800971277769482847764976 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f108 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨113,4,false⟩] 163 :=
  certifyBlock [] 294 1710202915951320959354340440737588348322264922632580665935419130563412212759353488619993605425611709146291397869437990582719738382596569380701492661925124232137454783928368025864645977346042905908480698943617978138703096012402932175503259636700726797313910468885752365688239805195010316081645561765593674510941023765825470494426159750483010190103473832488059971789798919864283255521516431321113363755525834314968506627339623002554315352516340030862931301878048637201831626232362575542198929576676747411474883463680577345628520471423222920665044499479349399389836662120923625376681355215280361504401627600027879694951888483322804744504387578087418556625192929832965123910249086801698790832494244192 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f109 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨113,4,false⟩] 137 :=
  certifyBlock [ev f108] 165 74115113921388427533216982825441447646325471199901699039036183494494452460183511921743297907781002369304353705141058138247393021259168737656244548556992673454895921268493393225101259261763553148889334582244656119314491188112261149509618235747652648567334613210477130929305256502535231983397919338349433911532592340585679799022704209459479069863023725837827760233080077917198442218744854679994196911135621623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f110 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨127,4,false⟩] 137 :=
  certifyBlock [] 287 1342953363424312631951427715794002910498270161806692600263617879399212818439489072725143978475696513755334038867869495229386097552671833955279197409285845964657472730981171171560174181619983420511314713534933280407312676907380887736873102048590252797658780286939859314765088388887664979742229459658771993946580734903064802139404731257723335267998264857606531490873876642354463989367755188488826936719979935477258752445927401192282270722168379757002881477836591261940314166783267695754462041988061755907440885429813337985992711543731064973100881274981875436250214635808483925337335550134978860882823577438287108210102447637870257776064952516460679981097454149019022779008583616304476768 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f111 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 276 60182573252284812563729974015333319097138431599894519237965841166595052301038775930055421177844066134780282242857764374229984501684884017700874633365444510005104430615471370190143051286734601896532497053797690599725490392097355010375362280618565634656062992904190151639552798181275435643458407713146309668352714256012163745825990400872536656054919654119919974082161209431984793708797069061752352088205218730890492565112597023503760638330849861192147596362822777310960901798739451415622031050472894291443413224798192024386031952722312726575509160824886183133743797599946638542785863755713380612876646738967204644585688094748318416893303288160 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f112 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩] 191 :=
  certifyBlock [] 261 65924166766707033469123162182968987345178646359807671753865584555119606034371474613631928201583139637812833007970526832629415553691040614950721500109851038790744326174014153108087059118365585547075989550556682055539864081806511238574883216579031278357238152372675519288421148612113887793322807172815200650152482035316128226411196577106725811835146308721424627590070970727570885329388669185325052399102322015577138029969893458071519376568390848474962765157378764479852572411840 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f113 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩] 173 :=
  certifyBlock [ev f112] 224 59050365509037214447593651534443311303693354966132984302303963011382181147847516981875338376134643073286183928801668982153442236567592550765185311035782017710862461762783669256603272361375428188806674834759089638739256035030782209226952979525318839768138174770230619825035381217156648572398343562562872816085735486519995907998756890843885442047166987039916938730614622092610332311466863933090948503019760829721001290228434777321990870707066494934513620064396130130076318433783 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f114 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩] 167 :=
  certifyBlock [ev f113] 183 498249793050754631586552432432816747000706573773394557471200347428148638891494415923924389436021236021384891640179225606884848794688697608399046811043936496923853188903541005918308449867172316243708201474310081610991490764861069809211052438474527480016272882258474258023994359998737933896896964892572867949409178547605910120715289168085948618469313965980941785857423667317909898019244790546039287 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f115 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩] 157 :=
  certifyBlock [ev f114] 280 359032031130363952037998407931467617629728794284841383196600261306627791273881101170627038576802218602117648717946680226225850969725901013298921429563325216650275734101429649614310263202456241101173469476725661155921747499379565609787197570709452209876166349391714012955227949519353284899659416849713867598976087321490604013598167892639170155629905598786698050653938035056978358775640789755323871621897571010761558634602063340518374649919599147946566683781820678793150979834553056403190479085169164006155704860486890329435092055000203832815517101368384309218078577963380645236805530906835387119626464025064841379840503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f116 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩] 149 :=
  certifyBlock [ev f115] 299 11061837034943442730434770007724590321326330592280890529679301152019917224658292034982894811957436591807148695882479517541190306672022188880606527819141237660797369618469039576755127130489799849550358517985228376881100848147920626390720905498723557044795196796584319370251544432204168627410419066152104553364072229434684642759118800363960549038921414927307536554508809079754667284952716390638896962011423628060826722668324741752049996965744376417038834906533964993073559842302538646230621051909098458078439211238522760173222025684989524130189290644203908374807592014231990150840853865100601873720453278329116833218501416528662732433195153587568528763828297799241128953212785488277799415 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f117 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩] 139 :=
  certifyBlock [ev f116] 205 403825196039797614477507662255293582659143753305823568574053899400229039146970296301408332411059023756330869921245373920413030282541553661106786698456707132384502300305872200298660295053803104304171938781034700388858324413262372307862346516530345809796289513139565149906422879818858735446646073217702545156125375288309554517075117790367476186252483085765274888640057241457970944792885808862484011660454221241818560470957324306337023545156697231386497514513091271856682781508087 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f118 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev f111] 274 323217273193477700626164854664735425397083733058164298594180553476692853092844609275740571657756676448221575521127615663478661205305881696344097994066286844765045289313991118036521095761553457943615829546449022063336127022830679357099317775113605872428691231425778093891431808107018797263729455431604289428838059359753007261218903104982268332082621357670499971251661534288195193220725606917226530840854569338552293410233363190640925462472775240596876327318887147077076085808688620100718356710589313789698551619076270093691291516126031841556941899223158562836840482351743989645677409469361867748038124751708362570324901253857673719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f119 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩] 127 :=
  certifyBlock [ev f110,ev f118,ev f117] 230 2003352789127475188479214125698802986239815951092739106255984087519848954908422867099847665477766960586698286640951700130579440729906292658147387782309087353003649011732997841226798470237046715063000228872916115950024869235966709886725719031028560201399375775218000812032580683049623615074287303165914480800054449810106689645210049584158828587593184556556201058326184520857541519864666252126505905049134131976595346628053182465703205792852367328785926311322113052949353587637657762795822234058894005442076610076313267103968077228448089376247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f120 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [ev f107] 156 115007685208309895580445801324162125324231813948137494462297812209923964560279534705377289293114368606460731882473648112908687371339736535970933403029872885381854062035011507978455662108413144795924226445279229791478564490874588633314112171667940319077184687307958445654431424257944882900075250991596399987930155266558536471685480907322873372162700425202419488548009471278200881717416619291068781811524275991943396015627697885428532912981246122318709956550629267508501072704353849278967 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f121 : Closed 5 [⟨89,4,false⟩,⟨103,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [ev f106] 262 470371353681161003269484898715554857080210822202668874547133626404393284609096244621099046446030562593760342727691140346211106435168652387701295447991702284684668311627611766362143742900182664793852382309504156053504689440339954419162422111289603747440238361698075215358320272021698718484125639817329036195461596536377789215326350126891281944252656341435057136613186217223247515506553605512201158859105456145571547452755514007668512941686600289633741983517505235624359689876140827529772282521145747892255750247149107203871931250055503993425356304719690531062856157662283734593712115441505880924245463629245728506574990550043140233300156395629828000727725491312125896682271639380431438327 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f122 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨109,4,false⟩] 151 :=
  certifyBlock [] 281 77533879560158399907838386565950135766931377963658091558769297224069583802628298761067105673918830402314736394607051263325607401239929913077537063566579385027870004787785376169146917395076324576821324601880462035299929975858099103591852422175026346571969181266755970308753140440756814708646391708734792164299079747095713096947008041089549050072255406514568292077375444420510799706394712462644351180604131638525198664885817253016690589134541676966516614436640030655008428262788819571621287329879338948431001168396761866141376403447364424264084602954932942976367119120298203420053385028886858855708874068228499378857070314125251704473050958682847176946677769539019270175503381690433904 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f123 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨113,4,false⟩] 151 :=
  certifyBlock [] 283 473231098701888831172653971543972214096763552599982886915728856071052704865492804728057486240298188641271846970843358220942472572159392595132105967328980437846184391737470965432583617652830207712410663162036158221256905038447168473659797763544270798027476510326507938369199346255963365056002519340006282244231848000111357884845666221138198937930615946623889377972838625646579412330718097083012584647874024654667498578463350810564179189992390145243741047687835818094888880677707847015453000335798225156241292961648724970597046655306546195295768056534015477133230730896411457258754714602789500765305741876995865228704758776044734385006491590780234275996272 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f124 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 278 48599911234841077676061747934522407228260854634914909069906050670667800998694348881368886563165792741765811808941411210602535328501455163200746237881746823462315806603866117003732036474939119492754679306023473985747767547409437945037852468321955316212448972905213768028532878788028899551631401150019453964905255383298774749258257917767560342653696091041200775537646928860925767822341009375941424355008089914531092890470990821751293146185463352572558036322084581767544702281692965212372689768633629873977951035911332213903768836020664328172877554877253576251461396588161429982548345698132967822561620852769550398304 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f125 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩] 181 :=
  certifyBlock [] 248 607601437998757253858701133364135020250506234667064559938712108330477367502217144264785549770112117804383924096058502035551845925845887957165408378938503397605787938963867343011957858287241596781602997812747197139538756851076808574024714078473272278865776700182498755378458999181376738718346532310979253985749782520726790139810318113521944294854510193225460819137859667676773004564974987157948536090180245980000181197669333829015543398589824 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f126 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩] 167 :=
  certifyBlock [ev f125] 281 720411040274869033845585640702920810147284021476499800579783049623455719005996223510443024256992753536111297255475153019644234995907681431106981980575608833380421389216957971505748140769542049956000899500963595410753410287640526220065901758182599030276615735365640665043560329240703821453358739504013159779105348091294964428502800365523530414372818667336935473730142834887137758420070097554584962988329772044788252097428694981481478692785274148545901421215826143403049247895715987468465527135513427801626143403096912767478673907197284032433260371120318352072592644885075889828444174088681516586082795573817096306295287 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f127 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩] 157 :=
  certifyBlock [ev f126] 219 29442412477785963858828627706166424903127596670434869298909934555119860062613053396803300661828077208794763225715262032478189527976826280305279886482863247551210586203128556587016301379922135606289089056643061419817166623505358966664900239040791793825136642616243837525112230214269116489515646021886692499260925823038051710664426039442971122576527367971377632891249662306230810207042094365119337994113236488266997106995256388470402140612429013022183603159160210826779969847799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f128 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 159 81243457727918424382208355751961997424474059454522828990934134734491772531302558676848890340018246280195387351342476917176880430808008944588077363410992007294488611913111838215619227374374482667734270886329832871335421952756574458190171077984877872969689192319219841536407170484068965779148996779948440481521039663254814832486280460228673904 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f129 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨139,4,false⟩] 149 :=
  certifyBlock [] 175 39187769640700166616909289982985294282847424533786814329263609130280376720118287559751472868975759067395595497387646137256856961979267894090808751928241847670459209448123757900251212909865457560704681416964287509698839373424643126770781396664857519431667068869667953056837718948348839597620931192745798421314817444747475078339478788193319393303004708375493652054556583879293384762117336646469560575943152 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f130 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 175 122928773917189655168909388961865346004046408234136930346273337173508226880125919423874064526956223021897620064497571633434259989800252424403601091540017508307724926406751331289938831215947076660701672382799887214496116972045496817783655744121175801039138847938849108732890667625446240653215206007575984547618102854741947750490518545587655044803065188838672461302107347431584966466874889812562213742523296194978672 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f131 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev f124] 253 6436414187540756380277002433015660917859087619884112543411719898416836776748745606057581924634676990145996033120645028201789868995419326912579711673917407277627214724396233709386780677452901289215918260387414242379039888607091942107919236270236633438613720734939520021213707943958995599346387210977183830677985643818403327438849098669001920718004166355833465730292512567762792469060753286858317957183961161804613521282035583689128561702496467564656753583674525052615973444288377965225740935755985805067309434716355151410035677837066524949595602311842508319885028198449655 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f132 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 259 2484936709736646426287963066258808237768353130844856778254529407816315800364617108425419372210598018409831781965121333022480752152758828124258036083123164552199818855519047486587324858502881368553388343662404949726999663439394311101639731036250988077472564321464481519236418318976162661136788362556640725386260346162708970639887933804222566349693376363899475477766369260533203397313397723713005960411211427751095155658627110304483032462359225617039894353378937894997371901289911776091240081718609258677527112528806029879134090157981409105381734756718217444713034821212539798189955821409250728030421488 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f133 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨113,2,false⟩] 127 :=
  certifyBlock [ev f123] 212 57787623214757502104328067060317890256002155141426929822615095549914893268999690107596685931252673033624172297126267798030635526253075568271049015070280367343044360322810445301178251697988751529918533681356459189987099543278659049371256507084026062429800404477009934789052149200745726126016208689260241730798406019779416120833309181523464298846716856345646418961084456011169425699320095533118499502205912095852350237268675050280648407743318786344422868184684131287810909851769689695119068441214260998098933700306482359505840296988417155643901682681805925135963069348068673681264207954423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f134 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [ev f122] 177 2689793986403856007201899745688440793566407153880706136433711144473184480830759818531915496581475609016826887859066602419816677372233351931905874597903424423545996156007669146281784453190592404623700397140045336750857329753701245003131207642237175643319182591974778245134665455797341321264942912331038387829181019478088902829102990853861693124343634951016136583067990813058525368911205025644093026474711435836668683687924473203973431398028434474398054768613053650171155343359683183228993160435556843873892952143766611821600646070775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f135 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩,⟨113,4,false⟩] 149 :=
  certifyBlock [] 293 73876783819162949661375989982552980610275636985230181106310775888725981694899629072805505184241405496951012202801088175231912514897608513472183317640887498620468385802907690323747061542721150551607786891427138176254451678214529467346100913893816746855777619619822317847041407746567534387227109477502944073940661964834469270058292235897774232149360329850792117596394312144213558323715845604750435238129063002120191698982033618567189206355551315060394850408548347636046917108592928559430896605773400807294459372434374207511927825612238047699864755470085786892398273379106766889231718544385744699227115477015038712113676309874441147333886646705600103865090793759216 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f136 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 246 59106812443028341199484347782850602500038534677346829766382426238708729415369154057008406751533520932889282350212555074564597744121313806876197308238239200233250195985896270806870271748528400638048191267433509793486075522786233385751273212856662152411372362598284535463324794487703280522785743526502932718772152264809127434430158792304571045882940207520415336673585948135899903487942793451126724750130789962297949861674841481293053673300248204234363753731614400909579633612472870461701189479871307865236468622309195298160596079334116624957597577077104 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f137 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩] 179 :=
  certifyBlock [] 279 22152054198700498791247229996230168931413308769007292421415149536050659203511813335199045607725029562346643283861310723359897478386902735208867375494709393456591047377909888118925235837380812853673529445232551953338033582784301438384496580631672248204595140469451583716373503676936889588694756709202039489619593521575477026601490218841441612516387424106567798568467657187048778801864178949442882479881001966071147854417061219067457464243189541894272426160883080698775167836831362122498333940308140882378976 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f138 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩] 163 :=
  certifyBlock [ev f137] 291 18804473728210927257020184177061958237133217540492061515684243000208308448883419797578296490070219987787677237260383526306110279630798102653299487574675733291596857417617900436768512879917837325584965163639984726524512576487533177224486390369872901597631552312391834350379937862775025859570365930330145418396039652182462295022448436425502729407719739795217341918668248793541148867847342914037169378034448989941482671202821085703718340354904492206265083929808307216519205768060094560820192832985966262689281909198752411664439997956364419583575625651287952580906604393468304242839178189180724024063938613335898736342465951115088627560177261790106616311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f139 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩] 151 :=
  certifyBlock [ev f138] 251 471192067973893905493393663045432083256245033955954393521065696044012602288417450483679740028696188062381308854905993784420049670780391613503967854364045142789406203686078956005138993211698295095319969399300305027767810241923487204581759908148405323090436020033416385952582977715583700522183323543981571076794412184310074963659131173760375023783877038171098598339478345542673667048127071440516706440087813038400486828483673845106816586784725112713139632932439669779655538522966969895589528082033281617106268359138027459788239492689233539031856935994164886231712247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f140 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩,⟨139,4,false⟩] 149 :=
  certifyBlock [] 184 2607786510804664462214868330584405440251629286970475740359949751907797797326029629613243208542897650038479844627126467992664242274416233376390916975169487095659689002585953246820406869993489893050908128229619486518759456626193232064517295218013874038077381711604448341758991407345688419359034245290556471430773928181954232561844642853246713245136761321823064327340337138536077298366711478926822435802358527690708688892768 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f141 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 184 141256498951819986360236438692402829069878713025940099713356915363233133566622608057638789581775796602656971848661419968722775095784304546650453102640974799866076907752207195315317554426867406768827678093302208971267310215841106774475595066281825608086723051365013222833028596537775001199366195023821909796782239529825821673607948719777511937159305667871098682146612685971417287828817733346436239017725566593311589877410927944098160 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f142 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev f136] 217 7285811068537522142956097281469464815872367306338122646935390056560257225995022542852216247474436441108503894864771442723206593980025416736264288932385464937636028745515581791158806014376484791026745893753073405566551081308096356393706906309681080417185426922632861602550879750747873533787932801723900679516630663938309954585723280658204631795331723791115165269050935000928363713741401006178653526725771105927457128355109315453031855286366206138674765599916714384345736698008109570473168611333505527 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f143 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 249 65775360786928855599247321423885627715728041961305937870984767537916166182035693612498060277074981115809269937616140302894705524323977896529391948894065145256190155865609197235392877752070359490567416902815041752160006466657081874683440125832783135977156823759066573671772137146556854689068052316072730672256838879822906804108518643561955616932186633515901237592375737275359462013388217260106035756334819428232335114983605823691569724483539750268871481910694950212798024969416986067766166236392829606651166840042654674152222199956598983522958095143443668817703335848091855319904 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f144 : Closed 5 [⟨89,4,false⟩,⟨109,4,false⟩,⟨113,2,false⟩] 127 :=
  certifyBlock [ev f135] 269 629251506016018145880860809442198818883674998342056709607623064427587922000809873558861182912400319506219404375687331756264052040764180822398438720189037161397766506767155954911422578239403948821993740970921520114958898069839339998355585760128068526660085952645142723226313425988408553049177703861370173915251611468330398297940914043711046165205504498164686458007116635712254922465792280444648810655450797857819386451544074410775039833458051152691268106524110298762104986995906414528773781194831051649601694487896621163456378713174702561894118357476396392978433047299011108020041740885206673861088755542376553658818820546200055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f145 : Closed 5 [⟨89,4,false⟩,⟨113,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 189 24947817889714784646838946475593837742179841360699260691448852374588059643069796742423138875162806435168641667680035455973721364667831059876925422324391379613912558655021786966287423828859041909517015648540459309489211875923757232232861880128810659736187970577630269946151790921221213899146559471385014468428714750254113715895688947440761118940707916851911315939391015915922169638273138388361016652923301194721094569597660361094225158512 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f146 : Closed 5 [⟨89,4,false⟩,⟨113,4,false⟩] 173 :=
  certifyBlock [] 288 172604411735864131130197731979067237541120416046869628850141643452893475898327258684941114544589439445767066261708021475539792613849561377078921467019267861461954282213554814592173459053804683413863491146905217075816121249994602570227473323112244892798059094886108314647476651252581821607060607201507268466256777172426860066795176835153299752509712795352395094514736161449646277657569712883002932418399019357027678847189094576062562972256801641248152193453843772869924810876586064113481166327602483356633860873998611600246208 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f147 : Closed 5 [⟨89,4,false⟩,⟨113,4,false⟩] 163 :=
  certifyBlock [ev f146] 213 540444670079798327052096451738133227268269299040324608043695431064612998932384565075882607492291656721516164575213275247504979661182812659383758738527550159089597893428896479612883974341047167121582555216375818289460992346616167425946461465347011025376422301402200045240012737296646723957719710640873788622698587662013214887574981655493612119195871014101551681532236541305508198384412440922018465383362877281034779111342462540233561558728721634860477267453936119 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f148 : Closed 5 [⟨89,4,false⟩,⟨113,4,false⟩] 151 :=
  certifyBlock [ev f147] 225 2345991762997082879893220886475380588062180664456563163685405975956661808200760635383900399572525286227899700272638868116219545373714673002256777887213041165697100689210348591742417587628605049852376455318589984324886075601829734735029132868794251784210746796221061508715281878308072709215129198844979331890122387257208302526211961364976175633269270544794382384918621351331784366546099339149034875512262637929269389186333575058277237939341829380985195986042417721342579629549919469232720554716027611382263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f149 : Closed 5 [⟨89,4,false⟩,⟨113,4,false⟩] 139 :=
  certifyBlock [ev f148] 286 2838851696276926083713055508779432865094587280248749966506124241702409078276251099845558433540350156039819901449052104314847880835506096505038109701662945355488744579812293856268677939742767690240072836570549364258977288935785704628038478234604175234784076877125210652299223699733858866901348849401842545703990800852377241122424174190490888055541347915783726257405280220021325814843560723010660003974089501916629099611871307268255141030146177486562523202957773636010653737373019790614594714045046944186380078749795264288653714829854145801125774803182078676373321931893107401393781940538823588959119930534521962958905767799560188196684279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f150 : Closed 5 [⟨89,4,false⟩,⟨113,4,false⟩] 137 :=
  certifyBlock [ev f149] 187 10134492220061760014969548670480546611856876026363966260144474132895256186614797959441889537996380986465767142547873846933827043232266394844157814714058741024719099082885166730723956562095283411934199801642289070408058171370190374521976274101115624704564278520750923960358707943499797494292994448059214319364605058923608331069703370237908536131184899531492897043638026984962930328690082161369562803103203831 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f151 : Closed 5 [⟨89,4,false⟩,⟨113,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 206 60484380189363495988025474352552494750147073756901353923229389278016017633192469446506490961295769008426294614117479144473561525179399189280778004362307629367923860941911109230177084410929771840423557003501994027589467742746323257394678763748013775722960167785512556002122893706218209915982202688339899196533925698548083259770760334219670586090149559788798288439969110372985856574298718605334114740324920781514984733839506023116334071165508248708690718530931407665734140897116528 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f152 : Closed 5 [⟨89,4,false⟩,⟨127,4,false⟩] 167 :=
  certifyBlock [] 262 56341188591138352833921884170196572333110783043991840848683263021277473216251481949489140014487597864495880090120035162001991666450544601193213452970723038916082025465427844065542742520391743187951258634532877743438862501964624742843331431812359058443715186297749222536222737755790775565056589300452925465600866709968673628207141896422491786030699339744937131107532064971499887354937219699761536529474283111883152782902540384211855327297255153561809233223861330785190624 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f153 : Closed 5 [⟨89,4,false⟩,⟨127,4,false⟩] 149 :=
  certifyBlock [ev f152] 284 91078579266453210694822302433179639526850721244883047739668308204966840328856645755686800217355521112095039292027011819482691702115821245826745611880675451221999535107730474322413315978471452415751126446628830280176704431450793466800775296466504785306995125706807895603559311056385526841902973057753568751162881313949713212026793956844375312229242522776666114048431693978338424089357380097300462260635535277455071491644147794240372765561603707157886209287374250625003786722775113118372445038302327713114578257465119471781632794116484075093322943795576233046017526847747322968474409765391777994731553271 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f154 : Closed 5 [⟨89,4,false⟩,⟨127,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [] 290 12801119538915596675890922580777250305013475155384319463556496954022923212000318629395649398630842055257905734874585740325116572404811139479910143850246862631906480205721034918263116164021220538498673317821815401149545660722510432776213912750453082486509192769213758768704896863029000926002416815621917475861436807973812375669964630109840840401719104222118805457464638507168586621792649736926940663441203289848540700612723790346181631676345891600074296733516435296106806025059432135323894387085778706879968922036797890830844022130197788622364087530193893966684564658192817765240620974298456551935851709507294403272049853076680106121900455465559131430586597744 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f155 : Closed 5 [⟨89,4,false⟩,⟨131,2,true⟩] 163 :=
  certifyBlock [] 268 19938756044574795095822534800888866154827389103746573327861861584207859359693435322517198510566952000659285721141917924146822815687956724972057881665580880710700133368633383220061176480501402470736460640662829820595504283894772112849050849492977714156304609897806371382270144720713292730935342501245146638241103240505723586678823185996247417498145740052798606668990075747398390323386816216365580520574050168669539153863382842620368076901631816480448277804320480885662318569296423808 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f156 : Closed 5 [⟨89,4,false⟩,⟨131,2,true⟩] 149 :=
  certifyBlock [ev f155] 219 15305725830810359819636676500075824759083735575336621244637883981088409893632293516827238264583379008020016241380627664277742411199334570130740386178192551447809981723323425328568288629097735293723899674409225402287099463036652101827464252717222999583627786470006857699279904048077492704645481324313384719612104441016202799522125075921724077162954792613076192929816046051581513909733815048223575978945170026289365787369429416492241788178007291577470769245160604151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f157 : Closed 5 [⟨89,4,false⟩,⟨131,4,false⟩] 163 :=
  certifyBlock [] 268 19938756044574795095822534800888866154827389103746573327861861584207859359693435322517198510566952000659285721141917924146822815687956724972057881665580880710700133368633383220061176480501402470736460640662829820595504283894772112849050849492977714156304609897806371382270144720713292730935342501245146638241103240505723586678823185996247417498145740052798606668990075747398390323386816216365580520574050168669539153863382842620368076901631816480448277804320480885662318569296423808 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f158 : Closed 5 [⟨89,4,false⟩,⟨131,4,false⟩] 149 :=
  certifyBlock [ev f157] 232 1129363229053296833148738578630553070914673066692208765116425177913981518194213181136226350049324738971819190233029148872065198885528603457328709562985992877974520004154208599100808735613145554681576720644856503273403421891967906365716634013111028582551325380969447869196122071788757202094669528467773580437350472796197314496422184763393591895887440978166682435569991835392912115574512619194955902097904781720228124352529051669612869869223001934447690453839773683971761097525822358007 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f159 : Closed 5 [⟨89,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [ev f158] 210 2185133509788870111790881045158060608392063999102052742841323524357312357613284173435272805435912384777098084748441141040021059793975064873782822539152912263723415011149159999820327415815298297003569198803585213257511915978884764949476526652077400736698747326720704065580311767442791085762040563691303830460659836217584257219421654127221899324537692214401558100367922161210677141732465404261408679876118541664637788032881270071239974323996723017608082682546172955160952439287 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f160 : Closed 5 [⟨89,4,false⟩,⟨137,4,false⟩] 157 :=
  certifyBlock [] 289 1344666952019107506075766422967419503562971072541216900860259229990700062544520069516240577559618475864927421991787800681361179498328765053692476911050062383751087497722074124152207920770240413275544934079180686013472512214594378414291076691281301369913125682002949785233810065445117558013326866730072378196582830964032947781291575102552969887307923118540619295175039050020868189955762439420758932171289404561428487744963156817023384115473922082540763141457861427785480764188745996422020683599804568249720393751348356770688 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f161 : Closed 5 [⟨89,4,false⟩,⟨139,4,false⟩] 157 :=
  certifyBlock [] 267 16574295559585705542379807766913156438274819341621964676995365802830170481140680094692347067757077949299172135121710463212176731633985701323939291146436927364150999003138260297379751359064253761267527890028481904886271968568318019908153828188535603585561370578184189041472812918134939773279961064063739233434619907168679139421484356858722357381281913445203492009469988590314648704812950040322857797814906972907473756720711466251051243004794326180511084052003526528852477568118692140313985760 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f162 : Closed 5 [⟨89,4,false⟩] 167 :=
  certifyBlock [] 188 2190760260533064385017906544448396232690927601366641990615118527071500247893629838821298517820936420604497276279488870887820830790492760570697383543033894010683277785469278864195289936582639353651917340283248450874122470501057111181863475220099426748193472877476595812613032800535269836317954744543279196243563803237614176 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f163 : Closed 5 [⟨89,4,false⟩,⟨157,4,false⟩] 163 :=
  certifyBlock [] 179 709120311533323740180285778296749907003318938607850207956328560368256896563009121461671544793520488999553087525992379403279349072865990680642747875096868336093199226221397644290284329963298326124578339974929171244916111095291793511063766809232562162836857342844133509974726169305853922921035179617402026109858390137715584 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f164 : Closed 5 [⟨89,4,false⟩,⟨151,4,false⟩] 157 :=
  certifyBlock [] 232 18332861984334018890008713794650118463670375018771349557157634712087585909537515318761835557664539706042901268627907172273038116155605895215213182193046920675494281725164885893901110962666216536937471508880279903727816152151006986983428605202187004904911181048365452339343282519235984217621538930274328326824186248236814959615025140926722451407283709147341413031093048995679902709773970365755421591071765538430223072 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f165 : Closed 5 [⟨89,4,false⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 280 4804092145390381985608705392366869071280990055898358548138568120020162626253105268005790343855985687931126981475479493748498642537755692011767125079730377449337409188741268545948717449637405715964932648937430030179009316259343755432551579891402162896701056084307347078247056259035565585109037603843997609520493328420461574358789376227491518802925482283376990216294793879180570916740407721477008281276528459069807530159033740802682194363958045850833187550319724027720427263812715177435956513952798897725997792 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f166 : Closed 5 [⟨89,4,false⟩] 139 :=
  certifyBlock [ev f161,ev f165,ev f164,ev f163,ev f162] 277 11417407629009346258474271246555264449615517676345691428606556696911760995901732655483977704028223731829849161304143970802886673081300228431136648162192031209559830605026206411350197677989102507686687542313076099025968575520801142559547195787553948641115593331305315160863107311716920389750078238529523368479737631381680997615972236766943579160244295163150510332070561057017295645063923067485611605069407758682733741412689977300280577106983671081161487808822440858790992374244529803686874724804263598190926251097743749667600597867273638562286838221303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f167 : Closed 5 [⟨89,4,false⟩] 137 :=
  certifyBlock [ev f160,ev f166] 270 145835514087300906679967477763543310104374854378095972366001933501152562905441104180984415744570658616780670548070350349294095858810194293606486583635479210615348121512685142636447852979303890613845085800705662502292515219058177000918354361060255100605196980817951672623606269169414201555172379973119740506872100407030327091385905547668017438111910316555985824630491799005149148456743671804209277793750912847021411269052752647992103017627129887102484307411353472502168662375816517235744414725908905729006870807128623390805594580940026869986397059521793767198857357091831 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f168 : Closed 5 [⟨89,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [ev f154,ev f153] 245 866553477747394786186621432945518050373419722881171141962029562689728688579375384642110821254342488089389174843636096565242209501064406655261824469900424494684032323383277024388291814474506704479366153890267899790901718979769449784234470008056791171233485562432013990153200495970735920389227576150256798675067470667760423803627297181147348392846191815142872824016470800105320111967086434227830407220535863346078346601109689256161468130491712252193186125366771195081178858307932043367406487878714668781675432837577761657679876601428962138440493042714280951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f169 : Closed 5 [⟨89,4,false⟩] 127 :=
  certifyBlock [ev f168,ev f156,ev f159,ev f167] 200 34705891665026065103887719733553221277977766419169265144593889057603063546288025249282355950759917440220000399310949449963699072540986413358548723750121086731054890352426017341219122508834682118164043943132116333005750113023790303044778021611846787219182851467479063352267026487697498645180382873538708782420531033102903578341378351319939497924643776611211233059864955169737646144987748707999236330092403005395122438626226198140512716413220958122490476147273891768311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f170 : Closed 5 [⟨89,4,false⟩] 113 :=
  certifyBlock [ev f151,ev f145,ev f150,ev f169] 180 804505681158136901613957598739408059404924204221784805556358021520678124366366053340074339894405987924652575863519277432923867105798581464099551626787737724426505070451346888960435676433017207854604127110951667270079109935965502844410983967890225040764317280916527975838276958500395218078983989354058755390768165635129157123009671985787396830475737331148490175603935199245852590107453773673663740482398030513551340978616463404230647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f171 : Closed 5 [⟨89,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [ev f134,ev f133,ev f132,ev f131,ev f130,ev f129,ev f128,ev f127] 173 4361605239981527019009932688979925598092894656193230759376220758979801788860113790841491494600989734558345731170663026400907182697591813400435433479752546473008006952883223824883418159828793224039267748327493630322617829097960787572512173209810717611099451515954116673158111320341571975118548374403948412850776667791869016322923136432408308614760684522476384794037529002891808759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f172 : Closed 5 [⟨89,4,false⟩] 107 :=
  certifyBlock [ev f171,ev f144,ev f143,ev f142,ev f141,ev f140,ev f139,ev f170] 135 73125781185665812261963679152738654020013737295826363048735158040076981792496520385302717246550890131343123879658883019041737797093869894343968902409709033984491029787246516697255246980915662994132387702926483275831672613095805008359716145450469514574106886839716359188392884058668423610827767015801096024651317833719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem f173 : Closed 5 [⟨89,4,false⟩,⟨101,2,false⟩] 103 :=
  certifyBlock [ev f105,ev f89,ev f104] 213 3219224843204792955693297726227160605180479113173707556718860764792490807221246482976798080558569455604828290923075016182410668843658404294852105718285399951261036009516475524071332026140241566019684648913964121954042648341383498020248275879918798377653788486841418433246720290051574530333908884754397940947143357235875905655835498436697859389155376761614375358992349831057487519223157945083791159808598586884078179549398994516111649456572972595625964042057351162233651258977015355208830444318598138395453160376450834245155803578817093622660036656942779655671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked89 : Closed 5 [⟨89,2,false⟩] 97 :=
  certifyBlock [ev f1,ev f22,ev f173,ev f121,ev f120,ev f109,ev f119,ev f172] 255 46731594261995951465370175111461541076467734935013382406604683942069554881545201266651768973023898769400894429187677265929050276961198165376114278856178932619307653616359841770456809896806102262383420624469902226089065592438070837464629634414600156021072935926466515475567961648702943797725161627081158233719433723680052967765345114761854445715689142878646878500102223418488384708774486821454581234504871165145961767494680313339987605596287645124568583453264585996704364166697079444924373062867230765645525978976873451117783027124519408359687921461610070194409063591688868293517032932585081422368212965798641665385223489649426644496036713008135368880208091866599602258233661620056979745189824484544671805233083518143055776454696362847140923953061833056395222300511386760671700096033447982966937634806610171892336799030444615419517871255543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c0 : Closed 5 [⟨97,8,false⟩,⟨101,8,false⟩,⟨103,8,false⟩,⟨131,2,true⟩] 157933 :=
  certifyBlock [] 7 237410944429236191577655462253214267226066860028 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨97,8,false⟩,⟨101,8,false⟩,⟨103,8,false⟩,⟨131,8,false⟩] 170969 :=
  certifyBlock [] 6 4083346864676393282921020300724496816124 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨103,4,false⟩,⟨131,4,false⟩] 116177 :=
  certifyBlock [ev c1] 53 163049768191236557536250900907113535128083361873447168818870801317374181522899836521575485736042160829851774088420730893658082168576214039495230690684318616648821246323911777060347065718659289067968989749751 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨103,4,false⟩] 163 :=
  certifyBlock [] 297 11939859261282919441526060255373761974415822968158137134162113705862515442060411568433585835672359174590803268721320337074680539546849809578094064455481038736636838063340756371871264363711657281400986609610986766899841789514256889044116610034744611259222270179199723429245635799250523865809893396642975823588337645473011507879531003991070437238417830582006691587147165997029767187866991103177684015217338324182601691656974399741549118813586700487015323361760449921935844851039143418173749526703592236884200400686506650397811972526625912401909003718993797482270003399501470050126039826053108116894809027515817507759062956081824834518759408163396741556899735195349125211356703693631968 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨107,4,false⟩] 163 :=
  certifyBlock [] 298 346129002002561623079931455561759210378648707266166358424248000370108996257199282165860350274350550281408070159455191681431552491892777464399046150045804192755099137732304089860587451925831574009436976061327552239493356033752856408617056560915208270431640371731854261900117019001303088423573295034608714430075896604100511235876792158305923983418676380765587188294292292073481236841708572963680462816047488280138409513522313091281116198502563839681246246138833388895871950144903199818504417864795255754817440560194596282071424470823641530084438341489249584981215408741436980975013549631380327198814232750741471597491389932346322636956800425613801158785722592627180016 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨109,4,false⟩] 149 :=
  certifyBlock [] 287 37372422602603006790799098652599511389389989391595991701082880615141864446217626786855999786345767840760822442641661127308093353792267986506556485762756916932667088162085200157622975399500068425177917973585875779766918003299276179877270978088286270837195694396065659453692613816998109272377350291817304143271367132183564730281752443226024830757531528097377473572163012459815537100076293815905982677981837030934793502826123174916886169203527417056509583120093248568103149372621427511029020944800215948396350748279792640827302662267160551972860494275110561521052377435266868720843075682649942355735253545348179573101300722960653517184417822110653671407945200772870477955440 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨113,4,false⟩] 139 :=
  certifyBlock [] 261 36756186115316324388821010714051574923920682390773523104502951511354171504133807508174283185628263008779123825193195290738905090442907122924797684235052911719760790698676869062447102990241694089839585066685014245033527921688489017115450883130434013728281789289196213073212501017925327099077092439746332349826740486354768844347247480326255181287803553196072976261603658029376465724883673779051405882825754446728932829703254419223472625314542836230102020539374370094008061225976643485226967679192222364283019829905332930717864062640376673738158041437429980518308540057570615735279874910192501763311983166021038304 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨131,2,true⟩] 137 :=
  certifyBlock [] 198 1922818516813222356350995489381434044528625182704232968789069853422482936167766663646357414182035976224702494982793655030790136863149010886016187663698705939258018206351801575588524853769519227066659675686478253881016266980400259461064923721746549551690826945389819688311038726781678160704742378658858553771205293417700379587144520491538400027309955536650810149481998602241238921852165766296887996966814221304540279458253558057831511255279393622338652373476080 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩] 179 :=
  certifyBlock [] 267 4166332305376231294808786305554765434359470409957771728978968295695207223292892433024024118695751320030204148845253354727379086086602778096954211901099247793405002603515946469535278356538320971612397488780590535999929385182582468140233619958212899808324621368191238286258792212794140860061302327712734888282325469126397243984568452358113211934184157605489379443942636422549703797435294896042868326277490449160366640631836565338641456208929867106159119014658257300882304 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩] 163 :=
  certifyBlock [ev c8] 277 804158898763378348750136075470751688066992413476237207372936935983596312979678576979779475259166920693758427497183290509714895462815833536725825870928618240026098111058262469207484991125140441122214386553249551497041387922591361197732919477943981426301182939807160322634448456128579478475078467717496314513461613788548490010663342981589329595060766966420443963333781994864832222310855892640219358798964611353431548639119971061995170472407930841275729665324945228568134716995562064608496993934330117281094322011177387898002303953795723412695179225090568852342756607685774298206162519837794368499876343 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩] 151 :=
  certifyBlock [ev c9] 229 5037541194968514334758294418004941939540813428360609098317540924814564522312760209022682547803286512894240418524224183391411085623664194145292107468402936744293735583377415151454341735202950836990907985155499014850830626349810284222445929148172834936276357437932346677714488078600745962969399245639737381195832410956648418422722303887694956936775449506597659009659791554172173146885175358866705518464346241019321918289137049701509568957326135843656266744818244444384471359878471559286977553674023322169265974280695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨139,4,false⟩] 149 :=
  certifyBlock [] 170 3904833477933103361298224572796070696052649837796678583593603934007227931386242055036083761749594150593114364854133105883906956368916496740837804455528866248801924167566465612017203173335462398276785878617236318164542745473318802276656543006322364852710804088399835721070911752160908219628380877227839008253637203360441101657763210084065850045909753857974977875688590715776189040 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 192 1052334848132494327251714633430088211296628217556515117766674420294506005057328982694870250020495035896430893927561205623954932957433574481836417975012644017374921322320658892351982845636025071625851750317553200539709073956545806333571696641587420028619740057784264555231992296658488279113043940558892677187659201470783244103336689703347327644513300924582376486007496530949217201114726734937769084073901296187003595592561504 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev c7] 198 11182509237035861814940254355341271722880574597847028502772591205369482867982737166431963914049440845246369251733346134656450603368118254720562764047100781086148843194996618042328332563810367513840572141758465079591523213086245790068597763341283932241452718397272294173638264315767763140163846526016626543018200293710995201939840592019506253547433137549321498574131610531363278367039420999246169392504780824004125631454804686734838959619301194975050113977349706572528 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 226 184341579445037768036589119614350195295446540515581939999293788569529284732221920066964495509552835390791570147165750709848287201999214697398209584166136617410817228113339198225947460973127588476877165539202533196153152392996020755878638372823390812117412147027484488115904267209541574823296613404692870209357752522478843835558686754208891336531396101993638897091209202350246001273953007410375572080151736401072851862915516571519352999435523802709402138108110320515251871007899308137151195887085393792028491129484480293658319185375456 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨113,2,false⟩] 127 :=
  certifyBlock [ev c6] 164 343311136724683582676674301918417730215706949666288416335077287294522746484264497447373005367276106424310023733365668886296553847720247259370992128331268700133346673871200877046210537849208748266482591386905163020146512283346382838159817650874066047528376225493817129409748089507991505518918991482058095812554787031885123592641801659962759413484093855947129812682212607492599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [ev c5] 191 239105133007528030801868766538080992833893348474152744701760711948823681867155236894710928229055278546382164809452794747445257020423009848395484261296728326553975652503444992635116637866583302689424826977021309941409417278929832961586497333601755623848252361670591982587392733272282375392528785565879599562083814300987813548747059668013914370791914582813340578864416424186000309865953772017213452837953957289644785910497533057482049223868333281792112951964849264417857701252061257675102701184366248428023 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [ev c4] 249 69559913098282519742878292876337520540222806860497856940722623735237027197779042116739179037201660620003538714642611459330435990680817725703445997967908696523465436126259412046883137864655398340513867281584937882385788119107998601599197931158209054533411132127396150163675732135427227366978399544951804449042146999725214754914281639360948280163886295188338059502997283504681884335173602857655566990821622980650588471481829858395471277010959083469441071641172706488718709483313286738328389862198458364717848068330792433056181728685491182528378815281384198930823834412582539975360196185346302607082188728961357347867528344406377291832216468065125252278585914818209672319445222939132407 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev c0,ev c2,ev c3] 208 34452557787608047453137830704636666427420944592209995687681517583523698802891121029227774206019853900211933221357857895417308593491304877515766075011762811840304018589476407128779965292711187372449819260921444735453568851032027802101293518604704340590991274682016287569339575280683427027394393862796994126169283167083985596117876094882495919223828379840435936930003457191063870431136942002160635756254213620223080739855018987455552382156567764464924795520922029789458871059135976084545256342347200475519667475763921141547249450223954976438908378004099582517400050856388488113123062667435353854217900230135 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨97,4,false⟩,⟨101,4,false⟩] 107 :=
  certifyBlock [ev c17,ev c16,ev c15,ev c14,ev c13,ev c12,ev c11,ev c10] 166 29377143279553164690081539989265797613808719780369589840076042397794935645105914046596315107507975727357239961893077853771708679271625532213157095471222904446633691320420505159943989043768335804927086907390333920484731054027169657528414055345330350807425485586057274747108279762076583962612899497051721233360035038204808186213686047309550028679121238837192716545045848589733879 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩,⟨107,4,false⟩] 139 :=
  certifyBlock [] 296 321563973556625910329439079922133724134512891529770317624032288267346000013125981836386944319839078671323523614731783637001459257938248924889784572171740525835437272516096978427160376922839245758991628688237655312205960912147514915311874529961115296100646378606078310968050333803571486815023201397661646050743617847948107469478269623465201257966871247559070994637233665468253578637079059675168946694675019069065110450362977036506197309501536766718131208599232083358633185538002150377722057380593782418687780284043331563238739022843717352020617501600578061241492610396558663009481101547176784117159037032783761789803814042548375036534846039063799328926761302126632968042879897095112922930369610773326269692244448 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩,⟨109,4,false⟩] 137 :=
  certifyBlock [] 288 24184959463267145471017271747787739552740737179761609528606003315371274686860293094713548033118916867681575627328153357620430926276272316183293192499100433631744259497798112841221015521182991647158806643953493529945941896053445166030073032289973862469269073394374598515519205953162901625714598244589360171945874450327289785136773424638352506662786034827084728085125361149183248648281058057950227167771360231363091889503237059289970010102983800176370707031010336057507670484975884905960166597403939433369179989464511089194932600586535962211631742831214889262315901734461344989661129300763973287375010639950378660089880081721826759072556080165106570612433573310047167631384431182380835892603770386968928 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩,⟨113,4,false⟩] 137 :=
  certifyBlock [] 233 128416191390077437716665957011857662651934627512772858697222078150689344977700004594567927863798960381194967016192696452760930236563163827907641428976401666224675268068376503361857692393273785419399221927876803529892351121134195715633090622517722963837588852185994778467011145941088696695466605501026315446569800452642897934472085479556220996412253447237154567561112565228863763895316230481749795498737065102521988042773364860769628639256248593040778346867842059064852238071211457241615718603420661623272007316490097515224434001227489750839562623714095712 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 201 1728938459231388829586058677378314210898853563413232277559368830459226363213601067236884316390774561463407290498662774474136648633569072805677292417570227376013095770546762261723746787746933207732076199851108192474592583745825972071818265188821240237446082830256430951247189601144613304956817284429035652133398888223402035169446398524979555157470815751595483935351913643415718802997703029642978068831665645291263321051634047756751225764252451522551837536 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩] 173 :=
  certifyBlock [] 276 35693755757250944930134160337192061751517075633473157547921114054674265111711589767534122926806524972087114830441548049182002510019486847433744287062896503284307992078056120565788859687456328789141886865097313688582292440044671857464259703472092086927704417538597458191460958440402538643180169859763552051090814323744217914211646361192893448995296619794190614510763109509695857848816061847426227071250646477057626305987447364437240727242704508137764371081571322934436248245041361476967814333512680384 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩] 157 :=
  certifyBlock [ev c24] 282 23529393923746630835500515858931358143260318407288695239785176097663768267119796093485725665726508370787030748853923340256792518588030044028503554872858760596506155031958475348382526190348803033444512491516763078458741552732759230984770070667209225742820255202827304661462460763585217731738953753987722108725041611884518814045522486329969170621568166691691934559864174571615807931647495031601704938355263642975566951687358941938729732791174825366300515790826181991047105589514491563267745788683266360308679671818298840535727667399148421517165656645751598710785442861719884261636364691462287151711459434297689564404081623543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩] 149 :=
  certifyBlock [ev c25] 246 16728490518734048390308806675069807952920052852334719879510777423255565642923021162148377369904029635259983031701514850183319009149162912948459360766302859282238765539095287891714890203173563577403728295714730120660495295870645925020597230679719003699758622971453954646407928321205226614301548953474750618983115002563069217718857191312623611855602659658407371449695862465669077951227216335273120678903554349258260629613191173307190148127220543614004479633070477255205031531413997496985207702225557053328197457034106538717076682035095031083060940110764845984121335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 191 17413120747137450529058114916509227315226149014743626049446077811695612912342823805863184982216752472402193801777493559542492680183121555735533466076567366966916466255583391782404390721236938430526061718129891112798650931336981938560399943884030747643279659165656496337335912147068417296923503017151950744358867945631819412530180930518651367400742193821218612501401517144066598949857370715667094141754672748057658910882333508080 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev c23] 194 4985137328171365347114441038465462703300175300762038507469627261001157009428840490485755336376651571033466407472389432760035559403324040576242075932921714946404788452031313676890760756324664528310006619245858755099581582567382756044639416008559944927624900983029117124686305483805213251622730634634044788899498911914643204824897283189780559546927467934409461825885827839098351291450533885741409756474262247316483378837385325055615149150630009484607991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 228 6006462547892014590379591596984127390841469702674085886878211124029781896224367210380875052487835306483638182980520312825492494450634386066306288181099159827077245733172135636248276552209888877901483303745027796250843693981197960765554022475817060042205025327385699059099007698181324081884682909145816151203901079834317554868912462281666853506444983834628912684162445673312031974254246469981785080201697336240920234632739732836784119321676081835027654218342134353940176271631880829090449088149404944435466795286000393906879623988859072736 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩] 113 :=
  certifyBlock [ev c22,ev c29,ev c28,ev c27,ev c26] 288 2503785149311778403639417951238435640159946820359585914743868199775629254343633647796643211102021946255368781609844234606426661157484771249467900056361802436452531519026247725231058925712563777456527029678076888062114731932882118504570019436807185617394730632171274528624685587062707949345385624735828175142173204357648932174244410569871898908308340182138697212118772766377297673071852960391869793836459547875534626333065842968148938151936883103111543903579567601699244319514398040255816727404138064836222888011445596635684081367154796278178961724202935431254267038075147900283519650473002577973548891476052575536979342977297209742879070171962210297903049685600759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩,⟨109,4,false⟩] 131 :=
  certifyBlock [] 297 733609884239671919872193025290848066751207864701389667533522929539100927501438630477769806675143629592430574978103709281436170413515579215430742363262957523727124909322944713556693816229842855003365929713036724025854690487776381332876952505119024737257180030644716906832233615289549514090236624651485201314684447485625494375641660693778168726668112076547201374432204334204692902201295055479087813588510343745928248847373736996861141859582637161539754311941578731796231706507366574364761680766972400388248352582143695255914640288572733277316123727435623481602286157626475673764883727605705128765445321177866600392769697687927627612984308222118168093819092258330428097550689573054912914619396868270003725791840 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 207 1765107143065134414790996993167624845113875328555174852393607834318157035577196853443904095775934042065277419196689393448406922236570104266278680099366093172085256228863470623482229993871503672625286790558537371928412779665662421482202441090908449212380355380891982555198155073058183527441311033262780059323038235669736613841669617956922450912486115415358841147472365321552873845008369106951178817361124028713345085495752983995879332608125855509283914096 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩] 173 :=
  certifyBlock [] 231 2190299789246562226357402197138167043280614154084469391586282593086584545392178505137653553688889852940820502379443447114567489788003920540376089373938487802077674731558334706162600274524773379709861245409018854272806211618107246889348991020257469708173404864758337295785223140623997283350015919443144214232080455458162474401023139461607250512996344557218221205827378992547870561358300518879576545566929651136 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩] 157 :=
  certifyBlock [ev c33] 253 739445311033710563211990256139590096354175603616303830023926061827481937060362822808368665936985103153843079381000226249039347658148640303169165515725289410678574519186300038792510973674172512032206286245363865080593357496197258309270684046937235684082170278232617519733296550855684289509651424163426702051174156903255543602269481614470638730531324410360202894207477263234804019474362326449773378733429872193128328706720756110280165375014353270467311011422121113503157125052257712407543568449209148734194659301901470697486053262885367 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩] 149 :=
  certifyBlock [ev c34] 209 32098435797203651649252912336079876891396193277078966601030011826255810381185823494978822782448913853352173252466466463346659696396608904523718731341995584478261997996496241933685352759396296399545635884786550097313234466623652417984931113158521943868672121801421840221884950632377960274839926683999439291255298507365985567588764878340799166158632807660829909843820900313681036181701714030303575990902167677636961266164828930436242732753782814998040967654703938956820983 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩] 139 :=
  certifyBlock [ev c35] 158 1165218919987882659349256929328348067749836073772103972951063078484936587666986417349102968624269748991788573118226606257476044737823592225587087071677701629708990701793798502486200393107870069226483614727847827920347794343830538846800833291025753787225184933669691790391851800933016444132129217341860629007114480895421725792569387053120834395439607 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev c32] 164 84104210593958278118720623245863824212118879912960477911993242089388230821688621989802529568410572853629140932718124154617729145705239531322627820091915090729893846731535086992130513036700280369082827712175395752711057510878915656503629633194786609324833545026402872871072752610927726898390774933409836523850623834090727694597944059818275696377259290158385159599872147959 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 211 221271993998716816478809794144633559730493662851171021621631584258856825480263357288807419784929931805326524172953803190395282863225802954551588011617509955568954023885122759586591561013891938447631163517029508397843555196802303781963073712203630938004239276073656455496397395206377789339424535794087548763431020183860529518694588492820987938404706541242075681549800438611871989064011267399912401694129276524939402241241756081789238756809778086580632027309544675996512 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩,⟨113,2,false⟩] 127 :=
  certifyBlock [] 275 49854439631088153589865505214290852071802358358038171429013438041671539238940100812737053932825892767794474287068603147775710799003517037663189901944103402056882703204892408500244928676810364626747458334992887430084540267232745499938438871665311304343188401039311662830418554398709721578774034758252132983533366520648772745667376174301970483156174986006496920282760056457139889969662664942887326842847705201147711052541652263452426461280287140519771329821029732710059158942509051022585133342121201123077880986333469094139293732300706502263687839226041114493969055221530868851086500217141958462474569584270414152889291861535500569926204418230679840773030512 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩,⟨113,4,false⟩] 131 :=
  certifyBlock [] 282 3298381454250997714575949810931080900173230824536170722313772116005704723344421053917484260370175170381370944459870685858107352497447466339839190009259353868818161591455679714447037615995219991531052622203946601292695598784016546614400462768302922374321949741955488008652921632481439893504827595621778835573492374282097828703672963914369460577087878412574117486579330372262569719251200393387155180976938461204010598998898322433892206052650242401793710196110290976458052826585079585451072832649474476152588816714297682400012533985765487798984850447423626741168126892754074393477849710017127190498670008185712238210688405598703571956576 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩,⟨131,4,false⟩] 137 :=
  certifyBlock [] 170 466221313372938191209877769712434745643154375772682026946847200690418530013484665034365463503710552124703978778453288925732788971423019919682693185002452656776978367062622615712437711330046072716602540897596754745756700665374484908036339032562069083546520736206794789050960585173038857532017250395026552809889315903099534929002322602218324450164547206291954447245211431236192 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩] 173 :=
  certifyBlock [] 222 927628043494161960231793268017366033037053611709347869008862799740893655025195387279946203288975481624128561466289079957708145159115214148720953224723014157681597664334770267046153312227602285623258523416985304430570251985115948547723618879114982213662786512195029459962406110393776372108633884876803562233463833703480386085805575797455833773028549821010748914288002077526192380306506464 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩] 157 :=
  certifyBlock [ev c42] 252 39135588535083079550493609331771219722570794570361337899749788814025627565265283969045946583061348164319597639067411903877124233605021590251042271911449517041426185001889142242139560203878113548267834707271290902756822599017529197090131467230903684138366358060850924719103695180629276513479461806152833374708321514987909631748133057238677428305849177495988829774918748360183995460748453713974016273920899406086315317621032069990392599240790864585387043575047497845433480210849608183492633260467161623636206158327 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩] 149 :=
  certifyBlock [ev c43] 187 5487329056404896341116533077691506275581679090181654781356741619282612268751044621119220006940789389402157084700260940561411725235989117944505958145677552706201228148994476684676977391381007847140513436709257408776871774297258284186774341441711500052230375703325261650880606876818121715346222935327635039595343076826771118358841235815670002479158115031821116889425554506852243831466512479436115525020500792248403179078135 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩] 137 :=
  certifyBlock [ev c44] 275 436444945806690298608808852226440473472326452077057590249311878949180557404247533536519399939741011799586179204845181246846318339956105401672585815047976656573358775019710763993823797618235054702583676023569234713382986798178964481840810364155410306950833342174230716929590348338544634266244580933634216636304210995637313678143794753196175302491961752596377448191266122776323215442951446621638262341322002756063621082786155929461536301361148247386577157957660654006194686286385835773834816893685498891719680172654531747128252033031395355321847371025433159577009138513385825767147827229773529273909982705109322104771969527 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 171 3690670924507170890354468187033509143290244952102979283237304514539618241260008586871347613584776915140426526823276270961653273667749429196791040858941235876240043904271055954420697180477506427380434632896839476297838393520982990197823023990350965857628034054780464098471839791409108353285519512883979223886912658251600926456643834356612541586512594734409966999917122636445350451533365744 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨97,4,false⟩,⟨113,4,false⟩] 167 :=
  certifyBlock [] 247 2844503106126928456877201678339858251189169365784126064351582812629972301675858519654527525361142722700295800922430087192637797112066578932998835243973844446307246557169539521931742370928114681733310122847946308670324095529494584747040957534006396562106123743947706992962784601002723980724360507067666800309661508084111603742401275559788987634124718502865879961127916299576851580817993923276779333066952877706556045037243900735322482899796704 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨97,4,false⟩,⟨113,4,false⟩] 151 :=
  certifyBlock [ev c47] 214 765615939135038715911409855448964950372697613850476302183121871121776475982398363302520077158297061987827930837384216664504809518240724122835509220223543716546718007414962302335946250905949541993555127090307786474056860156941018305989212883053282464108386887839452924493601004110955824692173503382489762795511086820501515009933014426778735926044514965304721000906882859546096780436269350174222250991465243277575540505481140228425697447960537975226871 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨97,4,false⟩,⟨113,4,false⟩] 139 :=
  certifyBlock [ev c48] 215 5876718813917495908439304463938925551540853696884637903825185012875475887140948548312364407592833801960053748097624759609719004062200393918191839729914695876608714673773512829900388498000897305486887604357604790514448476120820093581805908699694598623144426689987737577682953627912033358657318144237985443828733951927693267434336209106595177642266292103627656102033810177693018192315462722854049061624510525312308440739817746077029357515648269061085596713600237306359 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨97,4,false⟩,⟨113,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [] 299 28844071629081843471299156734631967180836357631485736739678068773987574900454488691323434461273202947310034457857864974494956959669760921488892498360630271190876702907925948163666071854387355614041703791707616594563345224502328884762046934044571626135517026784645680083364675127104861864250807057930716281471343914990915256041840649562124291304314790766842838050177286952926974476006521345103425499070518879747503995253695340274694345804262276542090215035334167593591123969373418735980213756113948276884041480050848119845330327294054399390658980967417334280558115989560088101461638882881309997973929743936360371620850338611380262006991890817904865917634560963948259257270768 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨97,4,false⟩,⟨113,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 201 3126921249916349299769419029314513351614889954125143932476186040130112580236058823749111477619596115401265222228922023639922794328574255496368157208855538293891007409047234561557928169645452320147823108000453488519383318960223061726005525298466498835621648341375319417928487930852210716145933439889394146505763974007724835867776470012320545576771768052502777042175771373219520188689138100165499980863778735187139822854843739497642141696349413736581390704 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨97,4,false⟩,⟨127,4,false⟩] 157 :=
  certifyBlock [] 251 399011480303639964145234152876141560834807066298297660715790146087051690428963835044356950235541006117632437756295498987739030074527443413012519101676729669095007581760959139735727109560647686959306434749935909211061258704461497922217733783424709095625384548656224529755775459034046760619826493259783266888758185385526365373471442083930742283394585657354038577200069154176660154436736858750175231047584468969734830261645047208867251431377104644243513131744 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨97,4,false⟩,⟨127,4,false⟩] 139 :=
  certifyBlock [ev c52] 239 222005624454569867685053637919537899096124932590537814058855575469203405735227643027314142576971092263323400933689630958471793980723479423376650189579499370801227272594678603559244488847385790709850979051043438255145006196266159820279897469510858022222641800826385845596398945243156598084103041513259397523450736388440178703347783739810638271416809900580563224847521466606447447958322683942330972076624227946147300438347263667023228287704582704980403836135373461125281153179263418733822455 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨97,4,false⟩,⟨127,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [] 228 116547205984909092837999888230860835704504507165720019097154412531560996096766742243363515508065070623549381709364602241197317461966500366645877562529645684880923998307090667677039654370857775827395989343823766705537932439688089990669638694639061656924129334188834660492427028230467630613459826203052594228896858206040971390669810291176430266573907138311060511017133903310197679370839365944824628227976515252253057422851767571972986322062919985351290322367757722119228028148279070572017692380829544800 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨97,4,false⟩,⟨131,2,true⟩] 151 :=
  certifyBlock [] 288 169028965592450398463073749509034399293978582638176281526644892588669540264045129238739103099336282473905163491223188897918949586191261652674578665129031747672391826307477612959175713840585844637140661594381364897123203455855484195446818252700949361289051638097668626175995660210747429388040059700322960604172587864167770255103927286553299646659857127742365668770155325212263718410959037668693292401054495443838654378906999853801917916798194605048422811403352664104742894152506228039856065202848751086582312189990851543776 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨97,4,false⟩,⟨131,4,false⟩] 151 :=
  certifyBlock [] 280 4804092145390381985608705392366869071280990017333359717402029576438438319429597221379114645837270315777947288643849472518893139369577648422060576030523464138107041005595528800504091625832122582583752009326419918090169836159015406651373909865236957335729071548401991018458308712996015700685598941408542409098055208491196604968957636263211965078920015288279204400060692929858650890990455807902220713184927346158809473681338338781596914700228646126396694771309317562949619808975940525013036152602283433608839904 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨97,4,false⟩,⟨131,2,true⟩] 137 :=
  certifyBlock [ev c55] 254 389727398475957291168640340959549727961510882608827287661813419385655086991632508277642617064744696697811532466933231225850821791610950452359908085155548194447404814730916799261241011580084283231995345885814988412126275517743877689315167011039440962003455621374398402987673623671220207123566450107621057160303463792951751619310349570455294012129110530415990307591134662233728141880655975099271094090337305914438669848533471516566448641408201566550293175999952089141893028357308097345590864481137538108748551917234029047 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨97,4,false⟩,⟨137,4,false⟩] 151 :=
  certifyBlock [] 284 39355099338663760797352817263180695379596720014431641867924034652276024397029684668253588510222653916323970908088136329732417012924445944436549207501239124453746884683635483657389460368667327306975475638374452417739407270819980038083574798111436654139128570186202046412467758231324813446764991080053792715578909508773680104909073662801549169570855840177984633771145235684272562405622145586516118922117307328420353904454567486709892119447705917890898808610810971196266087661991822657300256346429268455439431449472 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c59 : Closed 5 [⟨97,4,false⟩,⟨139,4,false⟩] 151 :=
  certifyBlock [] 261 14456777828292653709063197333077210757903668869403098376014203355553819984476506958605384350930970983739572313365220942594397546804574553841291208076888468073377219367433544202769184011811236804371968406001387877401318385284234123966645555105012461492705578178883421925458806436295931030359544304015240315551190737042848102992118240477495496842203157145155533860016389541080996574384408223871557326018800030815273270783449310417691294820530045931922399159560211961314003840 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c60 : Closed 5 [⟨97,4,false⟩] 157 :=
  certifyBlock [] 233 32553737011545925859642245628418164608824943765680752453138348322320080057811507487931924407979375309923753531727211884551937895816805942022183309858207859937246494769832811802196021064921882273028260901721491505643041404885785540758481438300153528767918883918224919856444571207054120790023449795480699633775605473993090086553489890112936214258863797743657029387579672430721991250761378428760493156736 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c61 : Closed 5 [⟨97,4,false⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 227 68676215109242454516717050405587070378556323017594873258779402433586716589517564059844385377429012775499839489004605906622020367947727708261324757788248019188201024056469460406323417992708526864327452438068899034511735449302295277953581845718223950586683491090051777455535985312557082505111809947531382648284445225916640544996614114673190849122170350048710955273966823851445110303389810496080494426178216832 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c62 : Closed 5 [⟨97,4,false⟩] 139 :=
  certifyBlock [ev c59,ev c61,ev c60] 227 64341172541836762907886727730269890159479889968383468823066433046001018204175713142834831985290957400022855838036497284099350639113361909874915227575664513576143666966833371864127091070907846538559444325751202608813882789357269060626613173200004284356621781555603984165821819530793025469200182269045023158477649824082207692380788059753388734969638838308769878710402738712302608128662687802783083327338378983615835407863 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c63 : Closed 5 [⟨97,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [ev c57,ev c56] 235 483275507135493707709860960227760547834478539984297306606493585684946138088061154306191763382258812472788550139313621918795125435315313826423374839921108629149533759811520807531152721289083464304986871195039718942865326856366301389188424994722171337504063765074882900978156964724876473095764370212622595962579266643292565871009517331253570299712445959795735044489488402552089844250011192395309469959556210379030579005614333207561704602246590004041508955565580054260604519798452281226733290487 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c64 : Closed 5 [⟨97,4,false⟩] 127 :=
  certifyBlock [ev c54,ev c53,ev c63,ev c58,ev c62] 230 326553831512174617848505126257869738434358141360616882388965994083619740835928835999028038123924925658027630019999374394912109236665544981454319078532487055849708500151907717754159299504629097842321688732837854162994056734225703746016375701649841545896652945314819638156200447966403278562883999411739048405687247047667790794034904615438287608607893227799897360074881813348142637443625549306045703145042135427680002418972171754190257842671299854529748031994730886451692273692017296337399 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c65 : Closed 5 [⟨97,4,false⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [ev c40,ev c46,ev c41,ev c45] 199 998228587886141384869365263341522803805724603159786391098138973306433213795491221024075355652260677177303647531629728233638399675643977429119812409032763902484122917601962135205988805397817953513613049056931445487345111254516294472319828834079975907942276058945523719035756131043778754347023734070942923307378530997945026061815248602973951824672564746949352370234647538559913402859940446559697767777431189731970037971311119221751241411227389363557626164471799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c66 : Closed 5 [⟨97,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [ev c31,ev c39,ev c38,ev c37,ev c36] 185 1597972873380039476040015099858578162370839259638335381662575108933649263993638153929901807546061896478659920526218880257245785701795569041559271964878945602228513219790054244666106077353796860494555270769133794123420856445283229923010204653969815761960793094099412994827699019925961152467461229084016793615717176385874108041814452030320143521375215717119451995350431192700872244525453602655089712407517793738217367669239 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c67 : Closed 5 [⟨97,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev c20,ev c21,ev c30] 221 1507167337471893211875801719155964673457080860083027697087957460141467673205406394761017205830061153271781750060543116265257748227381806685853585498117592674426365359259373638233742410682950811414341744556603941230745635975771944094967587273084935240356773721303154602760387635745173269552128433880073407110722326644035582015887424572515527821996766259441263747659707510729408914901919267840489559003809231979229793565431175150389712805167597572931915675888289806246686526380356243014272454587363914238099850775118812858575372862892562266745714237152108421161680241666508915633032988188607906163102630995447 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c68 : Closed 5 [⟨97,4,false⟩] 103 :=
  certifyBlock [ev c67,ev c66,ev c65,ev c51,ev c50,ev c49,ev c64] 147 24447483723499883564812742439246464707189322491023502872530711961601331674059857600595225042722702443572940101332949143034062306614940428245049798140536201247534368395971250360358411032160961895237897927915691685260611218112595481119498224679507264881912953225598552916434295396604858126871264254275229478839890475911420344727397920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨97,4,false⟩] 101 :=
  certifyBlock [ev c18,ev c19,ev c68] 7 227128182965800986103 (by decide +kernel)

end SixPrimeCofactor97

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro m odd card lb pd a b _ _ e n3 _ _ _ _ _ _ _ _ _ _ _ _ eq
  have av : ∀ q, SixPrimeCofactor97.Forbidden q → ¬ q ∣ ArithmeticFunction.sigma 1 (m^2) := by
    intro q hq
    rcases hq with h | ⟨qp, gt, test⟩
    · exact h.symm ▸ n3
    · exact e q qp gt test
  by_cases hit : 89 ∣ m
  · exact SixPrimeCofactor97.initial (p := 89) (len := 3) odd card (by norm_num)
      (by decide) hit lb a b av eq (by decide +kernel) SixPrimeCofactor97.checked89
  have lb97 : ∀ p : ℕ, p.Prime → p ∣ m → 97 ≤ p := by
    intro p hp pd
    have lo := lb p hp pd
    by_contra! lt
    have hi : p ≤ 96 := by omega
    interval_cases p
    · exact hit pd
    all_goals revert hp; decide
  obtain ⟨q, qp, qd, ql⟩ := pd
  have le := lb97 q qp qd
  have hq : q = 97 := by omega
  subst q
  exact SixPrimeCofactor97.initial (p := 97) (len := 1) odd card (by norm_num)
    (by decide) qd lb97 a b av eq (by decide +kernel) SixPrimeCofactor97.checked
