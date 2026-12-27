import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Five prime factors in the cofactor, least prime 47.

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
only on the exceptions. A bit sieve removes small prime multiples. All computations are verified in the kernel.
-/




namespace FivePrimeCofactor47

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
private theorem pr281 : Nat.Prime 281 := by norm_num
private theorem pr331 : Nat.Prime 331 := by norm_num
private theorem pr439 : Nat.Prime 439 := by norm_num
private theorem pr487 : Nat.Prime 487 := by norm_num
private theorem pr523 : Nat.Prime 523 := by norm_num
private theorem pr547 : Nat.Prime 547 := by norm_num
private theorem pr571 : Nat.Prime 571 := by norm_num
private theorem pr619 : Nat.Prime 619 := by norm_num
private theorem pr631 : Nat.Prime 631 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr727 : Nat.Prime 727 := by norm_num
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr811 : Nat.Prime 811 := by norm_num
private theorem pr883 : Nat.Prime 883 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr1051 : Nat.Prime 1051 := by norm_num
private theorem pr1087 : Nat.Prime 1087 := by norm_num
private theorem pr1291 : Nat.Prime 1291 := by norm_num
private theorem pr1483 : Nat.Prime 1483 := by norm_num
private theorem pr1699 : Nat.Prime 1699 := by norm_num
private theorem pr2083 : Nat.Prime 2083 := by norm_num
private theorem pr2179 : Nat.Prime 2179 := by norm_num
private theorem pr2659 : Nat.Prime 2659 := by norm_num
private theorem pr2851 : Nat.Prime 2851 := by norm_num
private theorem pr3931 : Nat.Prime 3931 := by norm_num
private theorem pr4051 : Nat.Prime 4051 := by norm_num
private theorem pr4231 : Nat.Prime 4231 := by norm_num
private theorem pr5023 : Nat.Prime 5023 := by norm_num
private theorem pr5503 : Nat.Prime 5503 := by norm_num
private theorem pr6079 : Nat.Prime 6079 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr8933 : Nat.Prime 8933 := by norm_num
private theorem pr8971 : Nat.Prime 8971 := by norm_num
private theorem pr9631 : Nat.Prime 9631 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr12583 : Nat.Prime 12583 := by norm_num
private theorem pr14071 : Nat.Prime 14071 := by norm_num
private theorem pr15919 : Nat.Prime 15919 := by norm_num
private theorem pr17911 : Nat.Prime 17911 := by norm_num
private theorem pr26839 : Nat.Prime 26839 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr48907 : Nat.Prime 48907 := by norm_num
private theorem pr57787 : Nat.Prime 57787 := by norm_num
private theorem pr62047 : Nat.Prime 62047 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr1123 : Nat.Prime 1123 := by norm_num
private theorem pr114547 : Nat.Prime 114547 := certify 5 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨1123,pr1123⟩] (by decide +kernel)
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr125539 : Nat.Prime 125539 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr142591 : Nat.Prime 142591 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr1669 : Nat.Prime 1669 := by norm_num
private theorem pr150211 : Nat.Prime 150211 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨1669,pr1669⟩] (by decide +kernel)
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr479 : Nat.Prime 479 := by norm_num
private theorem pr158071 : Nat.Prime 158071 := certify 6 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨479,pr479⟩] (by decide +kernel)
private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr299861 : Nat.Prime 299861 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨29,pr29⟩,⟨47,pr47⟩] (by decide +kernel)
private theorem pr1069 : Nat.Prime 1069 := by norm_num
private theorem pr352771 : Nat.Prime 352771 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨1069,pr1069⟩] (by decide +kernel)
private theorem pr739 : Nat.Prime 739 := by norm_num
private theorem pr376891 : Nat.Prime 376891 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨739,pr739⟩] (by decide +kernel)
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
private theorem pr1487539 : Nat.Prime 1487539 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨163,pr163⟩] (by decide +kernel)
private theorem pr229 : Nat.Prime 229 := by norm_num
private theorem pr1373 : Nat.Prime 1373 := by norm_num
private theorem pr1886503 : Nat.Prime 1886503 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨229,pr229⟩,⟨1373,pr1373⟩] (by decide +kernel)
private theorem pr2707 : Nat.Prime 2707 := by norm_num
private theorem pr2257639 : Nat.Prime 2257639 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨139,pr139⟩,⟨2707,pr2707⟩] (by decide +kernel)
private theorem pr593 : Nat.Prime 593 := by norm_num
private theorem pr2573621 : Nat.Prime 2573621 := certify 2 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨593,pr593⟩] (by decide +kernel)
private theorem pr1709 : Nat.Prime 1709 := by norm_num
private theorem pr2922391 : Nat.Prime 2922391 := certify 17 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨1709,pr1709⟩] (by decide +kernel)
private theorem pr1973 : Nat.Prime 1973 := by norm_num
private theorem pr3894703 : Nat.Prime 3894703 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨47,pr47⟩,⟨1973,pr1973⟩] (by decide +kernel)
private theorem pr71 : Nat.Prime 71 := by norm_num
private theorem pr2129 : Nat.Prime 2129 := by norm_num
private theorem pr4534771 : Nat.Prime 4534771 := certify 13 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨71,pr71⟩,⟨2129,pr2129⟩] (by decide +kernel)
private theorem pr373 : Nat.Prime 373 := by norm_num
private theorem pr4715467 : Nat.Prime 4715467 := certify 2 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨43,pr43⟩,⟨373,pr373⟩] (by decide +kernel)
private theorem pr379 : Nat.Prime 379 := by norm_num
private theorem pr2273 : Nat.Prime 2273 := by norm_num
private theorem pr5168803 : Nat.Prime 5168803 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨379,pr379⟩,⟨2273,pr2273⟩] (by decide +kernel)
private theorem pr2309 : Nat.Prime 2309 := by norm_num
private theorem pr5333791 : Nat.Prime 5333791 := certify 12 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨2309,pr2309⟩] (by decide +kernel)
private theorem pr2789 : Nat.Prime 2789 := by norm_num
private theorem pr7781311 : Nat.Prime 7781311 := certify 21 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨31,pr31⟩,⟨2789,pr2789⟩] (by decide +kernel)
private theorem pr2969 : Nat.Prime 2969 := by norm_num
private theorem pr8817931 : Nat.Prime 8817931 := certify 13 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨2969,pr2969⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr3449 : Nat.Prime 3449 := by norm_num
private theorem pr11899051 : Nat.Prime 11899051 := certify 3 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨23,pr23⟩,⟨3449,pr3449⟩] (by decide +kernel)
private theorem pr4889 : Nat.Prime 4889 := by norm_num
private theorem pr23907211 : Nat.Prime 23907211 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨163,pr163⟩,⟨4889,pr4889⟩] (by decide +kernel)
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr28792661 : Nat.Prime 28792661 := certify 2 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨37,pr37⟩,⟨41,pr41⟩,⟨73,pr73⟩] (by decide +kernel)
private theorem pr131 : Nat.Prime 131 := by norm_num
private theorem pr5501 : Nat.Prime 5501 := by norm_num
private theorem pr30266503 : Nat.Prime 30266503 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨131,pr131⟩,⟨5501,pr5501⟩] (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 := by norm_num
private theorem pr39449441 : Nat.Prime 39449441 := certify 7 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨79,pr79⟩,⟨3121,pr3121⟩] (by decide +kernel)
private theorem pr6761 : Nat.Prime 6761 := by norm_num
private theorem pr45717883 : Nat.Prime 45717883 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨23,pr23⟩,⟨6761,pr6761⟩] (by decide +kernel)
private theorem pr6833 : Nat.Prime 6833 := by norm_num
private theorem pr46696723 : Nat.Prime 46696723 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨67,pr67⟩,⟨6833,pr6833⟩] (by decide +kernel)
private theorem pr167 : Nat.Prime 167 := by norm_num
private theorem pr7013 : Nat.Prime 7013 := by norm_num
private theorem pr49189183 : Nat.Prime 49189183 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨167,pr167⟩,⟨7013,pr7013⟩] (by decide +kernel)
private theorem pr241 : Nat.Prime 241 := by norm_num
private theorem pr7229 : Nat.Prime 7229 := by norm_num
private theorem pr52265671 : Nat.Prime 52265671 := certify 6 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨241,pr241⟩,⟨7229,pr7229⟩] (by decide +kernel)
private theorem pr7253 : Nat.Prime 7253 := by norm_num
private theorem pr52613263 : Nat.Prime 52613263 := certify 5 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨31,pr31⟩,⟨7253,pr7253⟩] (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := by norm_num
private theorem pr262209281 : Nat.Prime 262209281 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨127,pr127⟩,⟨1613,pr1613⟩] (by decide +kernel)
private theorem pr149 : Nat.Prime 149 := by norm_num
private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr1394714501 : Nat.Prime 1394714501 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨97,pr97⟩,⟨149,pr149⟩,⟨193,pr193⟩] (by decide +kernel)
private theorem pr277 : Nat.Prime 277 := by norm_num
private theorem pr337 : Nat.Prime 337 := by norm_num
private theorem pr12936304421 : Nat.Prime 12936304421 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨41,pr41⟩,⟨277,pr277⟩,⟨337,pr337⟩] (by decide +kernel)
private theorem pr751 : Nat.Prime 751 := by norm_num
private theorem pr1801 : Nat.Prime 1801 := by norm_num
private theorem pr153436090543 : Nat.Prime 153436090543 := certify 3 38 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨37,pr37⟩,⟨73,pr73⟩,⟨751,pr751⟩,⟨1801,pr1801⟩] (by decide +kernel)
private theorem pr919 : Nat.Prime 919 := by norm_num
private theorem pr714060279761 : Nat.Prime 714060279761 := certify 7 40 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨23,pr23⟩,⟨37,pr37⟩,⟨101,pr101⟩,⟨113,pr113⟩,⟨919,pr919⟩] (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

set_option maxHeartbeats 2000000 in
private def banned : List {q : ℕ // Forbidden q} :=
  [⟨761, forbid 10 pr761 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨735307, forbid 20 pr735307 (by decide +kernel)⟩,
   ⟨41, forbid 6 pr41 (by decide +kernel)⟩,
   ⟨631, forbid 10 pr631 (by decide +kernel)⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨299861, forbid 19 pr299861 (by decide +kernel)⟩,
   ⟨714060279761, forbid 40 pr714060279761 (by decide +kernel)⟩,
   ⟨5503, forbid 13 pr5503 (by decide +kernel)⟩,
   ⟨811, forbid 10 pr811 (by decide +kernel)⟩,
   ⟨49189183, forbid 26 pr49189183 (by decide +kernel)⟩,
   ⟨5023, forbid 13 pr5023 (by decide +kernel)⟩,
   ⟨883, forbid 10 pr883 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨30266503, forbid 25 pr30266503 (by decide +kernel)⟩,
   ⟨103, forbid 7 pr103 (by decide +kernel)⟩,
   ⟨14071, forbid 14 pr14071 (by decide +kernel)⟩,
   ⟨691, forbid 10 pr691 (by decide +kernel)⟩,
   ⟨3, Or.inl rfl⟩,
   ⟨163, forbid 8 pr163 (by decide +kernel)⟩,
   ⟨439, forbid 9 pr439 (by decide +kernel)⟩,
   ⟨114547, forbid 17 pr114547 (by decide +kernel)⟩,
   ⟨1204507, forbid 21 pr1204507 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨8817931, forbid 24 pr8817931 (by decide +kernel)⟩,
   ⟨1395943, forbid 21 pr1395943 (by decide +kernel)⟩,
   ⟨1424443, forbid 21 pr1424443 (by decide +kernel)⟩,
   ⟨1482307, forbid 21 pr1482307 (by decide +kernel)⟩,
   ⟨125539, forbid 17 pr125539 (by decide +kernel)⟩,
   ⟨127, forbid 7 pr127 (by decide +kernel)⟩,
   ⟨1699, forbid 11 pr1699 (by decide +kernel)⟩,
   ⟨376891, forbid 19 pr376891 (by decide +kernel)⟩,
   ⟨142591, forbid 18 pr142591 (by decide +kernel)⟩,
   ⟨1886503, forbid 21 pr1886503 (by decide +kernel)⟩,
   ⟨158071, forbid 18 pr158071 (by decide +kernel)⟩,
   ⟨57787, forbid 16 pr57787 (by decide +kernel)⟩,
   ⟨199, forbid 8 pr199 (by decide +kernel)⟩,
   ⟨6079, forbid 13 pr6079 (by decide +kernel)⟩,
   ⟨139, forbid 8 pr139 (by decide +kernel)⟩,
   ⟨26839, forbid 15 pr26839 (by decide +kernel)⟩,
   ⟨2922391, forbid 22 pr2922391 (by decide +kernel)⟩,
   ⟨12583, forbid 14 pr12583 (by decide +kernel)⟩,
   ⟨48907, forbid 16 pr48907 (by decide +kernel)⟩,
   ⟨3894703, forbid 22 pr3894703 (by decide +kernel)⟩,
   ⟨4534771, forbid 23 pr4534771 (by decide +kernel)⟩,
   ⟨352771, forbid 19 pr352771 (by decide +kernel)⟩,
   ⟨5168803, forbid 23 pr5168803 (by decide +kernel)⟩,
   ⟨151, forbid 8 pr151 (by decide +kernel)⟩,
   ⟨5333791, forbid 23 pr5333791 (by decide +kernel)⟩,
   ⟨150211, forbid 18 pr150211 (by decide +kernel)⟩,
   ⟨67, forbid 7 pr67 (by decide +kernel)⟩,
   ⟨2573621, forbid 22 pr2573621 (by decide +kernel)⟩,
   ⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨101, forbid 7 pr101 (by decide +kernel)⟩,
   ⟨45717883, forbid 26 pr45717883 (by decide +kernel)⟩,
   ⟨547, forbid 10 pr547 (by decide +kernel)⟩,
   ⟨3931, forbid 12 pr3931 (by decide +kernel)⟩,
   ⟨211, forbid 8 pr211 (by decide +kernel)⟩,
   ⟨459007, forbid 19 pr459007 (by decide +kernel)⟩,
   ⟨492103, forbid 19 pr492103 (by decide +kernel)⟩,
   ⟨487, forbid 9 pr487 (by decide +kernel)⟩,
   ⟨579883, forbid 20 pr579883 (by decide +kernel)⟩,
   ⟨598303, forbid 20 pr598303 (by decide +kernel)⟩,
   ⟨4051, forbid 12 pr4051 (by decide +kernel)⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨52613263, forbid 26 pr52613263 (by decide +kernel)⟩,
   ⟨28792661, forbid 25 pr28792661 (by decide +kernel)⟩,
   ⟨153436090543, forbid 38 pr153436090543 (by decide +kernel)⟩,
   ⟨8971, forbid 14 pr8971 (by decide +kernel)⟩,
   ⟨15919, forbid 14 pr15919 (by decide +kernel)⟩,
   ⟨4231, forbid 13 pr4231 (by decide +kernel)⟩,
   ⟨2083, forbid 12 pr2083 (by decide +kernel)⟩,
   ⟨571, forbid 10 pr571 (by decide +kernel)⟩,
   ⟨86143, forbid 17 pr86143 (by decide +kernel)⟩,
   ⟨39449441, forbid 26 pr39449441 (by decide +kernel)⟩,
   ⟨17911, forbid 15 pr17911 (by decide +kernel)⟩,
   ⟨1051, forbid 11 pr1051 (by decide +kernel)⟩,
   ⟨12936304421, forbid 34 pr12936304421 (by decide +kernel)⟩,
   ⟨62047, forbid 16 pr62047 (by decide +kernel)⟩,
   ⟨1087, forbid 11 pr1087 (by decide +kernel)⟩,
   ⟨2179, forbid 12 pr2179 (by decide +kernel)⟩,
   ⟨727, forbid 10 pr727 (by decide +kernel)⟩,
   ⟨8011, forbid 13 pr8011 (by decide +kernel)⟩,
   ⟨30103, forbid 15 pr30103 (by decide +kernel)⟩,
   ⟨10303, forbid 14 pr10303 (by decide +kernel)⟩,
   ⟨10332211, forbid 24 pr10332211 (by decide +kernel)⟩,
   ⟨991, forbid 10 pr991 (by decide +kernel)⟩,
   ⟨8933, forbid 14 pr8933 (by decide +kernel)⟩,
   ⟨569659, forbid 20 pr569659 (by decide +kernel)⟩,
   ⟨262209281, forbid 28 pr262209281 (by decide +kernel)⟩,
   ⟨2851, forbid 12 pr2851 (by decide +kernel)⟩,
   ⟨281, forbid 9 pr281 (by decide +kernel)⟩,
   ⟨46696723, forbid 26 pr46696723 (by decide +kernel)⟩,
   ⟨2659, forbid 12 pr2659 (by decide +kernel)⟩,
   ⟨523, forbid 10 pr523 (by decide +kernel)⟩,
   ⟨2257639, forbid 22 pr2257639 (by decide +kernel)⟩,
   ⟨23907211, forbid 25 pr23907211 (by decide +kernel)⟩,
   ⟨1291, forbid 11 pr1291 (by decide +kernel)⟩,
   ⟨1487539, forbid 21 pr1487539 (by decide +kernel)⟩,
   ⟨619, forbid 10 pr619 (by decide +kernel)⟩,
   ⟨1483, forbid 11 pr1483 (by decide +kernel)⟩,
   ⟨52265671, forbid 26 pr52265671 (by decide +kernel)⟩,
   ⟨11899051, forbid 24 pr11899051 (by decide +kernel)⟩,
   ⟨4715467, forbid 23 pr4715467 (by decide +kernel)⟩,
   ⟨331, forbid 9 pr331 (by decide +kernel)⟩,
   ⟨7781311, forbid 23 pr7781311 (by decide +kernel)⟩,
   ⟨29, forbid 5 pr29 (by decide +kernel)⟩,
   ⟨1394714501, forbid 31 pr1394714501 (by decide +kernel)⟩,
   ⟨9631, forbid 14 pr9631 (by decide +kernel)⟩]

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

private def small1579 : ℕ := 271213591695656378064797615555518544727819398145784338667385420756759713505334831689481624684161643962310132833305690226648836746470330696360983461247637150682807656004092770790439143869836838072413235539006147701676093441743984985507092286328014769409197824652276049550383612008539056355390742484684171173
private theorem gcd1579 {p : ℕ} (hp : p.Prime) (lt : 1579 < p) : Nat.gcd p small1579 = 1 := by
  let s : List ℕ := [787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1279, 1283, 1289, 1291, 1297, 1303, 1307, 1319, 1321, 1361, 1367, 1373, 1381, 1399, 1423, 1427, 1429, 1433, 1439, 1451, 1453, 1459, 1481, 1487, 1499, 1511, 1523, 1531, 1543, 1549, 1559, 1567, 1571, 1579]
  rw [show small1579 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small3191 : ℕ := 119015194957464870911319697947527152363744673644842215687094601501466716108479902332805411066866554779742549060136004699368502213416581714717954978416888565452658980311262204408361241519445042205339701033958901185405899326915829470911361602869780840790034517178790269068565636488445692795475100389155957286089738922277654589783786928073
private theorem gcd3191 {p : ℕ} (hp : p.Prime) (lt : 3191 < p) : Nat.gcd p small3191 = 1 := by
  let s : List ℕ := [1583, 1609, 1613, 1619, 1637, 1663, 1697, 1699, 1709, 1721, 1733, 1741, 1747, 1753, 1783, 1789, 1831, 1847, 1861, 1867, 1871, 1877, 1879, 1889, 1901, 1907, 1913, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2003, 2011, 2017, 2039, 2053, 2063, 2087, 2089, 2111, 2113, 2129, 2131, 2137, 2161, 2179, 2213, 2239, 2251, 2269, 2273, 2281, 2297, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2389, 2417, 2437, 2441, 2447, 2531, 2543, 2549, 2551, 2557, 2593, 2609, 2647, 2693, 2699, 2707, 2711, 2777, 2819, 2833, 2843, 2917, 2939, 2953, 2963, 2971, 3011, 3019, 3037, 3061, 3067, 3079, 3089, 3119, 3121, 3167, 3191]
  rw [show small3191 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small9491 : ℕ := 2691449359854129204416234884983993406774345068145199655570079699426733750503419002400786043642030863558634098699195030058087056808534183944816380028703109068338879903178573162174430261046904202794355831692000199659117814368954982303086407734145365137753598879291568158898890092169563413163379020833914706372933925875497905127005092208616668896558600313409480130119354771953
private theorem gcd9491 {p : ℕ} (hp : p.Prime) (lt : 9491 < p) : Nat.gcd p small9491 = 1 := by
  let s : List ℕ := [3259, 3313, 3319, 3323, 3329, 3331, 3359, 3373, 3413, 3449, 3457, 3517, 3529, 3547, 3571, 3593, 3617, 3623, 3671, 3677, 3691, 3739, 3821, 4013, 4019, 4127, 4129, 4177, 4201, 4339, 4373, 4391, 4397, 4409, 4423, 4451, 4519, 4591, 4643, 4663, 4673, 4721, 4729, 4787, 4937, 4993, 5009, 5059, 5113, 5179, 5189, 5231, 5279, 5381, 5393, 5449, 5471, 5521, 5569, 5581, 5657, 5689, 5717, 5791, 5843, 6011, 6143, 6359, 6389, 6679, 6761, 6779, 6863, 6907, 6983, 7129, 7243, 7411, 7451, 7523, 7549, 7559, 7583, 7699, 7789, 7933, 8009, 8093, 8233, 8287, 8329, 8693, 8803, 8831, 9209, 9227, 9319, 9413, 9421, 9491]
  rw [show small9491 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small82601 : ℕ := 25136548723377946852884952200033988414311970108480503106306373511978538824993429838468149378476091883155768249250877630497637345080263886967896444042660343220544947762912324680538468384891285062318751757519541089841218129338451270869270347020940240851542616471774211680443755158597505349916797735379518740761799
private theorem gcd82601 {p : ℕ} (hp : p.Prime) (lt : 82601 < p) : Nat.gcd p small82601 = 1 := by
  let s : List ℕ := [9781, 9787, 9887, 9923, 10067, 10093, 10177, 10337, 10499, 10559, 10883, 11657, 11701, 11789, 11821, 11933, 12203, 12347, 12503, 12703, 12853, 13043, 13049, 13127, 13187, 13729, 13781, 14153, 14159, 14327, 14419, 14551, 14767, 14797, 15107, 15773, 16007, 16217, 16603, 16691, 16729, 17027, 18119, 19309, 19433, 19577, 20143, 20269, 20749, 21163, 21383, 21569, 22637, 23879, 24061, 25117, 25471, 25621, 25763, 25951, 26497, 26513, 32839, 33871, 34267, 35311, 37313, 37489, 37747, 41621, 42457, 72649, 82601]
  rw [show small82601 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 82601 && (
    Nat.gcd p small1579 != 1 ||
    Nat.gcd p small3191 != 1 ||
    Nat.gcd p small9491 != 1 ||
    Nat.gcd p small82601 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 82601
  · simp [oddComposite, composite_false hp, gcd1579 hp (by omega), gcd3191 hp (by omega), gcd9491 hp (by omega), gcd82601 hp (by omega)]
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
  oneImpossible (Nat.mul l (Nat.add (Nat.add (Nat.mul p p) p) 1))
    (Nat.mul (Nat.mul m p) p) (Nat.mul h p) (Nat.mul b (Nat.sub p 1)) (Nat.add p 2) || oddComposite p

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
    (low : (l : ℚ)/m * primeRatio p 2 * primeRatio q 2 < C)
    (hi : C < (h : ℚ)/b * primeLimit p * primeLimit q)
    (check : twoImpossible l m h b p = true) : False := by
  simp only [twoImpossible, oddComposite_false hp, Bool.or_false] at check
  change oneImpossible (l*(p*p+p+1)) (m*p*p) (h*p) (b*(p-1)) (p+2) = true at check
  have pp := hp.pos
  have pp' := hp.two_le
  refine oneImpossible_sound (by positivity) (Nat.mul_pos bp (by omega)) hq odd lt ?_ ?_ check
  · rw [twoFrac pp', div_mul_div_comm] at low
    push_cast
    rw [mul_assoc (m : ℚ)]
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
    (low : (l : ℚ)/m * primeRatio p 2 * primeRatio q 2 < C)
    (hi : C < (h : ℚ)/b * primeLimit p * primeLimit q)
    (check : fastTest l m h b lo z p = true) : False := by
  simp only [fastTest, Bool.or_eq_true] at check
  rcases check with ck | ck
  · have pp := hp.one_lt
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

private theorem last_two {rs : List Row} {lo skip k n : ℕ} (len : rs.length = 3)
    (odd : lo%2 = 1) (ok : scan (fastTest (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den lo (lo+2*n)) k lo n = true)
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
    refine fastTest_sound mp bp pp qp qo (by omega) odd lb h ?_ ?_
      (scan_sound ok pp lb h (po.trans odd.symm))
    · change (boundsFrac false rs).val * primeRatio p 2 * primeRatio q 2 < C
      rw [ml]
      have gp : 2 ≤ f p := by unfold firstExp at pe; split at pe <;> omega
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
        scan (fastTest l.num l.den h.num h.den p (p+2*n)) k p n &&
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
    else ((Nat.div a 512), .high :: s)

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
private theorem c0 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨839,2,true⟩] 124331 :=
  certifyBlock [] 3 69578598033436 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨839,2,true⟩] 108131 :=
  certifyBlock [ev c0] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨839,2,true⟩] 91931 :=
  certifyBlock [ev c1] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,2,true⟩] 125207 :=
  certifyBlock [] 3 69578597136412 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,2,true⟩] 109007 :=
  certifyBlock [ev c3] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,2,true⟩] 92807 :=
  certifyBlock [ev c4] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,2,true⟩] 75347 :=
  certifyBlock [ev c5] 66 590196976892484409744261769085368256575243810143120187082232135674475710218252540727580786873691419468324407064434192504043451181124908963607429592965623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨839,6,false⟩] 124253 :=
  certifyBlock [] 3 69578598131740 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨839,6,false⟩] 108053 :=
  certifyBlock [ev c7] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨839,6,false⟩] 91853 :=
  certifyBlock [ev c8] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,6,false⟩] 124759 :=
  certifyBlock [] 3 69578597613596 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,6,false⟩] 108559 :=
  certifyBlock [ev c10] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,6,false⟩] 92359 :=
  certifyBlock [ev c11] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨839,4,false⟩] 75353 :=
  certifyBlock [ev c12] 70 2025086849003684547247688176194863704837486637132289224573908275203491130943014899283705554432171741162279182994236485006662225243196162571803235468341599325446647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩,⟨839,2,true⟩] 75347 :=
  certifyBlock [ev c2,ev c6] 51 842427834998404564197548078765585696975182175017564017147715286257369990067578826774985167499790325779424376147338231 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨853,4,false⟩] 46877 :=
  certifyBlock [] 2 14331932 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨853,4,false⟩] 46837 :=
  certifyBlock [] 2 14372892 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨853,4,false⟩] 30449 :=
  certifyBlock [ev c15] 53 2761616672930462327050021998743820386003017701549835404287056467653749931120283534608205660548204087597237136318967 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨47,2,true⟩,⟨67,6,true⟩,⟨857,4,false⟩] 26099 :=
  certifyBlock [] 44 525600462667413907910428885941887568008942772029438868040986217302082816874448899718092678393203517468 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨859,4,false⟩] 24359 :=
  certifyBlock [] 56 479397118354480522509523039141791406673289460660251436092924863967734577303400510309294681617727582813392416417534502012956 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨47,2,true⟩,⟨67,8,false⟩,⟨863,4,false⟩] 21529 :=
  certifyBlock [] 37 889376437437740709147265415993299995282132842119067529944971506851893811448295808541124636 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1993 :=
  certifyBlock [] 253 4461094880331637513679702479266699879744285257622076615041115615431061250451010692246723226434472396227809232223342392813186575235970911656525949286334963963922813510827575819331223735613567628224832615406865120495939962897801341607329149038435980860911503053415336244408813890325716325082243689536166658501448557393611851889773596057879593614000031241549132227341049663756173553105799103484500871779320347590805516153578196653981127071204359107735906646605223118697491714236417058315101715889265773800792107777713563234243767495472231107670175792195175497295655696811140151530898020752774423333850768031154698763104327854587282978412675503975420381127224202848917034070055960931873803105253706211737166360844287272030374858702992352 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1789 :=
  certifyBlock [ev c21] 97 15246053992278420753034325612151907296191196793191265037484975053283406321923434269032264364801861128826214777131839857699898062867438468341594729862926386962480195935058519559655624310317268383104451820529143768564514805830078829428749024408433729534322892093388023970979008179244621942698098786807 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1637 :=
  certifyBlock [ev c22] 121 64645827042261352015531761327001825451777061545720969663615306137925557403083382217423319964436973582208159900213069899852049047701060552191436167196872778681726697169613667338266627233436078734291093904914167737482217987834027799941110029505598797711712826682127517266168417010089346467679245377166330370278832614409114976759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1549 :=
  certifyBlock [ev c23] 233 39132907964740021297970027304843938772700421984528618451756861971424748738785585767921213415921424474846263346910400296625054306401871992829379080630604198109000270646434157281305071265604926494474810138420261253501999227713774939198686032887030573657228654252968670486532742789414981563094039071911248613857427042395854934008633372760612156474350604988095330093118755085036115852385198758237345165545615986682126604678639806153123540439010444245890500307589989353671495507297520465929552943514399191815787256181424433005193092163524657980539113503055737593882118160887 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1447 :=
  certifyBlock [ev c24] 274 465620423057512302244781314014316242054871101436769619497875692893772345061411652568067773641335615447032360665749465132389515202377638634183990142919717580121589623114340519619878116471631352457451871334382572040900943593067426669672145493757208826546627189765421885643849529702386526147217551594628635950871878695957529339340096148532650701384701056555303670157153955284295649440511657351761614391716391244368568833615390542396977550193918615968981026779209614714507460572588351002870138726927946957517349212376671483518331020389576626191337090671829168304180390805637267724902570498824154456882642740889023689228791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1321 :=
  certifyBlock [ev c25] 245 4179648041979534354211329390805973076865361255059498306761801103337337388558855180001027853755593028156313553082395821635118044662872484238475259068849605617525867510350540629351114239894529684720825471643656539637958323161646757104379532075918237058417861059920262639743760884006859844411110746298495231389081657647217722001080014769490139788714625577573912142119116607810415723157486652403337068626610162171786458970728277124116475823511542574644667243954473042688806920099557428063204056069768914163749179312396068939202176825142888939995341906198016816309292737785957155319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1249 :=
  certifyBlock [ev c26] 223 36950448313236689443111187183111636408588008345353027606927476801001835335690476144670093039895054905314690876397780064346887487160041764191530144040643236673280886257833765346807907618450171605210317159369047018116441106547603692766474833936286120101209164644460141859467527397696346166365862124581367313452626939135671382715269987749652904896311658179024727394235981332429386781536438857270114430172160098175267724659819061770596362695982769121752467879087832645972029827646904553498493375989770232601043008602803666125303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1171 :=
  certifyBlock [ev c27] 204 23146141912741460768111426894862330135860927679281917157835210144905417461998329325527972330275572383917278263919971322160846182910228745023185203508212109124325174996511646921842533140656362438575967295484493343270054748897993612871417537187356380549840891586022294356365693437357947645025167589490209066418133284839591191716283715863420622858755843227781264269946149975724803151880230136662691613317601364381125995542107076495280011552812367657305154240806879735 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1103 :=
  certifyBlock [ev c28] 171 492669165902996040410975765339903760594707861620138042094034193456930362888030736866399056401087847605723388346077568372893529300996032483831314265708005554086492717792523083099598844199708254805268247940932526840114860312282771320550415514426901708449672107487388225296660911991401762242466284273498243136494405414679585197066550686533492997629874197492242830504061218631451546181240390250889719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1061 :=
  certifyBlock [ev c29] 161 27228330284004626596148181623206175470944388339275953803565980924080547523335959273704476715306388387768085692288242361957813821264674843873666391830792872528392779151392640576133304573600736182015346795198027491497477647119536962325374817290888317855643183780883231743744524811988105484697523511248817129511524110372808008947267584459787769851445786128252975127429623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 1019 :=
  certifyBlock [ev c30] 126 112127518562117123129217022797684978893289148246166516920391193452454660961086847189433576319233870783260953114278251311970379082585815801487828242562908841179119237181698257002903395927315970720609746134405590098809667739002533162689812708881670346942694235399818053867944272766140919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 977 :=
  certifyBlock [ev c31] 159 1447187738085243907120986437988944529882810322645275213135002002330452590654761763709380182140242457229166884456259091045033752562326375898763404642755424409837441054889527671406223927137462618297468300075217144532899279791253375480532668864238041774180862609885271610401545805996173379861671272446835499141189493423471686034989323290871895619342684116976119 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 947 :=
  certifyBlock [ev c32] 112 2434359610874000048894928649944258424767403196853867866474282453411624073521739243702849202196951899226327111623748662563168257722476149521634699189400789956908276145147054571968250572327162477197687996240067296319353254005830948446198927821341175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 929 :=
  certifyBlock [ev c33] 68 413487212920819191478616991092257870794188970442564693300757836133378825310676801328130189984417953503727514987495613074148564095256970758397672022537926836727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 911 :=
  certifyBlock [ev c34] 120 57791526371022738957757633658543279205113510992626311746147582301726368154655470057689709086305440689455038145299540593861759125809530683334384202046913038410075387479956732565566654905847618801316847355970678827943644825040283634694790718693779780281783517687 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩,⟨887,2,false⟩] 907 :=
  certifyBlock [] 65 1344424366947287258014669174403638935397079181950257718786665972813560768443712231787379552508072266138423514763233772252737050258874721826470389342236 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 883 :=
  certifyBlock [ev c36,ev c35] 96 284164966428702674413945558515241009609051270379115714294163400528925341013806016826921740182321365972228019045785156151194841169127705135266062995975155325578027673750389539128939846356526221118901936423927 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 877 :=
  certifyBlock [ev c37] 123 55265007872269211593996229258146203524593729458989015001216253826803533133110923255317157765893653970925253976439198299452810205564084147327582509057298602102966244786972146846914476941019375083668512095646445667409512928968465316247486735623697544418795408556535 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩,⟨859,4,false⟩] 863 :=
  certifyBlock [ev c19] 50 87916469814280834563395628387703805644789297757031611965078711341453528111906249173563354601981727920726055427951002103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩,⟨857,2,false⟩] 859 :=
  certifyBlock [ev c18] 57 44920034166264060407325830410241379869443815132022577804218490541131688754652959761132368179932788020608614642952952146086592938536988 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩] 857 :=
  certifyBlock [ev c40,ev c39,ev c20,ev c38] 48 1910659485561748298885501924440701686524279083078356828116412622135767165258587519064785141967129270751041807838013431 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨47,2,true⟩,⟨67,6,false⟩,⟨839,2,false⟩] 853 :=
  certifyBlock [ev c14,ev c9,ev c13] 71 2819197496693479808216141298589380060775530074899326368930133889415240950382152138995141895460071225412978787975635519881557697393376735045671479252822713847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 286307 :=
  certifyBlock [] 3 69578597152796 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 270107 :=
  certifyBlock [ev c43] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 253907 :=
  certifyBlock [ev c44] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 237707 :=
  certifyBlock [ev c45] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 221507 :=
  certifyBlock [ev c46] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 205307 :=
  certifyBlock [ev c47] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 189107 :=
  certifyBlock [ev c48] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,6,false⟩] 172907 :=
  certifyBlock [ev c49] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨491,2,true⟩] 59989 :=
  certifyBlock [] 3 69578597951516 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨491,6,false⟩] 60589 :=
  certifyBlock [] 3 69578597369884 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨491,4,false⟩] 43133 :=
  certifyBlock [ev c52] 40 19996329942979332588042023839809385534015895688628386982794952274082958973455558486204878729424986615 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 983 :=
  certifyBlock [] 249 498375883686608632932865484524554641848838610574952600925194564999265608307733804708965960059184063730110450615367570328972248474026035756567673419922782546293439677758189752738486477987637088798557178567586531800328308792064222839267990253870788944420258032458910009458895818327561170120286782480953527511837247118714449602570907593853711526182981013620564764443472587204767463774967975011314717979292292393797665364270759703878462023666617860898378743340373424468040522491349176893017946102819365045288896730773311220314242294560696382291670377059701831360478407041340869942708821910425045997130258498764688601821679185919197098513854353263274910436902868354502770464877321700221256105602283809032261202272 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 829 :=
  certifyBlock [ev c54] 289 1282179892490762334285600740560088014222164668203385402708326314748993722813181257411529322994013502888856958910740468904508001684310252613436349229760038849907271926186947824637183226648797524872407876019566461336069858267301145732146856432405967420585817899232971776993422959358436135249814812947139446515873725726030034048317404394090590073075451792497280306331086453970322843848616499253387345220026677213565438288473451656761487501740160990630036923328145950248187197158321194054701257241281932490141734136813030961923950275789512453328670788614537790698061818085191052143839047888614377180180695638436094880266500263302510300322910401252392230635623086142211061020014027185171936587577212752382669799784951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 709 :=
  certifyBlock [ev c55] 283 108137367556045060441219426881675842588458656464573104186802960589322749125314134376480781559587733742154809749566139358961596151176993204615661107266207091550310309531192441441534629207858038636647344440869108531868315432046617374945438142108899016787949325271099073369824630673187890187339976201943054126107235292515252175360740333802099931601730045695952529387845247475878429753349037273309823710840156997905022926518417443126257996906959344417904472387376113884437074214593256199224986078928816719780204840813586223735439059595926199451857013468279423709224567109278302980364887334485312128582168489264896801879962997694736473416125203472475572096009994743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 617 :=
  certifyBlock [ev c56] 201 8587575306055218283691934223739677053988451608798885328661037637269893930591108683501977595762730013539667583883326377987402370733881754529988416826820762904305964917471390351980545448514828743611764367408927883176884508146435080744124549787823282008582107269642416905105848422438294602640140024039194139864768503842248935369422855247928281756962233540899974461055540285628831244299670132885699035961729762071519194462454791963841399299890085953493415378345723448499493500209034658295 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 563 :=
  certifyBlock [ev c57] 189 3015251773087170014870347404335298546139532276156638443140267191329899789086655332724448735246824787037020001463634548354543156438907398406610033933557435680237825108641245926835188439598605526383307287166523132412887471307838220871784495561031384150492806256947509029596822248073442690122698186620610561471355463918389213931603253924286225493611504857163309117727117705753330823417719216744807514335041341857638963453664952848108604486747460698615 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c59 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 521 :=
  certifyBlock [ev c58] 109 760221161078866020289272101471283427407004883425218935108409229990459595842809342578583289872275389657653350118162793007038319895206672781339671418003296820062301445802651848214143730912700878274580935448988226606132324899566548817388367150131964258920024097653239 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c60 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨503,2,false⟩] 509 :=
  certifyBlock [] 50 18230489853784543021964473563299163983844195605808139912376394707231184080067381073145981767496477793292411102550260559384570802204 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c61 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 499 :=
  certifyBlock [ev c60,ev c59] 76 1778273665035936400159338320694198537002464647746759047380027239687558801797185638082949629521054830890295568995832649562222955700249147460494339333184174631288280586721020838903 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c62 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩,⟨487,4,false⟩] 491 :=
  certifyBlock [ev c50] 40 874149086674316762405111930423121774196819665318892070778422049250910536416804477044971368178196436140220919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c63 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 538331 :=
  certifyBlock [] 2 14432284 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c64 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 522131 :=
  certifyBlock [ev c63] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c65 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 505931 :=
  certifyBlock [ev c64] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c66 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 489731 :=
  certifyBlock [ev c65] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c67 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 473531 :=
  certifyBlock [ev c66] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c68 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 457331 :=
  certifyBlock [ev c67] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c69 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 441131 :=
  certifyBlock [ev c68] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c70 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 424931 :=
  certifyBlock [ev c69] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c71 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 408731 :=
  certifyBlock [ev c70] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c72 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 392531 :=
  certifyBlock [ev c71] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c73 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 376331 :=
  certifyBlock [ev c72] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c74 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 360131 :=
  certifyBlock [ev c73] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c75 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 343931 :=
  certifyBlock [ev c74] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c76 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 327731 :=
  certifyBlock [ev c75] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c77 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 311531 :=
  certifyBlock [ev c76] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c78 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨487,6,false⟩] 295331 :=
  certifyBlock [ev c77] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c79 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨491,2,true⟩] 82447 :=
  certifyBlock [] 2 16011292 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c80 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨491,2,true⟩] 66247 :=
  certifyBlock [ev c79] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c81 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨491,6,false⟩] 81697 :=
  certifyBlock [] 3 69578587867164 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c82 : Closed 5 [⟨47,2,true⟩,⟨71,8,false⟩,⟨491,6,false⟩] 65497 :=
  certifyBlock [ev c81] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c83 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩,⟨491,2,true⟩] 49043 :=
  certifyBlock [ev c80] 38 11210450781907586580864080970855033330495344174765811540858662376824571264804235378243656233791840759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c84 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩] 983 :=
  certifyBlock [] 246 29705517420206095602661291392241035603491288362229745654162483716165677745843947190479944000830809166607097701459309292812349824577513013787156863367740437719871386423350667639342125018644864937858961024832822917023079693899406640101569262269730774257653386323634813784305609367555092267875968872139679202259959269904514882501718383298037171481174366652561927452070729207639407582133914725868895696480130305912200339797361773812111363835376949675085189264463229750424918589070073120694417342442470670298005930527640781696266286239476322327004465211998435747168811713693548909471424052944988672411513198249207914204822825788595425958698190459306697370595886530828322011839754003075476625092230905000288 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c85 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩] 853 :=
  certifyBlock [ev c84] 279 1294488886478954178679242032415012168614810081973385552659311967987657743451513572915872301884545586502808425104093086172973483692025538026045116991096009638272452089987535302745299630381634310251938622668822138460830191035907734555799580209318447438749971765112608411145957107025135713685468941185830598512106423252773435337609289264642711834135319164717567318775249010783154684055972962681940938284677086408891127839646966520398899871974630484454748854653328041421745532274464592058072675589460483714976724502373668085960489176361214455573060441409509941932451773297446516160960620591985442731613034056116768149411159184003717133501397532963427206078498003452407 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c86 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩] 733 :=
  certifyBlock [ev c85] 279 448271013632304279460946574407420990899414517107422222723956422249292150432561185039265584065951296361767331872593736667839586937664112416520889856353498090278056705293456303992490946267382449713820259212955295080570901059709593524710166562382109927088446497622847749121414977118674345281139028211433983759077135802210960150363061800167720795147188137694212373844556992405420966296242798310435075783952147241504338341845318421611336844811302334882399941774082558378121157029045522495263609939330709480916469205537970093667383308506835965887006786822078444589544863999397410153558491835305601508694081179053644196701548787259903440985795812622839 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c87 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩] 631 :=
  certifyBlock [ev c86] 230 43511221784458128172844936229555646605180445412849287631429144935784401711088585216823681096989123434443685934505603463637161921203953882078672039933342165490006744442275650023417695773479442108648069338453858347017266955416362234750701547631943747750843832643846806794686038846855726640308361184867231802200153950202794793102355231319027058009846414864626451368602856586383324468888663920123294547652904676334303167750652197062087878437613664524895807217078289595836693067153064144258404848325810227324789311543177874666625668507200057149456887 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c88 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩] 569 :=
  certifyBlock [ev c87] 218 1537518392137776784892501976355991447040690744199802581655133863699211873060109622410849515209975006995843717820488735386446782810663053375388428020481140532354574356810342061787722241461967073578305306215422523391021613069449533802037446225029420049573314012211676616523758361184272987871756784194730653836574121937532602255934427477098154313010748101416926349210536822063651635905769569955168702779089555180649876355980081693054033311272005997112279129216431966297902522404050824010922714977738564521616398732198391 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c89 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩] 523 :=
  certifyBlock [ev c88] 104 7301049318743378618982617025825200611001144568066898317286982999415633632191564782429992024543294648040595099537174470761722491184397718342647898452321414067837427001784148823180050359616963330301496394798824866778013347193477043606225399 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c90 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩,⟨503,2,false⟩] 509 :=
  certifyBlock [] 97 51670442168776487560409992118345181900106261510753823209717600398797403896369846993327867292848286160352093452391820361352961842807801435862765736998653751324030137053258481371405376692060359943344763684892 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c91 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩,⟨499,4,false⟩] 503 :=
  certifyBlock [] 31 48313816195519127899096258683881147044991881834193822526769681244289965931096092 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c92 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩] 499 :=
  certifyBlock [ev c91,ev c90,ev c89] 76 1823380593604815450206983209885702476713782258750579737291662667710040720701458368433772907951814244708534632900847764562535313683937347467771464467727630994844996169623523259811319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c93 : Closed 5 [⟨47,2,true⟩,⟨71,6,false⟩,⟨487,4,false⟩] 491 :=
  certifyBlock [ev c78] 166 18724996800497303179852525200925618485295300453754324646114499606951300110893220522986996140209204272083077848672580759195380022945323333603164093348146342700585458671648811880075409049473297564401752778317473643810399664888602653061291725836988279657618491031385719374147759294458368206706322062415758236464175251342111438688253203689551676665215376133513719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c94 : Closed 5 [⟨47,2,true⟩,⟨71,2,true⟩] 487 :=
  certifyBlock [ev c62,ev c51,ev c53,ev c61] 52 638775802770942131536504678325295579229589248929975425829587219591960300088684916442285302908734737667339676740375841947623421122635767 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c95 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 798191 :=
  certifyBlock [] 3 69578589341724 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c96 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 781991 :=
  certifyBlock [ev c95] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c97 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 765791 :=
  certifyBlock [ev c96] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c98 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 749591 :=
  certifyBlock [ev c97] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c99 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 733391 :=
  certifyBlock [ev c98] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c100 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 717191 :=
  certifyBlock [ev c99] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c101 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 700991 :=
  certifyBlock [ev c100] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c102 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 684791 :=
  certifyBlock [ev c101] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c103 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 668591 :=
  certifyBlock [ev c102] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c104 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 652391 :=
  certifyBlock [ev c103] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c105 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 636191 :=
  certifyBlock [ev c104] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c106 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 619991 :=
  certifyBlock [ev c105] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c107 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 603791 :=
  certifyBlock [ev c106] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c108 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 587591 :=
  certifyBlock [ev c107] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c109 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 571391 :=
  certifyBlock [ev c108] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c110 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 555191 :=
  certifyBlock [ev c109] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c111 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 538991 :=
  certifyBlock [ev c110] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c112 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 522791 :=
  certifyBlock [ev c111] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c113 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 506591 :=
  certifyBlock [ev c112] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c114 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 490391 :=
  certifyBlock [ev c113] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c115 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 474191 :=
  certifyBlock [ev c114] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c116 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 457991 :=
  certifyBlock [ev c115] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c117 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 441791 :=
  certifyBlock [ev c116] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c118 : Closed 5 [⟨47,2,true⟩,⟨73,10,false⟩,⟨409,6,false⟩] 425591 :=
  certifyBlock [ev c117] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c119 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩,⟨419,4,false⟩] 16411 :=
  certifyBlock [] 88 56704193493430351958354216383729737581842158818031661110408032149516064293463557227054826859780524576729924719088557117540723967737747718569373726616062817904824893448380814933133885841868347079357157172254748 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c120 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩] 809 :=
  certifyBlock [] 277 526200909202192957896081002531890829505659443987780285235006953563942625367925905922511228704530548775499399316350005355785319319024696853103572953125328964466905045972315698195317956781007848192168838958643516407126671720414244820925963193626504456814735699868600270621167190174668640918775240503178567051382960958124098220413279105662686126335925735936901974796430785425309657391224348064574409122419490448654457350223139050268124373184299801233733854359796502083718347444212794086402414625131193073858014005789424064192336394781305967658037221034321793349329922030189602717681852789359823354326398185839639099464912162250636091184752451912221622749945607329973759868322051839692661183053037169240330296845489304414981690124348310507119216 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c121 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩] 673 :=
  certifyBlock [ev c120] 285 1206288531911208059609667135318963034011237018467909158182111264545713965466979656110773515554040392097292701192399304400198896741925879548565604373102866802088391057640909840808577392613815363264108172726688925942525518722474513169719636725515691746592189735924870488199385069407244587284644252984630447366611438686445059180338434916804711783181853370184101698293817702185858132331545847985399240058210195050702888914456475238799784607112547218669749922946986694293782455294931981830291178008651423077690296851421628722092337730067008965576212959676306663876701365316292832878780878187816432808861845033793867987147194583182555778725922768479821318291959 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c122 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩] 547 :=
  certifyBlock [ev c121] 288 4058703462943799024441221851174171623385322348711577343684232652227591875926222302421143179360601478511284810285772710129080199798686899889467908310003362834212392718203685233603701798274289868276425638678294672347175326783819247584364020607113478462662341959796157787535897604904354032941091517768250510699405889071380971996478561637824715010848257494760391409942949680151834550758079754748005287742244016779942827122353694944239502628879379634354205137083549208274397692796878381920092071047935381212400425359049213750249187648796896684598926489235036075237656815445313921111118548991818627257318722081521504787454941308575534033322615747702459579181014141928313707448663869194743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c123 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩] 467 :=
  certifyBlock [ev c122] 187 206679661380176782172769306950967359965051570636619271134531441920306883415780654164071284036141235729118226955053751467975773419563409365692577206447604147139830179723847442216552546495422880186393384560403528570800283068075632593664684591308289478835484448554365691930344964860645473875041901034684552965048912268869344643914905618020033139083051665366861613529129329625914861120354311955046602534806970851714999240117680300755378925661421905888768393719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c124 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩] 439 :=
  certifyBlock [ev c123] 86 2373647606441627528524924115504645023877491011077150376937967552596936414450056234004416583289207605622233636697596398790176351037581733713522656450578575192299837788315266678291464262197069994002200637178359 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c125 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩] 421 :=
  certifyBlock [ev c124] 122 44184094890043055411113747250121643015506154394032659942942552101190491913695601009927331991596537714771275025827820655636425659351905022361192909301071100067712873870608711988186963000220876622169628242796979061552920611698665396593402995270591366669654787168138979128211963918909943 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c126 : Closed 5 [⟨47,2,true⟩,⟨73,6,false⟩,⟨409,4,false⟩] 419 :=
  certifyBlock [ev c118] 130 9233706705875700171115954531097677737475285459540683483066170804189564899762383226079988988080421239226679265207022630519353658315089916024700542448691710928080590174960776339344242432495823170973797950017767328923737627630329532122794732242399925929391410125148043800918553710556474004876313943137856922811687415 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c127 : Closed 5 [⟨47,2,true⟩,⟨79,6,false⟩] 521 :=
  certifyBlock [] 281 60551948205692298335923117589166008779796113109076839138759474544049069671621082165068078782627971353850563707041237238137817503332356934572946829403687073783045372380070931080220173872117889423010850200825523357311737222625734321975301269750635021142193183381295242826620226656040738983598358817401596050318701418999397196385543677816643517125038890202088396242916916853754411730647924522914273070904580450541146562786080832964274141767696911296539276158858832070285269273313127574486828807247269294274243833350391641529050815617319529218616706544917773350280591518956414249222588350957300658069205453010883049592937408183646041052611278435987772289450199639079698813653518393407528920906242254657510975277010092426379504 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c128 : Closed 5 [⟨47,2,true⟩,⟨79,4,false⟩] 401 :=
  certifyBlock [ev c127] 274 1183500247135219746665686198664784437533618499612361595352297005042139016660618075827998929419193597572610365238989466700645994064323809140903034799154908554198051450140079275220213340219254059351141763650808603745113103060896253116222083700572941686894590153758599133377861773350956922277222257845340518949336717427619223369373484715834294734531031218778130491694215690356980625540584335782974465517288993844219652975314138673271619426460991306430762324859144253837825762241629706390214251998130051163130441065984002315712010845200351665163615830437618258974576134303001134467584182866760368686240868453263685017206235737917233841173698937335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c129 : Closed 5 [⟨47,2,true⟩,⟨79,4,false⟩] 337 :=
  certifyBlock [ev c128] 275 2132213367855247009140953400092825574684753031996970249188873555522287874646166669877278939605409766392627058985346535423287723366720949094186577244648680742418622763337085755785393579630449376105221349661917294262789323728219631830775798205058332069748774531593184098704888239227169609187889604960301124084632210020807350239330968107207780809360579136843740960213871791242319380024329938514277158979207634899628029580819171685361603477277576237508450811233093528449525775569105711234939583242522139230527450053162687348864171930418298135801106496568947738756148011893931145743126194462363000405983735 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c130 : Closed 5 [⟨47,2,true⟩,⟨83,4,true⟩] 463 :=
  certifyBlock [] 199 366885286672869053538761951876507891111694598257712668345979533371905153441171330266234434240607796867674998200465165527505953825798217091362836709074555293106707029265524785062466965712991193038084635398206359582112069618579771290040463165909176332968345111608251118158718402110640133811999711597091139419161887422728346504156236674656405482603028616650459514590085095564946563455221055299006894148104666964344075505909019689804148340156573591563451371970736127550619459667718141019300997974090352 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c131 : Closed 5 [⟨47,2,true⟩,⟨83,4,false⟩] 431 :=
  certifyBlock [ev c130] 290 1627737181236944925502207714500245161983052956760776154455600193008379552632943957483053586723254233464824122772673695500218940849279045117958348215201340735905263989593060042291357412973602635526508737440407708296742648987151328004041211999738804339229629746802528741403539760191987810619334644422141687259985423168145244891684633434039650426079407805043361858837310665828050527365408451807182654681596579795123403793536063491582683000066557172751957326796995239292058123558531041862877219756397978156288153864220329777460845590403615040025065947810502485687685638394683444603856667086559777955523664037812876975033450124822309389478479347883459380654884211724144501408142915391776678029457618125633009139999344 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c132 : Closed 5 [⟨47,2,true⟩,⟨83,4,false⟩] 317 :=
  certifyBlock [ev c131] 269 50827967924322666361366976305365711460286669084248710863975368115346873845627633642201128118551257126427356705479004356650880106570588869041545699633419515900183235855675110380423804093573318557383705835634754113777109159291289704463998386803465169158469874926503793032706322638752164596859447345398575957412641961971680338169755030028194662250897029704804021248401961577316632724106393396443838419436006660572795243867248117672133157692249026938806327582192599317582225341192898074221617568919598459357927684356711376783486619454669113899643738228570656897935825752444793020549349741287356662707170916401655 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c133 : Closed 5 [⟨47,2,true⟩,⟨83,4,false⟩] 271 :=
  certifyBlock [ev c132] 277 4601634203783207529629278373762365920674804078588016277399935799152793636530174728825917018468133657610054548300682433823435787156528733621411563920854258420663610438327991765854692314954398367759099510897547338979353583039698839340749377742072803608002334236527934007732892698625978503590972951946886618477899179064329073926169757859435130809388114073800436476284947971707693681649636529468918718352519271510976679767964991633455442501690107465880363498193240595359590625376741418296079776342036502900026149613361488432787542498537444148275635230015047972415213510612912060091199083763696119 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c134 : Closed 5 [⟨47,2,true⟩,⟨83,4,false⟩] 257 :=
  certifyBlock [ev c133] 97 2059110137044172499532483286771443553264601729523562928904118827920083877937777903419132720989941110500485499606477016413259054918042853615420511017324771914278746641817564718335436293415860271704406067376453462649917899255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c135 : Closed 5 [⟨47,2,true⟩,⟨89,4,false⟩] 331 :=
  certifyBlock [] 288 168854496048203316222345937699500601183336467587930230334790400511897589433756129942726957131787792099698068268022502456657598947206121748590264899762246674665726921740673648948024746990702884224786037313566043758973068841430922377589023957965921419659113732127711404580293528790841948319680205591785834395501558082274451469442091418609624494469611658133738862600502541775101427354266263715405254459113444592012383636336737525395599967096587795112613467311485573112386136561790245664357229780347347421985028797452471036428430477796033845706152472079358687518582125478128626869606165330379269757601872130879127868687375495858683236752435841996657007534913317429160140291518667797460636221734647939440 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c136 : Closed 5 [⟨47,2,true⟩,⟨89,4,false⟩] 233 :=
  certifyBlock [ev c135] 287 891692226584040702367535753826837973989829852966653548533540648156998380216542220272245220855264458517604649925804322221830469429118530902112777795996637370404501211385908388339276403139733625166134948791787842020953013269318270220974524473513513822965976656098742722597146948350805376234601558974458493388575122539514399710347080663508695543206371803089999214079250200450434468407886545086785084667951223912053036825037993862634657618822655749106846412913967771502483394601639388375077491519275926460090412268663595616280647734743411233945833960845146892513161300929876865756542326775459262072762720087519238969813588028003451291602603395482103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c137 : Closed 5 [⟨47,2,true⟩,⟨97,4,false⟩] 269 :=
  certifyBlock [] 286 1136631772999619546489870051837561125244083638577401860875139302460554381467320956661580945768708883344865210276412154152080221292383745478947755690939955010988870787639988463000582426972077421367552319087202514299115453404082727222998480968813845902966942209659664470722160356446891641997188378768122403227151410717126712772748012015365161973797549212496394820083072576666386638463785160285506422829683232395612441354570884676982157298312473508886147557220375517697359614642469858380487335023957648493509386089357254976944451752869043044217718711198942756649679562379894034025540936613707373635474006269900094808899786506710271903775596886919204608200157414261360 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c138 : Closed 5 [⟨47,2,true⟩,⟨97,4,false⟩,⟨173,2,false⟩] 179 :=
  certifyBlock [] 96 358330467152795637403760726274270425227347330209972662851327557639143136767059867959429535317808868881792015986928149076512525693453575135814804935811985419567380308545578564182054938741582329338823362588 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c139 : Closed 5 [⟨47,2,true⟩,⟨101,4,false⟩] 227 :=
  certifyBlock [] 271 34272099909337750359156965739410306127098758178466990658185267467605243853299611980096552987147556383110543343767822479277721771144690893109169102059914981354748858981607438335702052138626087834532116149060694105180763110219167754339389939855294615342858386183021486204819605918826155405959564066611247572859026725139915302342908255266135711039041683265642067753789871183568237382663809536876805425606186741955852865558586624057421063266784421580570119942752924077928969867621886879781213189341479631613906053357795414839046927499952603661675715156892271135269997227249663422752048944631504025318014741147788929878434423437590575442194821063792812400 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c140 : Closed 5 [⟨47,2,true⟩,⟨103,4,false⟩] 229 :=
  certifyBlock [] 271 4259077932830337503590956622955370740916942757629677310608960760709668964280577686440425038892820301376161261881166400595438459479125315457651875962661424584258195178999570308586690948423962025081677165316031037729370522337243472556159272142571470605208134321195936249862197528302892984757903704927388169406935824859295172891022590730196792234788208744241879599386443344631246428384831630960497385170047392517274107581095045773998001157961194400620142594587710170068171208463707230423128086660038302455056949643017863014850944521149680387300735094203468348042230286971444344955471027707473772450951609234386757712950382118371422722179568 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c141 : Closed 5 [⟨47,2,true⟩,⟨103,4,false⟩] 167 :=
  certifyBlock [ev c140] 255 1414225006481971656968890699637993800160826084187044134274215815520745509972501275605829106934574919547303978345535596844068763915955843346963384597757427777649919075832870132742677493618703936032603447606652979657109066131476544775932144437353840442359531303003684841726727224641368534940485781262668506513039947583748776231429326108066002063072701772576205107925672933570032977744194841072164843378217621014956474537298207579657963726480899764847085323009514459330322957053537632308191827103466247820886550804036530040324981239 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c142 : Closed 5 [⟨47,2,true⟩,⟨107,4,false⟩] 197 :=
  certifyBlock [] 278 4135015411152959953682208432802288939129968880774905767477464498738552612098889619658453782122330409934905155547132597957483929812351450080746974077918835656012560859584386818303383447445079456975653584910922137109357893691525190151192899604623991847707237395651916662202517076660127784687248870502691334733475337258851730872152114726639045134310163014376046998596709095061503498693309125628833396348517714454495477335546943573319573979022174942397307024759840189745851348837295238537989737536928703489602438600535116298698580168584674638616755450501480990460778237356206575061013176390033966627331647444496222345761042648521317826716721241138554650992 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c143 : Closed 5 [⟨47,2,true⟩,⟨109,4,false⟩] 197 :=
  certifyBlock [] 283 2265012827268963875403937710011305700971143969848857294137542113163427919448402188590763904252527871348062638672296620731230850666949539403552362493491909808791110477160909954055268321590405766351939282119430831597174188545759483053725336228647073788176663183647731846151500279727236258535444319666664220524642128025303639634686867065983380201931283668341698409481619535719802988716132341423767373422415400847733400084768744217985155881282708569113016937013004449409556709739471189424520503577791656736700763344115084696150197378043913317059758456435341954259778830261774193109635049637340573662917383431947902778698481407092986145469857703561304729861027492448 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c144 : Closed 5 [⟨47,2,true⟩,⟨113,4,true⟩,⟨137,6,false⟩] 51049 :=
  certifyBlock [] 3 69578589966364 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c145 : Closed 5 [⟨47,2,true⟩,⟨113,6,false⟩,⟨137,6,false⟩] 51071 :=
  certifyBlock [] 3 69578589943836 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c146 : Closed 5 [⟨47,2,true⟩,⟨113,4,true⟩,⟨137,4,false⟩] 34763 :=
  certifyBlock [ev c144] 30 8235800636923435866171176933784988625765404440290285986794750639569989853687 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c147 : Closed 5 [⟨47,2,true⟩,⟨113,4,false⟩] 179 :=
  certifyBlock [] 277 7913918676384865159654740951289590694043281780403620408803056424147713139838690368639661950877237002593678075584506652534643064565182924685155268810171496103044916588992429228935853196026402711895193988934866053837287899355117689848510264406333922681173843932097179324489999989182232781189121764478519567544466313863487352519677045962581120996432525354097539428731640977360436412732568051073367492431587696946200893094588896688320576738580984730741231005134087861771749088422329823100075328781163372366876986140740280871702485676942700481624304189791480021988165305794182011857387661989772752555995546485670749487548856972699900452307151012053107056 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c148 : Closed 5 [⟨47,2,true⟩,⟨113,4,false⟩] 139 :=
  certifyBlock [ev c147] 222 51607542047721973264466042805062327474742705922499994195358670374666943410838604724915256659823244674699313647117022214583561897252904408679580561437194598429849011720072425927846591008859105818186875269819042914915939675421079314651389864324254380562826805788789921728976989242337164530172800416939616596598122545507687891949443338066002076011690649492374878668870220837982966741622523846277989377438126698828446419071165352510158299802160439293234804652861384998507642989281783 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c149 : Closed 5 [⟨47,2,true⟩,⟨127,4,false⟩] 167 :=
  certifyBlock [] 276 453925015911342924608936658656989150605313895817800761767221751230910983580099085393448437258952332183985200875066529356156282171329597568285211228270833919055850968250845762014534202005460367653346791173147520254424003491719807853732074854678174084578384408713341955958315506775575474057038718105406819006800343925774383255995562366911997150248146541857297385884748093155299891701964418422760433631008148037539313963698651428374921799848869458475784804849714559306505270454181897541556642443582792670908739002873233861566931028456610759639003933386883625189489116614336712729428864769120880824315867493132770942463232144951358364993287541572133360 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c150 : Closed 5 [⟨47,2,true⟩,⟨131,4,false⟩] 149 :=
  certifyBlock [] 275 27456921029787260522408983875029976474215522363716995699223377888603116880058142847746576014062361759717395399683252523690977939659546470537490422181418362876379447127504140003727457459499573750770863737598605064682134765584742223761130404277343294919641862091418024126735012913709201209713033719737131309889893632216972528778622625647273932478020836424961174323120685676586282966850718549889237062195863545703012938010399158359443146445548170474984423940407055996202954106799340273475623447611929206219577486470187895098642539370358048007570922361657391324842286075991159410296134712915510705525958753900268827754500534844019229040 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c151 : Closed 5 [⟨47,2,true⟩,⟨131,2,true⟩] 137 :=
  certifyBlock [] 275 60437008491170951969431427563618396316997897898000656167750625733707157032266284707053547306638719551188746696564152975573523827646133453604282462509736547702296728375494913685165898889544464038526381351034231432903959439322970079350989092613193598271815825679570097538712907369039798483292195573263810783535678560112702865939664247260769755947256329285129560690166619124104889084742106805633591396718611889563043773190988284372443432876716991417138819725280652596896927933570718231754782897323326145804266785835638544708120109714063312142379749152316790930209828730901594627733583248251505146504229020138025655764618560565898810586148798251376 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c152 : Closed 5 [⟨47,2,true⟩] 193 :=
  certifyBlock [] 285 1832248937141631891058063592761933785066063391667448360894812520492187498633678997562963355602205097966828666763057552741293335054855476536979596110025036707224317850867229673275290210013555266110419456992365379898161711624751344908131857369245164787536676071607543938594662931485169414985360261737272895835042049751094029112869705817961022913427445830872750742379162167920430269891070092378726528068766328743194060639144909358031090033054239071671171561806886993662688018874036281391857081959508774609134745689768498308006453559904 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c153 : Closed 5 [⟨47,2,true⟩] 179 :=
  certifyBlock [ev c152] 235 4803736254394729002504465188412480933979119592806816359200338869659629151171151552591075461427992074228185528769638993323294918065562165639727629796988248193111994523279591450358278050263549156571755739905907396019809269616719287000201648721875555636865692792336531726390245350669384003108726321605338761890935747278933002072624588652154370335074888668530710479430748108801341854603505819775260975175484279896452204042750150804423555020465826884158847021491441088520951499658041699860983 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c154 : Closed 5 [⟨47,2,true⟩,⟨167,2,false⟩] 173 :=
  certifyBlock [] 226 2245085722552535758515830825662752448628812420209482673588802814822042259408479469503955931273530028952117537231989208089368438598529130531603256753892044910450582907357637158136230640081664430838342292403808555552630527733031041486820659017990601882543893263434598187232383874915081100493228632717886935923104309669171844536154609854056009014849219930540280742447659185688201852098120322467163446635949248034897802443977556429378118670036267990306803785537035266065941815965159046419042706839808950714992 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c155 : Closed 5 [⟨47,2,true⟩] 163 :=
  certifyBlock [ev c154,ev c153] 267 46827237513507342213134618232707302712286629355059817448845630230765294792762295795987771953573537518174268610490696226494519695356896157067926768935726054842641074369994054432750983537125019387083500874050844362950681135438255960364001226299502741813003473732411720274611036080744977648554392395899148205194136319071408437391950176055100969962609541679458805322559427086979967682551229556764798839861525902578217652565816196050340850188987051621572237828167140093153461466763234710199237716638935793804593750774416202977109520889588293759228637736336506314013196191690404092110212935975927 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c156 : Closed 5 [⟨47,2,true⟩,⟨151,4,false⟩] 157 :=
  certifyBlock [] 212 1913525248854721361942060155162223134968865780020108091216198118194660812839492054547174915569512834904724929582972162482326856649461800368474349900992318841024249696783245321930878900913443965521690082171117898820358806883632585340345422294717249475872585012403745921778955732922183365479963660027614409696397950646558736708889544848182469697350086547362374967353749695642277472228663694874981950152917408086825854978452121469324135380933292063486651799286657309888462795162935536 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c157 : Closed 5 [⟨47,2,true⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 209 445527387529366462200706671014523472430496093599944961356331494958802104653405733885871931264451887880431260806767125641975480310082723490008704225003347139449990416688898271517476673675570861337715588562881239893816376059861215136595239444479613549874924742974945229016358937871738299935322946967642415023391287847831876883558692572356595104203067645307852111125620491432503421765313079936260836283762722343355255547173533414741416816087294219621351989684181283998167264 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c158 : Closed 5 [⟨47,2,true⟩,⟨139,4,false⟩] 149 :=
  certifyBlock [] 276 388807690068137821604656574802437231418945527392106345230553782433279187681791773754924667554417362750127771631922136755802599249071242916520425506655881415621573037938559925426166549486431676998372859115344366798090619972249440156007522943400656600077099771090920088921184474644006874343597901462834725219883986691545860025131539593629382363066645441136819405985939693000596536313963668689402389821508808008854308414262135055939256010006059089607559045465626595872777164030561940424692545443950595367965696249516688774159521304921621327431493465928826485043763712583897174438025549469301332279874305604659699958640 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c159 : Closed 5 [⟨47,2,true⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [] 257 17583230145327796521931783346163115727710231128374577814962978200783561175183920604232271563753396842749765388461310726697157223350441521069660887628205696630775578524724761311689443202171471031663758874017042906685883980005344128465506289295314119867869430038964456702319643511139316051831123212681752427094409527857894748750944711439369988564639243236530936558160974966291108202228959427863668337430401847898333001197131309281502841059567028845957605511911285468157361829807941236427982744860410300019726839592409908136186272453210930969586519451281914859957143197374058883754462346439280000462816985456 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c160 : Closed 5 [⟨47,2,true⟩] 131 :=
  certifyBlock [ev c151,ev c150,ev c159,ev c158,ev c157,ev c156,ev c155] 219 19514010223585734005505325136821697167814743623761530005178711242209938032833033505686872333475256050727961115107699690397778662175588348350887773903187507571848905188124820676551963705050562953348071121660876144065311169957406491493982566463738277733590962669204664305048736313584922925453367230824239347092524277925880918676749736477139699696072749562866604906583544277423351479488133762259690187471617608685691902049565379025942481836826709118900169690180146098383213718385683362317508653600193779633705848311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c161 : Closed 5 [⟨47,2,true⟩] 113 :=
  certifyBlock [ev c146,ev c145,ev c148,ev c149,ev c160] 192 1723689230070995871207819168729740947098091106892763793679858525108620466431521044226407666438037260048425372162347941078491373070896566250605406027630909158182395540090376936226230510056673911682229694225621932320122446745918976971805921202629309959637907092478296887990567029821534574702458935665012368162734357210391543467867705843551297514900463514167466322049963054822785497130932634202230734681309092227784062708428365194808133555251703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c162 : Closed 5 [⟨47,2,true⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [ev c142] 212 29415590883571415470528179574512560832049344164735018388337467754977942051473803232506125600663350233925923913523502396622561556591591138388584156865428294104422211179631364817030250503547951512378561482034302950942396442159150100586720234861242229294886298923526288996331676160955795372939918405075547604850253888801139198905623699446353152359773410346656909024022961078278807138098631951291823601556665029188325424469991277234555901176926410341839740668432973860170893099338546588910071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c163 : Closed 5 [⟨47,2,true⟩] 103 :=
  certifyBlock [ev c141,ev c162,ev c143,ev c161] 288 318943685627729850033826450218717997696723545822222762536137933450124016120746091694357846875959609159831296606122363396252730182580554843731412111798596102197484297695906336754328416202064367886444151816397599291744817257838230958484499874740813524731615707611296971797591773927493447603916639023622794502772766482727581755844426180482738767606246406015350407359786837520391938366131446129996152138933371335248501548785023849939333021064223817535048872481307733265981036902423895677158644323851443280968187240147704261132649234523166708880039277779819211726439812365096107648790827834924782837792955323062384088309450418652645510755132243234100966445016868855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c164 : Closed 5 [⟨47,2,true⟩] 101 :=
  certifyBlock [ev c139,ev c163] 253 18212188498463594466893984486901698863213455064092749885174050762212834537781035079025929035818443086943595369908793691029375022971665033100006880422928981119587797267670370766759373972769101803552171281674710921724080571930407216542411044578227570602024919996791865922314528221218622120326115314835484328930535542276491115009884525053720769360422745570560960781283352211781994149828277520271690433324965500723867884357829177463485355118283078324850650892775197209446067942195373624606133239004348685715932521718843446292713839507435328454046777914240651313801131282470462455 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c165 : Closed 5 [⟨47,2,true⟩] 97 :=
  certifyBlock [ev c138,ev c137,ev c164] 271 3749164477736296018508256257122778986543042395349667100783391057226712713553231236429920172268529450171866321084034029411515277654504375841275318687849118845376285212612552144164399399220798383780600495697594237494585261411689055052819487750295569495236617360777634799855237168936610661059886323978620253363618069595787310443675613741234863246915901102075055426279353741306571278475423055900828012282771897620048468913245155164029486452101988912380953864997296025514221317822431773411075690308869047611478007957098022405461563182022920760428968757760169971684054476685422893742764076620549862238826216034781193260687615479 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c166 : Closed 5 [⟨47,2,true⟩] 83 :=
  certifyBlock [ev c134,ev c136,ev c165] 215 8015220732813564795460573113517863937303775863950973652979075812656456435736639545149947534033661358084496884976350960263787957974127179566929147539919216444255691466273545957878640804890985415340804798053771198071087629692999449222755881836909249938857910684288722146285133088659408125889240765416982516985627048625292512545024045128344908230099799614807226017136304443451931952603878386926656215111631513282689338954317600776203241377714193632742916210697643864575595618696859411959 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c167 : Closed 5 [⟨47,2,true⟩] 79 :=
  certifyBlock [ev c129,ev c166] 180 5079388358888175689264736996436603719562764400986047247545317968753209019242223408101028719987979861562617060250910457882678721022522701384686273408093794114882953053854664231269217423335970149738774508199101391771359423312661509372164881600196904220218334518498504993312676587241397781067012783851258486323245006365176654570281055595087094522162098701964843349642867954220501481542010865116151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c168 : Closed 5 [⟨47,2,true⟩,⟨71,2,false⟩] 73 :=
  certifyBlock [ev c94,ev c93,ev c83,ev c82,ev c92] 43 51232288470916868987444943761512859111672843942958898656474964295146902136305515613959387567730182421098336033037019639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c169 : Closed 5 [⟨47,2,true⟩,⟨67,4,false⟩] 71 :=
  certifyBlock [ev c42,ev c17,ev c16,ev c41] 55 93415620694232837651748126947533614217049347682876848559519734966142303321889575908260888909640623137070175760706684779436632055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c170 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 535241 :=
  certifyBlock [] 2 14381084 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c171 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 519041 :=
  certifyBlock [ev c170] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c172 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 502841 :=
  certifyBlock [ev c171] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c173 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 486641 :=
  certifyBlock [ev c172] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c174 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 470441 :=
  certifyBlock [ev c173] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c175 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 454241 :=
  certifyBlock [ev c174] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c176 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 438041 :=
  certifyBlock [ev c175] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c177 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 421841 :=
  certifyBlock [ev c176] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c178 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 405641 :=
  certifyBlock [ev c177] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c179 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 389441 :=
  certifyBlock [ev c178] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c180 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 373241 :=
  certifyBlock [ev c179] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c181 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 357041 :=
  certifyBlock [ev c180] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c182 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 340841 :=
  certifyBlock [ev c181] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c183 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 324641 :=
  certifyBlock [ev c182] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c184 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 308441 :=
  certifyBlock [ev c183] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c185 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,2,true⟩] 292241 :=
  certifyBlock [ev c184] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c186 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 530851 :=
  certifyBlock [] 3 69578589923356 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c187 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 514651 :=
  certifyBlock [ev c186] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c188 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 498451 :=
  certifyBlock [ev c187] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c189 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 482251 :=
  certifyBlock [ev c188] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c190 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 466051 :=
  certifyBlock [ev c189] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c191 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 449851 :=
  certifyBlock [ev c190] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c192 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 433651 :=
  certifyBlock [ev c191] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c193 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 417451 :=
  certifyBlock [ev c192] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c194 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 401251 :=
  certifyBlock [ev c193] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c195 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 385051 :=
  certifyBlock [ev c194] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c196 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 368851 :=
  certifyBlock [ev c195] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c197 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 352651 :=
  certifyBlock [ev c196] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c198 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 336451 :=
  certifyBlock [ev c197] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c199 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 320251 :=
  certifyBlock [ev c198] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c200 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 304051 :=
  certifyBlock [ev c199] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c201 : Closed 5 [⟨47,8,false⟩,⟨67,8,false⟩,⟨839,2,true⟩] 274661 :=
  certifyBlock [ev c200] 224 5227182931636111038183531946886612061779555765484140582174235182477859609308837267903351434197005232486912326884278057161100540307633471979959615213210500199803353507123704104942161932992010275792327866596151707182035078705313744042703373634779061668526702566224550738429152534253238582097996768248615929004603236289151852022941070498385109190664792067252016561496141528433510593756301080910098055767209635253391844831705193315475764456511348761469815314419606975701639671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c202 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 521063 :=
  certifyBlock [] 3 69578600208412 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c203 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 504863 :=
  certifyBlock [ev c202] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c204 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 488663 :=
  certifyBlock [ev c203] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c205 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 472463 :=
  certifyBlock [ev c204] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c206 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 456263 :=
  certifyBlock [ev c205] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c207 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 440063 :=
  certifyBlock [ev c206] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c208 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 423863 :=
  certifyBlock [ev c207] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c209 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 407663 :=
  certifyBlock [ev c208] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c210 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 391463 :=
  certifyBlock [ev c209] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c211 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 375263 :=
  certifyBlock [ev c210] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c212 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 359063 :=
  certifyBlock [ev c211] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c213 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 342863 :=
  certifyBlock [ev c212] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c214 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 326663 :=
  certifyBlock [ev c213] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c215 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 310463 :=
  certifyBlock [ev c214] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c216 : Closed 5 [⟨47,10,false⟩,⟨67,6,true⟩,⟨839,6,false⟩] 294263 :=
  certifyBlock [ev c215] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c217 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 527029 :=
  certifyBlock [] 3 69578594099228 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c218 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 510829 :=
  certifyBlock [ev c217] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c219 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 494629 :=
  certifyBlock [ev c218] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c220 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 478429 :=
  certifyBlock [ev c219] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c221 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 462229 :=
  certifyBlock [ev c220] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c222 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 446029 :=
  certifyBlock [ev c221] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c223 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 429829 :=
  certifyBlock [ev c222] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c224 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 413629 :=
  certifyBlock [ev c223] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c225 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 397429 :=
  certifyBlock [ev c224] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c226 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 381229 :=
  certifyBlock [ev c225] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c227 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 365029 :=
  certifyBlock [ev c226] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c228 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 348829 :=
  certifyBlock [ev c227] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c229 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 332629 :=
  certifyBlock [ev c228] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c230 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 316429 :=
  certifyBlock [ev c229] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c231 : Closed 5 [⟨47,10,false⟩,⟨67,8,false⟩,⟨839,6,false⟩] 292661 :=
  certifyBlock [ev c230] 16 29221895604576939583660225531695465554423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c232 : Closed 5 [⟨47,8,false⟩,⟨67,6,true⟩,⟨839,4,false⟩] 274777 :=
  certifyBlock [ev c216] 90 6664560694963197777787308928002655358330912651376338164467984375856985987520803528609084350125843594256724966717793767732782355763421286613972279976320932787199439782791142671910555674748304340577877959711462782122630020391415 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c233 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨839,4,false⟩] 274661 :=
  certifyBlock [ev c232,ev c231] 218 20999509927805885006205870028223245452887105796995191774295165723900239343688143956423186318083129923478053980754561609220149402061557639421115704318876040305421598849804145549396242834183618096787650460183225994195534935872678125909153979128683456684613027985812514570488237303607228564492949890048777321954574263215294698987042308821336751456523731466661248429724531342148772949112843317725504662996941521435342479097747639105447554316281269158153877886340161397751 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c234 : Closed 5 [⟨47,8,false⟩,⟨67,6,true⟩,⟨853,4,false⟩] 59953 :=
  certifyBlock [] 3 69578597838876 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c235 : Closed 5 [⟨47,8,false⟩,⟨67,8,false⟩,⟨853,4,false⟩] 62143 :=
  certifyBlock [] 3 69578595596316 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c236 : Closed 5 [⟨47,8,false⟩,⟨67,8,false⟩,⟨853,4,false⟩] 43063 :=
  certifyBlock [ev c235] 71 14380071662692678615824986258852817812777441477194015926668883466500572187081530656589304459580173117560950038885722216204988146392659777326952382915745984515685489453998031299063 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c237 : Closed 5 [⟨47,8,false⟩,⟨67,6,true⟩,⟨857,4,false⟩] 51269 :=
  certifyBlock [] 3 69578589900828 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c238 : Closed 5 [⟨47,8,false⟩,⟨67,8,false⟩,⟨857,4,false⟩] 51251 :=
  certifyBlock [] 3 69578589919260 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c239 : Closed 5 [⟨47,8,false⟩,⟨67,6,true⟩,⟨857,4,false⟩] 34841 :=
  certifyBlock [ev c237] 74 11311434821347298294802642346962922021651205030672748316246276011596011530893305627296355280436808067373109358031274842939446108548260156050804706310407273467404791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c240 : Closed 5 [⟨47,8,false⟩,⟨67,6,true⟩,⟨859,4,false⟩] 48437 :=
  certifyBlock [] 2 15577116 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c241 : Closed 5 [⟨47,8,false⟩,⟨67,8,false⟩,⟨859,4,false⟩] 48163 :=
  certifyBlock [] 2 15857692 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c242 : Closed 5 [⟨47,8,false⟩,⟨67,6,true⟩,⟨859,4,false⟩] 31847 :=
  certifyBlock [ev c240] 18 5202373853079878070955577891551140032153908410376695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c243 : Closed 5 [⟨47,8,false⟩,⟨67,8,false⟩,⟨863,4,false⟩] 27179 :=
  certifyBlock [] 28 10411803710160297851226746994575558218796458462671346559918306376481807745052 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c244 : Closed 5 [⟨47,8,false⟩,⟨67,6,false⟩] 2003 :=
  certifyBlock [] 246 4281016229311136257021824928780168366647007445122066436863542280163644901544463245754614209687537171128087902787106287844569868809510769345872861034902936596631537402543444235372753579416017368139322025844655544876057004119971753853115513986495558782406418158719511847532211718295005770299665818712895839527634205049305159431292085841952357561840881394562506238550456725569638358760869095578844589841088641895446516210044645760469784372054273085886074477685354826894686515553793314223410859745714477649121338090913235158156414862018537487358986447028021534346309537357523788063388384798530042213816797055242559726486785615014275920109180401425004683882690909759119610979833877343013560144143785140041702930382310613984 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c245 : Closed 5 [⟨47,8,false⟩,⟨67,6,false⟩] 1811 :=
  certifyBlock [ev c244] 97 968620820949863233473119126529998208051536770204274547433282119052004523593529722362935403662845284584598414021618896627903211828958275932940203879780110469277581245940909903307495324771138851138215516542864424106550949334110132336480835131617190920871730932646123783429051364149473508085218530263543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c246 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1663 :=
  certifyBlock [ev c245] 113 11147920498097768399943245120136383944950506339148170782174108133841960784425337927422940434342631141060735308459580818983311518272319461827658175036370417597727722404422983766406402358885853105398216732001640904471897331759180300310028970794947056112160065317290544690630522864888962015377632931504150611461457281527 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c247 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1567 :=
  certifyBlock [ev c246] 265 4334190044104748613615754972928160733704860125300902617905585264518230008145555195435700137698929180964111524534347532743899181156140180769621102077815110621931062429874082232029076003847741703959712288299899236598579364191605907198721941913771322037908594595159793983437557439049691280235631205986995450862727533079755065497909735013714972493095113547252068285020275145437154603206868363581385202127050879356490126424867560461348752187815129238767298384169859584697517307639213347959147050673454318528123044693268840661598295302991287879936205101960672034650741807192185067154754286155317763980716024218334046476493379558323690129293815 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c248 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1471 :=
  certifyBlock [ev c247] 279 22049027194080870699630794697126517413703854324383690455361418328652969549238955046611259125008389207754877782330430271025228149844933969557294356972093770715563126144180398080413061856448619570892439579120329370913510955395988202319489256418379374910850494557326088510685384660929377040255341590447003286548216424390791622857686693637980678829155004620123343246300141940825211065914222394551871820025287983284912729355227893085129897876718206069161072730828030355578810266264264145783662205623077565481110544084398484582761111801065041069186764618634592626416737653260506902979191725676142574660021611338535912932365251983263891959 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c249 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1373 :=
  certifyBlock [ev c248] 245 4627678038527459371910475967582460652107699994795306712756142200332337359989287371405149238013233894348576588162478871755863210006173860221678403443157619932730800012933461226205723655443036180510086417768488198383209944941987885066582587445128963421532542254890579460192745017001472149757069464986366365566808040695157390582626406609207155421528511084572979216760381091582481954336251332203822861319453392784765792815183751167232972466056382746536111019657812349442540695399280025402846572999008227195034799626358368476330535120858860455150489497207287 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c250 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1279 :=
  certifyBlock [ev c249] 278 4025632646868855062137224927215849904312890165809233066712416416701293420052488529769002243211460061321489441293074973031462060803482977577817931436678086730586706450740270922528435084722130373427278437626032312631528794646045401759759188434356607225695885375152727052331507657935184465382397589955789024214128258137281050677983154057131333275024553990342902275685950903554181979505640699777194807504778531618794344869181316538549660965275904645970188919666559941267802776728077464982944362500739740087167646283120497594167305671816189634682127470211028931334433098394416546842363254108541845352021251747666909194053095670967140855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c251 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1201 :=
  certifyBlock [ev c250] 236 6425421145365394033175866005942912462082182545240228978359330363821221524298310381612973881559852878852968120683937668340916864296560190979650344130922331514442792763109204525363862523241554239468106147797510386071427643179191340771815285655156748893476316943608200525731385056416977516657270906001978485176824858881632093503749291260431768280277976075285891093229609935488599338983683731697921901558118768830649752609451659931749194055825100946439776105061407065802293572561380645140936926964477751693731887752735020324430622926470469878263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c252 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1123 :=
  certifyBlock [ev c251] 170 35594486701603745193761886415425351377061179022014468629452934045878705458760680869770083833432413708526929977948161969509282471798054859941368811978846610526961397240537052831731828063820541268087377846083480305805247969185496050009641913022425534500283634906410785416061139351054920229473358265624642947034188415080446179724042690050463000475028376757664647727006418855848857868104064771061311158342829941686775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c253 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1087 :=
  certifyBlock [ev c252] 187 181333137631000607259360953136215027822848569328098737614240005490890031656463387612028655914193957963838038451592968876333446549396064155355235197346448089590497717050935515839459800352666647024599520615992744391307083122832107836972175667818417039148167302283711420440917549283524635921389339084976715768904476961154702804312165275737422985372709082269383355007158316783838921219604609388998575349576696562167 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c254 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 1033 :=
  certifyBlock [ev c253] 201 829932990834933456819888158511423679085617452927947806932113251806760230353352553502655603138581155477840860474218137577397736623143306146294656081693963139459582551253943149135557132722059486612848266541188238182095523223794548761979558214057971782446438461874039427136468843458907089977629779037245619905005037357624877062196160141035121678810715472013859668255197443606252743987913451821719046237618098284297983414468768785762764169825710390015920389568561655 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c255 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 997 :=
  certifyBlock [ev c254] 169 913941991893872739030995725355801719331088256336788689594075234985181278207330944568086635695480761460539108845857872422657095777975830710714837439523606961798853548368634486202007455097419230936156767182081669434423372602894464152845159241658487448692163561947654344280921803815662600256354710847292464625461308535050844651768504020688715783490744814916728340602589703191518216695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c256 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 967 :=
  certifyBlock [ev c255] 166 2099095437987303443732306023352151314105997755519241900081266328862421691530531258850478957974981730019890394120760742440941091026215933306282256986546646252386370720494572444198746256180151708492484998873512126553565970855383677907298499711779186530956698922962890828413432009300563666666632256294263173249496101802549951019007675690602180539611904106845640508798370295 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c257 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 937 :=
  certifyBlock [ev c256] 222 307409500877910384770721026211279540529712042401963034324620399760260554668480011340302382400788297858487709430439714925587061724158957728255391728661139309648135983586304498899916325490811900891539464709150843533958838146319990262608336959083654064068314007411287102542578228639543315272538774613729545054801133966845249752821043773798873476025491271041642871860834587723214715577272561488811909618566916883737246767306140460440148523891295508965932489983550521681774867543982583 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c258 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨911,2,false⟩] 919 :=
  certifyBlock [] 119 140415648520917619498903635411035912312975600167666000529475017063008426665065132779978920037183740052399626404676568344719515532222831017550802453653546315662832012546163016648852781492513616922778237136548193357046291537730446584415682458980380 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c259 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨887,2,false⟩] 907 :=
  certifyBlock [] 112 12101701319856792383256967388117558011923529361734454864415436787327221007183956780783417544646659221901200985308470857485742960553709991252505779926435252353555479196161323657189692309394213597349456941910243612989354012 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c260 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩] 887 :=
  certifyBlock [ev c259,ev c258,ev c257] 143 129145071091662177364418480416987010953640786339933224373342385869814679197904535198528772141547007715218399205585736910934860200329192518904796386553772509683108526667801355591356764460788940836326837214449241708820238268303234371779886068639077062448156108815559311215375176124149175217629107674520465566788745451717259396599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c261 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨881,2,false⟩] 883 :=
  certifyBlock [] 51 2638208524691892552569274520269854855507229548885800798668292003998084576575981701300443177047778168645037103323164 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c262 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨877,4,false⟩] 881 :=
  certifyBlock [] 72 13280174847598477770975844682040340122857612262342793617882771443997581939262568467588939221067762395420752302700163115255343585627080287200057372 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c263 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨863,4,false⟩] 877 :=
  certifyBlock [ev c243] 44 473626188806354896634790835635097311726241452923071717676301960881951393305387537581494671890987133239001591 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c264 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨859,4,false⟩] 863 :=
  certifyBlock [ev c242,ev c241] 29 336598790742125265712286086049595215912241017195430671625563697622712116215 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c265 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨857,2,false⟩] 859 :=
  certifyBlock [ev c239,ev c238] 65 155206321479979545380877591342013166176307861559095231384428316135794262307815928353887663449935476007779727963509608877935261767505318346864545481214214944191387445289975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c266 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨853,4,false⟩] 857 :=
  certifyBlock [ev c234,ev c236] 55 6710698640629543985479153020436090103146115334097747191808491939654634463525982359022442889314011846565252214766808182373218782426150396919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c267 : Closed 5 [⟨47,6,false⟩,⟨67,6,false⟩,⟨839,2,false⟩] 853 :=
  certifyBlock [ev c185,ev c201,ev c233] 107 39009360446943101120239208787207296884458683868624713502581349885241368992051999699801501495345927722156544771103725834903986665716970608902526360543759500774100543996628642805286289966923463593651476024304384581659602993420069738542834718802469274094530193188343 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c268 : Closed 5 [⟨47,8,false⟩,⟨71,2,true⟩,⟨491,2,true⟩] 122887 :=
  certifyBlock [] 3 69578596317212 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c269 : Closed 5 [⟨47,8,false⟩,⟨71,2,true⟩,⟨491,2,true⟩] 106687 :=
  certifyBlock [ev c268] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c270 : Closed 5 [⟨47,8,false⟩,⟨71,2,true⟩,⟨491,2,true⟩] 90487 :=
  certifyBlock [ev c269] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c271 : Closed 5 [⟨47,8,false⟩,⟨71,2,true⟩,⟨491,6,false⟩] 122893 :=
  certifyBlock [] 3 69578596405276 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c272 : Closed 5 [⟨47,8,false⟩,⟨71,2,true⟩,⟨491,6,false⟩] 106693 :=
  certifyBlock [ev c271] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c273 : Closed 5 [⟨47,8,false⟩,⟨71,2,true⟩,⟨491,6,false⟩] 90493 :=
  certifyBlock [ev c272] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c274 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩,⟨491,2,true⟩] 73783 :=
  certifyBlock [ev c270] 62 379779670747684923834552204687906228518368160468280515945402742682585672804408552685619376600882522401002136337832993533788729200665079 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c275 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩,⟨503,2,true⟩] 16067 :=
  certifyBlock [] 28 3439159649098642133970736920029334905200631954150120243592833052 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c276 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩] 991 :=
  certifyBlock [] 256 98013071126462458146463913581910120779466994764933182456710330207042142113033317413984261734045768440707251183547009807321167814550610156743175896615193957246709536741103562702684640264750135600511043039458054244797666981300119054494287765400412555072265104393282100658584379413840781659708766414723671431347723995618526075848993248360677020539976161962069889329381671589872211604959683008415682522423925698550100687155979189200537489851438386391544277688861177709682629832130471275736792221520499218418646184557341169874039285147426655219585562940920073158342624251220366042283242602304555044094212672346486725909211845325752162686406691793048794380081988710653559344704068111561263570162952696807611151018126144224 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c277 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩] 857 :=
  certifyBlock [ev c276] 287 617217117701958383235906695913426952605408433448488751024079323522200666803749140308335891958289802319190373442339654443018991056365321719147163936446381695487206277191613125542773067243807501824180682740951364036715639987868458105245242839571038932938654994485648176484519969251742354491973705848554785266023504022529216120605165715448602505627573548099029765344039275382010367750550511203990115390720845969442130078692445159644078569895380801776657816779520168596291007288200027112686709433926892337711425318220022546266027589441818354177340529774395158717958802180885279247711624312232998747216488471251325843591212812447972899117476127122697648073557068086724226791473655 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c278 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩] 739 :=
  certifyBlock [ev c277] 280 632256603145341471089300399439336929189413379605930794389220584329229787598096485820505443357898547613736906860601479098675839825428100939892965990788149866768377931862768949618696866026376868294253008900191411509726779114389309042724164402966393694184594471447592759416586750993013666523709062460520555458520895782192899895742575626040705358621100178384147711670190219833767340106155139902847438029403232636401257832144214465419807258589155321383509034849094529991023100881595449794583923634870135832809435425003008573823669024235807817240062235049531303133478980009329557277801292407873343657919017853149458478668055527194515827764619431000354278370221195767 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c279 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩] 631 :=
  certifyBlock [ev c278] 275 358979070722662485846146341621910980047375592639047308575206236905835099441619819651681457715299293945225312622149091468662982763193460402762845043320944408646616478657515647471250314210709063804898591163977291017532390925351427414098572615869489015038510017257247956201232014360695477268420069770867550177663222678216332057724009839106585313276159826255697902285596450796031776481702917661109618661609459832419214017462182980166853469649025004566066972001456936502023509959718371802827629834144410493493689065231014901366637177736049863637199584482803568002121237211374459529487659505587423013223126605862209649237809810768928713179639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c280 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩] 569 :=
  certifyBlock [ev c279] 196 14153882960598875789241525689532833466366676901197016892782492022710314601935148101404270243659466928234790279325313495282981317064365828216410146522088928516065556982538956452433235559468515066827732903650945833293708129384554701131646786859191613720903893446764032128397912316500155214421974257525236852506357325805417700570327339921363125493876281676592684082287539955771730659901026682688865337419073730858446668107589430569546112984643096323221948170743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c281 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩] 523 :=
  certifyBlock [ev c280] 166 648044636304511421792210590465790123019632865553347447186340798773510500495827131536313885596362474438452414052584662388114537693935482365661615899111674587737158252262386348277174729435406020799623079997931648302833100180454112878710743213593405849578035222300665974154807975494085711157774380593485382772251115028616609298839641502708693022170510703198136035138830839 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c282 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩] 509 :=
  certifyBlock [ev c281] 100 62833010779784928728412062420380354448516312673151807090507024162556404861412702495891164314024393653565635326769334970742203683759989076503879363479927478478415220054803557648608526950607701534476017509941586919927 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c283 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩,⟨499,4,false⟩] 503 :=
  certifyBlock [] 59 396590209990267402924587164573022770270644418848994185602024794346774965979829136188057574482299341859105833050213754113149017405494926387447836 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c284 : Closed 5 [⟨47,6,false⟩,⟨71,2,true⟩,⟨491,2,false⟩] 499 :=
  certifyBlock [ev c274,ev c273] 82 9251997731362777491162180139065652491437711689809430192933837272889677729642847337966703581992014065376989720275608481671712754325749639305170544686895636448275785232287533163511 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c285 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,2,true⟩] 159977 :=
  certifyBlock [] 3 69578597574684 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c286 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,2,true⟩] 143777 :=
  certifyBlock [ev c285] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c287 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,2,true⟩] 127577 :=
  certifyBlock [ev c286] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c288 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,2,true⟩] 111377 :=
  certifyBlock [ev c287] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c289 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,6,false⟩] 158741 :=
  certifyBlock [] 3 69578598989852 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c290 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,6,false⟩] 142541 :=
  certifyBlock [ev c289] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c291 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,6,false⟩] 126341 :=
  certifyBlock [ev c290] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c292 : Closed 5 [⟨47,8,false⟩,⟨71,8,false⟩,⟨491,6,false⟩] 110141 :=
  certifyBlock [ev c291] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c293 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩,⟨491,2,true⟩] 92941 :=
  certifyBlock [ev c288] 127 4631161406770784578779931881829368177742682465074738752470159078185576200478532554502378217251241104452345224832804037420228090708837683015917905368464096133787422873718995586038202284657294801188787487850022828065668009290718009019440522743672027980991175495298397375226241527 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c294 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩,⟨503,4,false⟩] 16823 :=
  certifyBlock [] 80 285441551161359857281124520723244428323939175751144551737807518727511874504529602961498327760771238498331346939901310277128403316889290728155943212517744511163012574898144307228 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c295 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩] 991 :=
  certifyBlock [] 247 42259015160691773974847497800644125947169166579588982716086569781058929843330190690185530941422559569668197514302439927745442589532460648036055020217616783531203808170112014052049951277994845593542658099628238481143567815869958365917404127278820821050853297248122531135757776936094968031509785167589882255653110480205868236678878227976835453788610362666201639932236669360833201845771182094949546104182680382198772811050999326915041162677755450744338076472712966358934719131806129158574237539556687760554984672472777843909899914327612730544839352798072142515205326227164142579529071055446657109957765554000831206435118739573660526869050878862582000947911704074256117444834070983576275823802949268192 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c296 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩] 853 :=
  certifyBlock [ev c295] 270 4691255281172833877453647969079183377735090775041332555092040561141888337305776596346686845725110908559048294649843751080672912450602768205624111853144970826143216225728017405828628477058734585299191241333821232708731339191567686144070864891628317291112403472378575379969352255155157794803595702192344327528746432836267991174570656832262967999019223309583066274304401609048904521095903640102938311278118147485230350606297698808275544993008054127529862509843637844043587555906065010009804730273344467054436075153918863195842232977770749732849809742502863935585911630935949787812878646194108510171169119326133333707209516121795310946962746539999735 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c297 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩] 733 :=
  certifyBlock [ev c296] 290 274056855000278173126605726270762634720793768693053209070992972937892213381960855543781781867202281831386566244376571093415775015637293792545992420183529650870469891598408176716605510690120221889372056903406426345253185889772272987156416012009927985686885568623724684944879097796924111952054279207833176561468955426889716056855340633580640880220205755884482291296612389081817011007050225979397180277435164855919032608136950778488015716335259780390204190315413959051072769293418411439567520849109737973521755445159959511764272259302872102478830803812165177457241997655882193617767162505420364128386942377099160956844166234864585336823235547985632610149235640401792303607 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c298 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩] 631 :=
  certifyBlock [ev c297] 283 59055250198148011221377395536679898221124681380174431810030972402107063607306888889909971520695938426178270597617631257787925974940646482703733754561551957332503670935318479116387212071086359870293667396090742622359320128088981212724545459152640907677686405628234120016847173753160169018084107476384805312651696741508043161983687350895302353424491202632955321446730245802649113057702462914578329072123086474328313451318714791899836583461037039120752626566984364994417772131438461433545163696297582266357008497828178130359160629498680180136043568224371109793971187488056151180177226908103068263222545336101890768120012803267036599715342446096193478974437088521266395316727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c299 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩] 571 :=
  certifyBlock [ev c298] 224 4411898410303855286692722165782566616952188587038343823662317534183594196150429400390361379928664424015714860399832109606210021269256226860772041418566212526201890197446503657290029721260280151434941140480649013500258882649643091534981621578505101936909622051713977580439255401671375456776238584058464791466838913072231587273557910920445127263027219819372790621464994101313891568720470422723069089151687054398930659678512844268495770420789407257115836044654826381619526890323004009125164269061767671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c300 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩] 523 :=
  certifyBlock [ev c299] 129 187722435456854100754656676260771183033250681855809650167749127515407284033539258394632292809798458037016659352396124246083960395653813470853504094237757684654216559879287740344320867781651581121428903020350612513284606638461464814715299271586400405307512180925657170032572207908187652154576257384951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c301 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩] 509 :=
  certifyBlock [ev c300] 81 407136585807519102894322049081168276859916690965826126138453045089282866241216468350435752140276474929646214646836385385243718284219669519032863629591458442178626747119098842175972200120823 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c302 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩,⟨499,4,false⟩] 503 :=
  certifyBlock [] 85 3375716086991721940541189805551665644101222014529289652882596256875845790734559140067720375558078690687932939821708569053308364853281228078789160805065441292597456679479984534116380 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c303 : Closed 5 [⟨47,6,false⟩,⟨71,6,false⟩,⟨491,2,false⟩] 499 :=
  certifyBlock [ev c293,ev c292] 124 274254910673992787436152929410332356764104535475130115148614194530711479245608394001652961313461830734779283858914431241459470776321281069836938605000183050207240218736879235358721537363802636164812894003240823983166764569603344452492676267050158901885461495 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c304 : Closed 5 [⟨47,4,false⟩,⟨71,4,false⟩] 487 :=
  certifyBlock [ev c303,ev c302,ev c294,ev c301] 87 715113666589996055112598828357411536617183401780021046698544373877023915737574887626771698661427434497060799576159432726176359927518477835003598427193743898795069419475722752833044624690833399 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c305 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩,⟨419,2,true⟩] 19483 :=
  certifyBlock [] 36 31720880536090368906964947301848315260156065189451388300152923307126621950148970524 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c306 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩] 821 :=
  certifyBlock [] 280 146422950256981375694003299813332825635434405856533905822381481465135456657691627260597977291289937396403498743192437516401562393509258378601651558646425267179565303398491178738272727703667142112119369540501656401286268215438930690900037016144621345004107522263847466827788814288115133383191103748415662287010254867693263931838457569084471381971003148046705695999292522063831067336324484471907323229638231484908430980312831261992081041566806008733578775698482451140809960231324270499950559615926713112968821839041922957308187532096114701174060755805542064654113848115341225261227965078464090744805690646490992137765366485257848656410550788321699173390606419843936167294864936599403618319178657664132874197339896344121584738794984902648553233876446241264 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c307 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩] 673 :=
  certifyBlock [ev c306] 273 16338931003008104826582699619306631305139628910155978199704169435330121740470954341711537116000613542121849485671012944753376131942365472299665713039837809621813659438411433563402573362091077166757142549338970091202957667881917075045279590733927063035797527740448056627995605587606832382640460087016641001201462493653420664318704621052338552203341873904214450541129741371042279731170153041029127578286314396229882582496504799110417899985001266968564078110366250872308239816125543925322533560125319664710970459124230250463819190379187611701231849001417264736086153831585234284111565107382088068083065935449512744765085745405750073852407 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c308 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩] 571 :=
  certifyBlock [ev c307] 286 502069034554180988915059714942013238109230682536142409669056600109182737657510563740769427415058886274380549578035161784296536449381090339274639063946904484656022835869878048543437111502415611505994886436253871580096862239483620205315639919810133506879706933489933569185626721652973797796675383183706773629644876000148333490919770452941491122579409804501156703229500559844689251598170628003079759135351031614983923480338434828249830488889042908959042203284918481044768719259884645020996741112406846699405102092024067684423962994285443631854814829569954574234204641474654522849960443224506858036851157769310395637972788229539156025826994630389528386370743271927 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c309 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩] 487 :=
  certifyBlock [ev c308] 218 913764035438608864123897447412265089229053147631698367379599754528695931844320636664472822459963896270169702766146530855422915450846731416325953949674653052572718030225125335549766591919261024917471552930586137816172813621560754849700278351527269611952013743945602513123810781186644949850810457422946846513900237079288514877474439799897845772913499905309421757725328346196211981271741381612168366382950591008951592257752031098526797534770522229752928339352032295875473209946632625496083306050969044152460822794557116959970325398007 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c310 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩] 443 :=
  certifyBlock [ev c309] 186 5022398524255848838712780554325339799107787274821933932037942694921439408968649271328465726707219686872215997074324259163651430169082736713993888625480365817617224613090599887929700956210213856902281671675168083339070784143974947448178711262066421521193961588656385697096848041851669249398084220004170855108169207838682980592965194159325220268975923934550139327447690750431325984162969393094485506666946991572526706328768578039 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c311 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩] 431 :=
  certifyBlock [ev c310] 80 1735212812696193418531344223254146741225867877401017268456305022547554620348811144168223187555000908382327634784029995933511954030540169398121641510680118989000143096517151470437613294372225527 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c312 : Closed 5 [⟨47,6,false⟩,⟨73,6,false⟩,⟨419,2,false⟩] 421 :=
  certifyBlock [ev c305] 87 5864149791602369305781613670909435492546653880078959119355713472761799330317984961641632325279470207861146612692124712542666170287107446545588390821768778276845128981925377286686389296030567312064412428695580 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c313 : Closed 5 [⟨47,6,false⟩,⟨79,6,false⟩] 521 :=
  certifyBlock [] 277 23426738678662955373591108013135864081394884819279048475907081750340101964781226176718590819172443889927075647172338771884563653944560153426945956506828975474986227647006674263058778145047690329922446586926763958439263018694804032891647148220864342295337526398484050260860680703522960673472052747953771087982608932003396512353225396656060051880675687746918941154618182671228325171057754924942712770286371307984952554149940701359483551447967973344967323689276762526818067606493948841600984877711730424561338131007833809808318380654930311581929100929807160858733960240847746363598248746580036459962280498514290417809299443820961935061714275997062748092978900852762596218084276921058415807152624 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c314 : Closed 5 [⟨47,6,false⟩,⟨79,4,false⟩] 421 :=
  certifyBlock [ev c313] 267 1113253361546395777960747045988794962621014192065121431386791141095369812301893363531224383547425862481420880861975061575091579299195358732023545339950199081781983119221281304220722888785835014785241895404287117334411872057291911463452879586515644502143899768328372422599112266227579007189383889706756996854099763434504632657405751764810342752505478291716535472980887103011462402123433249371200055366741179240639887473924654850201776840602045909045809855238900727260860068357611550478233420231466487090658616310569099343847416990066914090576236321292526648184646027189664061083531973361156010553538478583 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c315 : Closed 5 [⟨47,6,false⟩,⟨79,4,false⟩] 359 :=
  certifyBlock [ev c314] 283 11552213474357445451126304085227415193622319280930477648200406381178754213648541737710142416089273111337342178249277954686586706288995740998431001049614818278724655190934059758328183989745619499874825891632613820424356689221211651404322036065903196851411732841608187591670456427225717619827849481717664870704916481832431060307768611641333885242206037155796200977842160524599582475368425623247008729793204718840835261202806752438515945251032176214076792625799919149446365551412729591727140223992502399604178762757322051000009253865191827757357090143129295879636756712187658347184631 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c316 : Closed 5 [⟨47,6,false⟩,⟨79,4,false⟩] 307 :=
  certifyBlock [ev c315] 200 2891332761289644569825518393377930321721273097505021318480148067585725339081984872325621919125682881039739727279598863567721099593256311680441911078363431098735999499500557690576553071829103405933293410322701572642975286143223258917475812607352891318811383564876326069963415829495569154834599937931997723023167933854922835106123132316738480319334517480507623768841912759019626698973066243900611896903869304814823511392534929579321749155812140919176939136362135147955021600017420430879823367887785263607 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c317 : Closed 5 [⟨47,6,false⟩,⟨83,4,true⟩] 463 :=
  certifyBlock [] 212 14755694474716237525879180033213903009705928914569495196046923567033771628864833433853133078753358960088004555457975170813573085433067160597677708312398006389584287082147312064820699982472976687523652797438064032693480165042451135162256268070952434068437276511425955905481363435618235138078039863607497800958842264659624713451643521729725016556535801360274381776541181599862442249601184959214346235498465365173124688818161790114600346314576118755243211641488876223800539610624155455968070622869559446520613596576116435754596626784 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c318 : Closed 5 [⟨47,6,false⟩,⟨83,4,false⟩] 439 :=
  certifyBlock [ev c317] 275 2848229014384789421169194392719227856001452120713844202536990782058646746187433197241227377496770249383885722562761155146832147857660861551025448724504768602747382406955661292692094495701103640466917412393707337417892571021632939419798344413258766036723876530475742049037140297383041276575405662769275546209894076955718243509245456298219949213231697379651328238699602421563078455411893491513835391088480868864978476712855358201661968807903593065620481554582330454050704637872631985891313460396011498540899956036390774231132589723982425209856016677808965366425232630441723527000451358690543414100246263647895541606034349976971424200623194726545602379234753096059287084950810976 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c319 : Closed 5 [⟨47,6,false⟩,⟨83,4,false⟩] 347 :=
  certifyBlock [ev c318] 275 48214432896019169478053937715161952066199233225662629908493138375352779931505078231061627202946706358724968120569702871348585649925325661256953283092595582195962633270156502610385673785463369078169435299274137297680559258455873099133090117994253791131457977124897583667792232632720788982263032162182234539982578368604740391822230335624896462343779877277493612168253904720632924765680440995842400627862173658667216296103846132370757501917005862477083711551057038642872446313731549426560623385389293402929589359963897139909406642721510378669871194681325340143871221704549480922746202300800484812164393938944503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c320 : Closed 5 [⟨47,6,false⟩,⟨83,4,false⟩] 277 :=
  certifyBlock [ev c319] 252 2424391500375502611640870835678291740395640544007551789320071461177126222893921595838874148306084421200262067845979670011078789849147060265090669542338917858762372235796510966932720267969761377980691909072628484860659129864072918518168922226855451487372941882488187758113554039677314337501924911738434935115738463102059431231082046902749476697496739725261005344488338594588248733226559925360322537182526902478990182819078757313334248906870422273662647432811354043913548275931843046180515456404445332937261403955480378287795855516017437589629632920117283211429175067127 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c321 : Closed 5 [⟨47,6,false⟩,⟨83,4,false⟩] 257 :=
  certifyBlock [ev c320] 260 61598267770064317007506962581080506950789004481996282233675409332624397890400892163889225340729951725399563826827059904522157002688270202015373190375169934333729286103444810631247884633668394929048283815548162329503889351362849641806327015304655906171174074776118867770462267738602502655193669071588153899532545940229346010461279473096471890925037218730711542237955413261494564730496021922343841352896828708121919494590275244438242268446355691340944675962144288365052343804198441282883209618858870641260855237770812512517555125045280530393898670460030352775460067443191 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c322 : Closed 5 [⟨47,6,false⟩,⟨89,4,false⟩] 359 :=
  certifyBlock [] 273 42287932706015484996850025790392667336990626634030162277312672430308209095133793348826980909749351556334141848170679491118811298517569685160558528276763691168621891258321574217774899361683543539041283123102205140624998192821963980711134321810931755826318095875515601295325305158296676357869580832209361908941155232486918812958569722938972092194064874894534296896445934470245469308912377311816870273287911813583915653216897562606482211008529527268489148936061707887550737038501203965751787662850839435871633855150497791813066864504026362399646763909876987271211481643546338679712070890940557204041684728649588402982227962652372398912363242108976588998773490160 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c323 : Closed 5 [⟨47,6,false⟩,⟨89,4,false⟩] 251 :=
  certifyBlock [ev c322] 284 231098351421339068215535657369635962561387013223636832844494202931715912713993071598105840718340391273497629858836774028909839562858129521017327770852042390975033868066481132860180446303845233614460900667400195321902869571292665605439732866977470815701928370086800181063366621229662970488563414490234164514409026667098511480362286841192446450433263483297049635637071616672315345313877653398047803584463360187302016964882557864546087184769013015598262453909859136620000214251988099035228235704617636376344829794456534964491226088596660720158508028372648609565366660765500702028743313632360111546610520093877370875962359903500477828125852098989719257591 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c324 : Closed 5 [⟨47,6,false⟩,⟨97,4,false⟩] 257 :=
  certifyBlock [] 283 8990920399821502405276611116994808169128208490047655050224668280638178534493546251533552183027614833502853859584549989244862867351055466315527342769194703127114464052344268263187861112446404237799527161670767901587910459155389569253209696750872828736790857625865968705195249347063579014116057938772475251157243219719685627029991980930704300051252696563168063584011163918517154117048111787101214966556513031062339440603898150573124725465361245040449424454513722778752640736643978406789412861722148009130819235657815829617773254586641211655254968756771851997108667035340736801896545069974911955609195597552856913891830184636490031422809006867325508002092274576184221178209137376 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c325 : Closed 5 [⟨47,4,false⟩,⟨97,4,false⟩] 191 :=
  certifyBlock [ev c324] 262 1320881846741353035062718719875921629671045042464383881030293602624267093725184206067982640527235665641921007230509499964566890650238957394294565261474480669302647793386003324289813296138104567623750445270490238150349913900308569925474722303230265412164053035614202894643929772411440554357647063334675798937521975949409897292008980819365678892062852140074684579742172352533162054365047221637508203498884673676706346701084758629654975705361674175967434858080699080796210756321569605655425857502822563895714149027981272310248882679853985745449799562398422581732613840551807266639147212984854755115511 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c326 : Closed 5 [⟨47,4,false⟩,⟨97,4,false⟩,⟨173,2,false⟩] 179 :=
  certifyBlock [] 62 233640815780985626280306557703242452051002628772395998800796999576193714936442010322829899779553715032874664449424622147867000265840668 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c327 : Closed 5 [⟨47,6,false⟩,⟨101,4,false⟩] 227 :=
  certifyBlock [] 284 45756589930318033656887026652734515196652392164342078334429353156583111489307085563292097993557556003300976539224604842312504739635343772658992302969178543139077052539835033241606800767515124481723922150115096650220693370874358469692481952058725348852452297759838451748376053360055698685529216617845649173032637346796346948557292430165536688261167139503955439153765050247615546999953262136232877466592821781007016093690860003055731336422924097342449165124621329049725894315227782776886520757638615235120805028307280842116521699247008113578466988982560945457221958514728063680240797926412342180418380142389218975331207508951201948686893905066707482874918043778861333357001059835226266165744 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c328 : Closed 5 [⟨47,4,false⟩,⟨101,4,false⟩] 167 :=
  certifyBlock [ev c327] 262 620303132915902440396048872945350583506641945372304167958034162676585789272886781647786121071400186147343719653090918366630855694592563470120905950714116452934202242404276935144190011348608734628174965715411033056100604622614613492845289624079399308345086978623984512965293306933034433007413907019895567144103139252063188492253314195441412348865058934048002783350954660701748000012683468288896805204775418763722215995876808675209290775536262058549807416457646876608881560164333878519936918132594702566895242187864829224801442531723286626439702718513993375902203087693594874606471680620941189284343 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c329 : Closed 5 [⟨47,6,false⟩,⟨103,4,false⟩] 229 :=
  certifyBlock [] 264 119989842748762734884475083918032740625671207903432307900192258675723401049874648795768573544365272129412713275213798718733454517167678533114995159101202932607578824533409235240989305678538742813725382564571727499602581992708003644829617213769193216444015785973959861354739868865275709630693021685735858100762942901924969140919976793719022828577178127838255026733671233042059797428871269661613983748712221885095185860846451266318061027002124167078324173236320409282983287224371897015226651382683005938236194765388446012333655862661565121063608212746459883500219093365915145295734537934610179425164677873693797358696843600240 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c330 : Closed 5 [⟨47,4,false⟩,⟨103,4,false⟩] 163 :=
  certifyBlock [ev c329] 288 4750987237731616176454664964225258371735617124333601463134017656657349069480166081721838759788188656211291065983041521820558786980831846001635772833063453053909941137328459379207189888386793518377468620650323060042809568290359636973072658117634978068373923481580080483177716779357924930446550234789050887368719874507328362231888767183861235212158370841176288166967211056605553598349284674508065530743615176332538194553268006967140946727605924779098127705045939249299926800174992965902864242590294608235863787981876278670766610238437222193872739015935880849886918281741788766236756154817275881216865083970507431512275359830089535937431129230775421207031 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c331 : Closed 5 [⟨47,4,false⟩,⟨107,4,false⟩] 199 :=
  certifyBlock [] 287 2129183196356794729163919706731819109116632324611400733863032183354344263223245194135944135097702500561317760562390610580835276566525621517818718046139935068117874904128166636335657512019044845366794342070730783192826681803792191265416743179923338948255961159660445976374576825238246370585721346826502767305637433015705732589145765043263997964271977967274973997795347974918046470630553321609688373783642168534626047288464537492254873493615846947390283945560784532700111212056651527508815084941876019017633185858278141909394800437108524447792782850907082088742467587846760039145001881836904275179796895080799931248774563489295846227362600748217418211177846079144304 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c332 : Closed 5 [⟨47,4,false⟩,⟨107,4,false⟩] 151 :=
  certifyBlock [ev c331] 270 1219861450851995364239520866995589935118621342943705208657337663167604711554736893835852223331570141570867081661298773181666285827743836890484456886367840055678908970208062616757811490245962735902637036243289341139700283291467106598437912677741218916526758284899617915459673262025879153675948575517687166775724539448463777316319042457173025918450015299522224143449193734362732028513619004591960590476632706324489679408066332121111673915323816940891226598287592524211243701840830024341120871177917941227077107098568630936334392380755248054416729954769743983753319847228856692105379307127244299928055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c333 : Closed 5 [⟨47,4,false⟩,⟨109,4,false⟩] 199 :=
  certifyBlock [] 274 107800800990307269369310308673983982031148372163169772095462982689449412583830031368165174937715037388874685069921028388509530065278648321872991795689111353574030545992204052720255643453364823381125963584659504831110088583292240124997046948801553876949186904281550950191085070455478846460030738910886571497051845162397948344737926887602326262798687529016819895882629117708079407575888302730385263455667151545514335021142120201686003496734090240899891982670536860380508142128412118843948353620977547819080162812994862639905139336747663620415139251807333152125060988077493423714484674706420178563086093500344609896635863176089687206130272 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c334 : Closed 5 [⟨47,4,false⟩,⟨109,4,false⟩] 149 :=
  certifyBlock [ev c333] 290 61775071405320514522837970043413189768489411094639726515836905989753136453196923248398783431829477034078206908409044628188811614165643314296907054753099812806559524494765475367066835451249017276074993142807430102447659493743953335185954473667805230656020060932263730019171030821573887548141055462398339943264156878565828996671179512532576931731307245384762426104221860898418432379890715728912563148637453263500276347493718881819380696752513889863253861672646177329010656250633464838280026233156590758509860828191724595832689232003245113893877854396192398407341057278424905202306201488861996513953233974827755351930180531643712285360727787032510967 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c335 : Closed 5 [⟨47,8,false⟩,⟨113,4,true⟩,⟨137,6,false⟩] 89797 :=
  certifyBlock [] 2 15077404 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c336 : Closed 5 [⟨47,8,false⟩,⟨113,4,true⟩,⟨137,6,false⟩] 73597 :=
  certifyBlock [ev c335] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c337 : Closed 5 [⟨47,8,false⟩,⟨113,6,false⟩,⟨137,6,false⟩] 84889 :=
  certifyBlock [] 3 69578591150108 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c338 : Closed 5 [⟨47,8,false⟩,⟨113,6,false⟩,⟨137,6,false⟩] 68689 :=
  certifyBlock [ev c337] 2 33973920247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c339 : Closed 5 [⟨47,6,false⟩,⟨113,4,true⟩,⟨137,4,false⟩] 52259 :=
  certifyBlock [ev c336] 60 888146872256535812195275457313144711168103634812563868146310505613152012442491511987586573743810285646125897971974120163746417356308913808531959 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c340 : Closed 5 [⟨47,4,false⟩,⟨113,4,false⟩] 191 :=
  certifyBlock [] 284 277629461076749933015472172319948906513060088557687560521909339490039804645955741978833249041682588911738864197857763944641246808139926761199924568810399978055952619296505382210403722288314410603253387668436808002959234663897930520306950036026250160116602962011731696839313676125933203620385877848345937135380191116104556336388349166991411385239869430921852841245060842175994908555358746557969685684687973486329836914943017918975001178933880460492469650645702088962349577123368042258594065322311737967920264625115652433208933762329052290561733141330025608048053320367629749337461601821235951366737656507829570540875731576237521121461033225173798269910037807600 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c341 : Closed 5 [⟨47,4,false⟩,⟨113,4,false⟩] 139 :=
  certifyBlock [ev c340] 267 9438714605709503708876389368707478901653771394791794672661783380987109279897402749148253750789015958952179740119701524184288225322455679832866697169353082632635828062681654881056850041020845371014418390390831669151002326337095924200145706793928736939145736473575425064385765596076264871861720770429317684885713401374368868816783005727203040332142438560681659230932596971784631411039227360973217916171603056287995909226898458785967940016449476455106992244422770994579586449266541427077209616138202023842801996611766056751881682609297936948720050183509139517219512350840127658135446852859214771206997974919200080375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c342 : Closed 5 [⟨47,4,false⟩,⟨127,4,false⟩] 167 :=
  certifyBlock [] 286 4263016748722879418911615322508946515407262321702222658121656875132967973598871306499353851725814395129429948430438062642403535645789953606621082452700932219258093611910852296927089805178932947315757661818390861672448775898213622040725090779200881369693154960077110406976530219286474203270585195613247429804881007475214660488311932032005937594248313246434657397584825566831717055502918712042936344503401941357325147933275711140223032023891985027176321702881203344887371363332750076152644895914228547481418275569500165630144971169078710290593747914837473795075677958389051812496465225977018104897506979782599235157768251106395763645816651609487081436795314849582911480432 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c343 : Closed 5 [⟨47,4,false⟩,⟨131,2,true⟩] 157 :=
  certifyBlock [] 286 865680662918931676551516278042872686397968619725673104140180575295917831417727623337861033924804608012905332060702046751483548974214733023774377739362532526864889936874061128155329545873617969176026131801555893099135332564530641489556383162486439640343710147043261964457677938997996179255944092845254423838042271100765766076835227262093338194748836898526318371383857472615065004979591162612413302964345272555416101224207735461882651566063621626297687656661395340603679774387838488300547911323338622538923720251554784158807473996849867965614449065472687785356876124269142371019273775953328922048335367229793309031376780748183030678828299108720 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c344 : Closed 5 [⟨47,4,false⟩,⟨131,4,false⟩] 151 :=
  certifyBlock [] 279 108209933748248377002264851449352917881815250704586870780765465375202550038611716173821576930938919113037299524321316321077614074297795180334548582375346077252976526835068331714135297582494484003044903870693972965749315916199787501353447469598963390435945015941323468315277547203887199886907465206678743511517841611829517846925594276363314430979949086157747136996263514404800835410711759180841364233312563844697009880234618171786795025167618622498311053218968791553244487439326549096007767585239016602936505704120260524484511482977200192713703476487966349131162495338262787689574969580993380112464405654124046485202044888083629339496474001776 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c345 : Closed 5 [⟨47,4,false⟩,⟨137,4,false⟩] 149 :=
  certifyBlock [] 287 16983391226566841238836573041779139785343760208868812026812894231142656696153518974122010938153982149579323383108837763369487223963739476859786214496861891630963626220187579760121573402020765921359997324307273286480377401664411009815530759022564662153832362945911547394045879207205231931574541272968629234682094934746364301141040619007532458055033627653624717888431326748642412287146853390065500244107092692378249083969442641316191138603172388771348381869141824783643988506506468648969088159656778795486424995624394058118079486915233456331092527220075942286443028700897999147534471639582760067623260326965848192570297253168228172082088187484976916213516124656 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c346 : Closed 5 [⟨47,4,false⟩,⟨139,4,false⟩] 151 :=
  certifyBlock [] 278 409938688234555088714657719809054933861142832494432976136657177095536721367518633635022990189529858001920191996885200267659855315957888431446582833149409888615876629111500293259582905719920063684725002740755173661418056909954088903159576602944867935497012269798899185790660167379705239051400541938733663859396773417216736445139380231748670491137869703247866770960785412985184553039281114758989254380144847513043015707965836351381157044560656521236580807450609751990975232800471143350778437186905215312740730161089560416198884016392299814934448540149138134344861593253505830517602951452294645064212549108240389901942535957360756879712 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c347 : Closed 5 [⟨47,4,false⟩] 197 :=
  certifyBlock [] 242 13179900209572826039850003366392407860147781199928802836331574860062628859784908453012593407305739780967227461549868814203572257955153520767783120032150970717660071688521592670691184841350263159694712671701884970809399995650069434458814718043562114654864582493943709005588185391912210606992796814185530294839263285102355797541861484599202065639772617373747080151949141052350407592838368484752792351108207967065953412686592939750784287584898620179040 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c348 : Closed 5 [⟨47,4,false⟩] 181 :=
  certifyBlock [ev c347] 191 1872489892119421506773915831637458988068224167895659116964091063221319771026472929903907826171600690535501063403158576570748695780229996270517951106629956687800662823701397159283565631817731817417091289836774912185287533507489579327587205171345976481955909314876076886205015042630971866659124936500749028833573442156271305465826687838517326459531411926619192254830057265900087134480065365251413898642680840695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c349 : Closed 5 [⟨47,4,false⟩,⟨167,2,false⟩] 173 :=
  certifyBlock [] 251 3521870772257489744012590289990452957004920311647379491454143584753862523567324142651889084980542901582896673674269433598497945998449085455159867088609245118444646164009310515117837193711037800612752987464301920544939989582825047858443570848208442069944999061107978266148334654607146212536940210328438747343735684337144833472997838958132848216153669573521001205003655217656886247356768060038473128215354868878364652893365502645177665794384343763994477185213832671473344056599028453489800758236185382713493850692352527145601024666494709780675746835855424243417712 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c350 : Closed 5 [⟨47,4,false⟩] 167 :=
  certifyBlock [ev c349,ev c348] 220 871218737201585700726129710018216785456201017782691074593435098347306879627817459919897908724498951781019547981241454120675961149535787231454692206807300431619081285613089654914530074528307922371491908953138692908223300062826852583439431865000000602009540039035287159222335688858641747446517036536984810177540612481357059794187067852143273865307448758556003505494121270484206389880538773083239511557685100064808879308184717373657669891512312431613230941097131803280375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c351 : Closed 5 [⟨47,4,false⟩,⟨157,4,false⟩] 163 :=
  certifyBlock [] 201 961597704627365543988354321054818163700738956054779527285134325411919264816822679845223617095133138333640382737671597654484684653888118890220938748485880433024961148451936573333104256867500245846510491395945090257151680091849684218842995498617689541760593594264244643808932216802568857690187651410650037784029866532439149251890598945656526531544385900571290191576489820064948441340751210126533432680572330188995545632101695433967241067434068819993072 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c352 : Closed 5 [⟨47,4,false⟩,⟨151,4,false⟩] 157 :=
  certifyBlock [] 240 1466234709437600828601900289229505001359677620886348486885446942466941927916949008260878235999326183665638114866923908758830470831097086632597082659654282659554389364424155508008304044585466791621537491698909468261828337141779131600823454009168482443605132127738267690632642546132405191513306906458670410257303311729505310345166142328829763004510479940300667316950052932103063345476680711093338684373532383362474057804234839110674920564697574193560444001917395374831933907569805537168731633788592874811662408864855060207147948467446128 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c353 : Closed 5 [⟨47,4,false⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 229 327443706819341737838252991042484111192194687017452576295156371181562971542236494817159445284679395471067510543465616713872709729909425703036941077931086060518299936258390650588271057390222381328411942576993149317147107034151475950750206688306502116530476452190156655975767253174215163492607359326892044010456865136452341316601334795398348631123158910531038852673636861130707355486258659525121416671815276702105499555358804403134232206850198450656239051529912925497192386586731131231938254665844728599463287872085455072 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c354 : Closed 5 [⟨47,4,false⟩] 137 :=
  certifyBlock [ev c345,ev c346,ev c353,ev c352,ev c351,ev c350] 243 7719378446624676233414236114432397664714519907827567914657357118071146339922652326024430943768286963292698362899978169831051728273898366748987838440640682709717697336703869314770037551662275502904752862138241362004487081457330598200069548052574925027188452473033791752476896616530956487531955423692187900587338261428562226218805603499771691616735549734213149313497290775062911414476173334697818786203784248572142686787618390072881458083196962236371341198644904575961519756474937218048681266672432913234221793838889164050891650159186471659917544439 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c355 : Closed 5 [⟨47,4,false⟩] 127 :=
  certifyBlock [ev c342,ev c343,ev c344,ev c354] 275 237506896967427597309735873135541640057557241124609983483670284448476857172595207398083013653766097233329180869552521363746742629539362315874669768862267018698502318555645793046268176004226122748060464090853118250839956968905033218736315175085663492200000220671302743455021472939470381275897647026910938469241886782484200172025150675804200616622006431968363124336959739732749949305650221692138792221177333590804919631234861128933880239676459554649365261322455857949038134087269346992408719725222936299453910903370364424707223658047013899947482355821987221452040468802219474111099787554085814027925985428138949245619070967 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c356 : Closed 5 [⟨47,4,false⟩] 107 :=
  certifyBlock [ev c332,ev c334,ev c339,ev c338,ev c341,ev c355] 122 7681220488540727881086936021452018246556317842958717261276658937212895632795995886991313802558818831200817055544988363340828664859660960462179247835186080312295483016584918936968853160943408393963441903623180138835480999018758824226082428326986346355234172986587038158338085875631959765347319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c357 : Closed 5 [⟨47,4,false⟩] 97 :=
  certifyBlock [ev c326,ev c325,ev c328,ev c330,ev c356] 177 43502837947071022690906132274169790611689512654478655392545469196191006417757104504989306823022824035188867741092091731732634761546333253348927729266095777846238577387697572505656483983441812371342114538853219467819679804734722946960169178039676103430993521957237094986913681502171992874153823758689754415115759610302134276140201890049971749145496122447628319487172984054960815292826403257037673340361173495 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c358 : Closed 5 [⟨47,4,false⟩] 89 :=
  certifyBlock [ev c323,ev c357] 259 778416405057988097392120619259975255531768422398759971187735374949638820999434752034357835156114890813633558076703503119637064789788289474035430447104715864370997811327637066714143027219220651907535679300181573348181200737229910110478844981885011580029402861128401134562842746564886224392750335623093157129147928568023789888120563627069911244173731233549645381054065743952346393588384052055280753991894212239211420483358450964845552006364083093996537388552626172433391678490618094248329370816800776280157784216170222015559726774230617260373838087907848196593317984187972571887758380819447 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c359 : Closed 5 [⟨47,4,false⟩] 79 :=
  certifyBlock [ev c316,ev c321,ev c358] 170 4685761428119414029763364640895694633810305258924473792354913011352542484938748082322035890750179288602145306276279471478871575790902400050156048253643933674435487433917481563391808834377167058738257517409850672583440372167670623859775721846720444483675882286506926749687462186292504029987802279438321054269926315961285768099823687449325245207878180191157074313329974322512230881355255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c360 : Closed 5 [⟨47,4,false⟩,⟨71,2,false⟩] 73 :=
  certifyBlock [ev c284,ev c283,ev c275,ev c282,ev c304] 60 1644122350906898064115554192409549802985036853035950424831651431216778487735831997961791509754639758806936664928467228018019809718204599560695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c361 : Closed 5 [⟨47,4,false⟩] 71 :=
  certifyBlock [ev c360,ev c312,ev c311,ev c359] 85 103022828222353358099689956175454860463587387731046423200678054252916528256918682851223298920713130448419597624364413936356519611059238614735659195660749252027334656844328053573085489143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c362 : Closed 5 [⟨47,4,false⟩,⟨67,4,false⟩] 71 :=
  certifyBlock [ev c267,ev c266,ev c265,ev c264,ev c263,ev c262,ev c261,ev c260] 54 6790410264975319697698056082859966191785837951010915979135431202855990467088347299252949968419253863129137151839703985754968055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨47,2,false⟩] 53 :=
  certifyBlock [ev c169,ev c168,ev c126,ev c119,ev c125,ev c167,ev c362,ev c361] 84 19621332349439889034330979172262432082709386637093779565288792288236041687400249049979709754223097709855211414429109423211589583610856219669622170647533721625738013897711515190647358156791 (by decide +kernel)

end FivePrimeCofactor47

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m odd card lb pd a b e n3 _ _ _ _ _ _ _ _ _ _ _ _ eq
  exact FivePrimeCofactor47.initial (p := 47) (len := 2) odd card (by norm_num)
    (by decide) pd lb a b (by
      intro q hq
      rcases hq with h | ⟨qp, gt, test⟩
      · exact h.symm ▸ n3
      · exact e q qp gt test) eq (by decide +kernel) FivePrimeCofactor47.checked
