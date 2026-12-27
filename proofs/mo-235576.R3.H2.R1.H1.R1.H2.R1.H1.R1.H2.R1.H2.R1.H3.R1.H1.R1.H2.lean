import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Five prime factors in the cofactor, least prime 67.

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
only on the exceptions. All computations are verified in the kernel.
-/




namespace FivePrimeCofactor67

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
private theorem pr31 : Nat.Prime 31 := by norm_num
private theorem pr43 : Nat.Prime 43 := by norm_num
private theorem pr79 : Nat.Prime 79 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr163 : Nat.Prime 163 := by norm_num
private theorem pr281 : Nat.Prime 281 := by norm_num
private theorem pr571 : Nat.Prime 571 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr727 : Nat.Prime 727 := by norm_num
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr1087 : Nat.Prime 1087 := by norm_num
private theorem pr2083 : Nat.Prime 2083 := by norm_num
private theorem pr3931 : Nat.Prime 3931 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr14071 : Nat.Prime 14071 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr142591 : Nat.Prime 142591 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr773 : Nat.Prime 773 := by norm_num
private theorem pr598303 : Nat.Prime 598303 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨773,pr773⟩] (by decide +kernel)
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr857 : Nat.Prime 857 := by norm_num
private theorem pr735307 : Nat.Prime 735307 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨857,pr857⟩] (by decide +kernel)
private theorem pr199 : Nat.Prime 199 := by norm_num
private theorem pr1193 : Nat.Prime 1193 := by norm_num
private theorem pr1424443 : Nat.Prime 1424443 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨199,pr199⟩,⟨1193,pr1193⟩] (by decide +kernel)
private theorem pr29 : Nat.Prime 29 := by norm_num
private theorem pr1217 : Nat.Prime 1217 := by norm_num
private theorem pr1482307 : Nat.Prime 1482307 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨29,pr29⟩,⟨1217,pr1217⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr4889 : Nat.Prime 4889 := by norm_num
private theorem pr23907211 : Nat.Prime 23907211 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨163,pr163⟩,⟨4889,pr4889⟩] (by decide +kernel)
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr28792661 : Nat.Prime 28792661 := certify 2 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨37,pr37⟩,⟨41,pr41⟩,⟨73,pr73⟩] (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 := by norm_num
private theorem pr39449441 : Nat.Prime 39449441 := certify 7 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨79,pr79⟩,⟨3121,pr3121⟩] (by decide +kernel)
private theorem pr127 : Nat.Prime 127 := by norm_num
private theorem pr1613 : Nat.Prime 1613 := by norm_num
private theorem pr262209281 : Nat.Prime 262209281 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨127,pr127⟩,⟨1613,pr1613⟩] (by decide +kernel)
private theorem pr137 : Nat.Prime 137 := by norm_num
private theorem pr223037 : Nat.Prime 223037 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨37,pr37⟩,⟨137,pr137⟩] (by decide +kernel)
private theorem pr17396887 : Nat.Prime 17396887 := certify 6 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨223037,pr223037⟩] (by decide +kernel)
private theorem pr15100497917 : Nat.Prime 15100497917 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨31,pr31⟩,⟨17396887,pr17396887⟩] (by decide +kernel)
private theorem pr751 : Nat.Prime 751 := by norm_num
private theorem pr1801 : Nat.Prime 1801 := by norm_num
private theorem pr153436090543 : Nat.Prime 153436090543 := certify 3 38 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨37,pr37⟩,⟨73,pr73⟩,⟨751,pr751⟩,⟨1801,pr1801⟩] (by decide +kernel)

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
   ⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨735307, forbid 20 pr735307 (by decide +kernel)⟩,
   ⟨598303, forbid 20 pr598303 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨30103, forbid 15 pr30103 (by decide +kernel)⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨262209281, forbid 28 pr262209281 (by decide +kernel)⟩,
   ⟨1424443, forbid 21 pr1424443 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨86143, forbid 17 pr86143 (by decide +kernel)⟩,
   ⟨991, forbid 10 pr991 (by decide +kernel)⟩,
   ⟨28792661, forbid 25 pr28792661 (by decide +kernel)⟩,
   ⟨153436090543, forbid 38 pr153436090543 (by decide +kernel)⟩,
   ⟨3, Or.inl rfl⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨14071, forbid 14 pr14071 (by decide +kernel)⟩,
   ⟨163, forbid 8 pr163 (by decide +kernel)⟩,
   ⟨571, forbid 10 pr571 (by decide +kernel)⟩,
   ⟨2083, forbid 12 pr2083 (by decide +kernel)⟩,
   ⟨151, forbid 8 pr151 (by decide +kernel)⟩,
   ⟨10303, forbid 14 pr10303 (by decide +kernel)⟩,
   ⟨39449441, forbid 26 pr39449441 (by decide +kernel)⟩,
   ⟨281, forbid 9 pr281 (by decide +kernel)⟩,
   ⟨15100497917, forbid 34 pr15100497917 (by decide +kernel)⟩,
   ⟨23907211, forbid 25 pr23907211 (by decide +kernel)⟩,
   ⟨10332211, forbid 24 pr10332211 (by decide +kernel)⟩,
   ⟨142591, forbid 18 pr142591 (by decide +kernel)⟩,
   ⟨727, forbid 10 pr727 (by decide +kernel)⟩,
   ⟨691, forbid 10 pr691 (by decide +kernel)⟩,
   ⟨1482307, forbid 21 pr1482307 (by decide +kernel)⟩,
   ⟨1087, forbid 11 pr1087 (by decide +kernel)⟩,
   ⟨8011, forbid 13 pr8011 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨3931, forbid 12 pr3931 (by decide +kernel)⟩]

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

private def small1699 : ℕ := 62985679983321652956443764719366655478637939079943414732870651875867200822745976779864601225006593903057082204136756680802671266480894804582028565906596383460794088546590641512023477035772237194139169213558100371920127450375480005903333724991079070380814800322402496130946262379157494710410741150796739353991
private theorem gcd1699 {p : ℕ} (hp : p.Prime) (lt : 1699 < p) : Nat.gcd p small1699 = 1 := by
  let s : List ℕ := [787, 797, 809, 811, 821, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 919, 929, 937, 947, 953, 971, 983, 991, 997, 1009, 1019, 1021, 1033, 1039, 1049, 1051, 1061, 1063, 1087, 1093, 1097, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1361, 1399, 1409, 1427, 1429, 1433, 1439, 1447, 1453, 1459, 1481, 1487, 1493, 1511, 1523, 1531, 1549, 1553, 1559, 1567, 1571, 1583, 1597, 1601, 1607, 1609, 1613, 1621, 1627, 1637, 1657, 1663, 1667, 1699]
  rw [show small1699 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small26263 : ℕ := 185170226999398718253957377262959542778871486834605230764369182764553469747327570210012377558707084458243032118613534570807193979377805349897674273751090435095602187504007883069172748757361759930842999202484019247268538393789876914353180973143495610517701734596021555672635555461332382242789240191
private theorem gcd26263 {p : ℕ} (hp : p.Prime) (lt : 26263 < p) : Nat.gcd p small26263 = 1 := by
  let s : List ℕ := [1723, 1733, 1741, 1759, 1783, 1823, 1831, 1847, 1867, 1877, 1907, 1913, 1979, 1997, 1999, 2003, 2053, 2063, 2081, 2099, 2129, 2161, 2179, 2213, 2239, 2293, 2333, 2341, 2347, 2377, 2381, 2417, 2423, 2467, 2503, 2531, 2539, 2543, 2591, 2647, 2671, 2689, 2699, 2713, 2777, 2917, 2969, 2999, 3019, 3109, 3187, 3319, 3361, 3571, 3697, 3797, 3847, 4003, 4013, 4027, 4201, 4211, 4219, 4261, 4289, 4447, 4457, 4591, 5003, 5399, 5479, 6287, 6337, 6857, 7411, 8623, 9491, 12541, 13469, 13697, 16141, 17207, 18121, 26263]
  rw [show small26263 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 26263 && (
    Nat.gcd p small1699 != 1 ||
    Nat.gcd p small26263 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 26263
  · simp [oddComposite, composite_false hp, gcd1699 hp (by omega), gcd26263 hp (by omega)]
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
private def oneImpossible (l m h b lo : ℕ) : Bool :=
  let d := 27*b-26*h
  let u := (27*b-1)/d
  let v := u - (u+1)%2
  decide (26*h < 27*b ∧ (v < lo ∨ 27*m*v*v < 26*l*(v*v+v+1)))

private def twoImpossible (l m h b p : ℕ) : Bool :=
  composite p ||
    oneImpossible (l*(p*p+p+1)) (m*p*p) (h*p) (b*(p-1)) (p+2) || oddComposite p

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
  obtain ⟨hd, hv⟩ : 26*h < 27*b ∧ (v < lo ∨ 27*m*v*v < 26*l*(v*v+v+1)) :=
    of_decide_eq_true check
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
  have le : q ≤ v := by unfold v; omega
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
  simp only [twoImpossible, composite_false hp, oddComposite_false hp, Bool.or_false, Bool.false_or] at check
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

private theorem last_two {rs : List Row} {lo skip k n : ℕ} (len : rs.length = 3)
    (odd : lo%2 = 1) (ok : blocks (twoImpossible (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den) k lo n = true)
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
    refine twoImpossible_sound mp bp pp qp qo (by omega) ?_ ?_
      (blocks_sound ok lb h (po.trans odd.symm))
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
        blocks (twoImpossible l.num l.den h.num h.den) k p n &&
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
  let a := v/8
  if v%4 = 0 then (v/4, .low :: s)
  else if v%4 = 1 then (v/32, .exp (v/4%8) x y :: s.tail.tail)
  else if v%4 = 2 then
    let n := if a%8 < 7 then a%8 else a/8%128
    let rest := if a%8 < 7 then a/8 else a/1024
    if v%8 = 2 then (rest, .raise n x :: s.tail)
    else (rest, .prime n x y :: s.tail.tail)
  else if v%8 = 3 then (a/4096, .ban (a%8) (a/8%512) :: s)
  else
    let n := a%64
    if n = 0 then (a/524288, .sweep 13 (a/64%8192) x :: s.tail)
    else if n < 60 then (a/64, .sweep 6 n x :: s.tail)
    else if n = 60 then (a/64, .single :: s)
    else if n = 61 then (a/64, .high :: s)
    else if n = 62 then (a/1024, .assume (a/64%16) :: s)
    else (a/512, .high :: s)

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
private theorem c0 : Closed 5 [⟨67,4,false⟩,⟨71,2,true⟩] 197 :=
  certifyBlock [] 223 52829859373642412862708437072079339836894854052188261374318405606878219113098410157407792260920241902214078439414054769569545916511375820027279851915688212935156526405466136435766702289359078481465639490942551985223587739956089827358238766642468171475284783733903256944447109581936853460576087856353171187281558228592557680241454540068617398042919332832899717194103304833693360389169903569340555778335421463696253725870968832655738803786724201840880 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨67,4,false⟩,⟨71,2,true⟩] 151 :=
  certifyBlock [ev c0] 214 5616589097807399624921974672754555288141516514115123083399301506876937101982079880631885946278443637689486252435182221943951546063011595953145253792653846709687867521615328731529373592438051788913699609516127531238097946634800216113101147395009141490638955249072802235364755569647308206433151427127683908505061643668576728996983858889381583561287205068812874663821175528872339789215153000100144355337099837713976062173391519568948273316343 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨67,4,false⟩,⟨71,2,true⟩] 131 :=
  certifyBlock [ev c1] 182 233251493542922649525585507285679847946086323401047171208951651433163681357847297209575515351028040931935638503221360072827905771791001393444251582212236632186743499429878947753626333968660066590543110110986777429389532910411157399284185832555688683912496983474251331808347619325703317151391279830161939326102580447220153169560312417580276678293352287929526281033464492931763475834962423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨67,4,false⟩,⟨71,4,false⟩] 197 :=
  certifyBlock [] 215 94151820919952282755720117904838037485375573703020208074519626514434068977522340944784398603930179259021079824086609708463985868187818138082402755829467089777944945925482402149056034148842403507490122302367034196559823829039309399198877278737165388540204059039178547934896288839903880135925737192737737065888637045268942284936919805952946428526268374348231426042717957656565582150675083261970439044436641280412821323686277382681909117296 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨67,4,false⟩,⟨71,4,false⟩] 173 :=
  certifyBlock [ev c3] 184 182982386263027076389403173364988885829056430001388224108746428887391549057087820552111868117819647023024005292405307112351662485239820333387056322934553690355560649033752063742980861998696949351255887115543614448260416325846316940747142528636142876182206523637913197110603586938033473648381156620638506941133061658503482227869072300278199169697759120032247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨67,4,false⟩,⟨71,4,false⟩] 137 :=
  certifyBlock [ev c4] 205 3312730445955690102762537449100044326905552641563468932477385430334122371689219820556534468176957920863670993222628814480597863608937224434482704655786145321936752357428799282558839262284845576191730472680988244093197952697782762232362798100118926190943178665267882703757865227745445711811433824976823732523082510960351709281620700398241770654326881300101015124686822932654576130137174758871765114592529010637262510258130697976240536060320889591529975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨67,4,false⟩,⟨71,4,false⟩] 127 :=
  certifyBlock [ev c5] 220 282011305155294414871480215381068214947887232508636439551723377419087716324586902948145640797434418557704988319692357405714830594331288094539708637915651746103146951174307628535924338381308567997559452544959470487620787810366900187008427899468646385509549304903128873621960525122600630649439115187732095987667314086121072511778530080662512928711974315736696731232756418704180752239229847974253194474647171084298057135977511427416373952297910942106490322185537565458935 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,4,true⟩] 85411 :=
  certifyBlock [] 27 55069114643468441069769985548973371944521745617170431281171411904563228 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,4,true⟩] 69761 :=
  certifyBlock [ev c7] 19 2204208557170075303461775090046182440916198941175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,4,true⟩] 53639 :=
  certifyBlock [ev c8] 79 8673550328564914538326375559674296814678964935417674130396194351533867228645061829467746844795403173342305662477389280011670910447578119589279343527855158438000529854403955503697164445510458252234504898929143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,4,true⟩] 50543 :=
  certifyBlock [ev c9] 207 694129606558500898503521694205883262726685444484311223371973399750567750216118844185980993646296672346894425825690568858304760468212601527919225298442216591200834792406084576683414850772781314915326035168351895551854160261905169271590691289094652102250813254982544645936099248899893243445206487905114585093239549747948588046223744639724435378212745223319077596621455792507342208339344341648468547385531538628216900162542205160649541083639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,4,true⟩] 49943 :=
  certifyBlock [ev c10] 223 1432347526763086787755346066462898080353005576959998207821640703939251497268959808507277818290064941367811909429013134395728830307334112389688236190140259682574937852210830253811679200125224440833616973333370732395957606127502293301366410240243674539146653043686838593371091536859682949168147791311497807106143216023516232181538627775148768379521759437601801887748858811934262476066792646219997763177821642607795429879 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,4,true⟩] 49667 :=
  certifyBlock [ev c11] 220 2579624463573705419610922083407327498519599368210599792344047911812743682613302303688160594329004861679169883728004910173519885031206204040396829027400463072159021819568051456231729174781723011987926015525419151517160335183809523021179718921649659001661618683184661090373119610548128577072353231033813344161280100404785991355678923929637480642439359729528631393125820043273235674505117633167962155470292432781815 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,6,false⟩] 83641 :=
  certifyBlock [] 39 1431124988431145850793225459585807714967994309842699647129251026697911765873621623353372 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,6,false⟩] 70309 :=
  certifyBlock [ev c13] 37 1880363837327926911328948549281231122446829786888010979085814875132809749728745195631351146013175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,6,false⟩] 54287 :=
  certifyBlock [ev c14] 84 12564908637949810669857167983110364047874761829141074822118638952792923353145516161966521808281957135061071075445744325740403502941710325657846322178514725785596323225925623643184677196444787191 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,6,false⟩] 51071 :=
  certifyBlock [ev c15] 197 8805974656319797168026734820455288224852901281825211952676531900136668163948999339502753610158671904391701463459997772012373366040656268860569758549576419335158013042866708604159051780508985024780460501540191993908978581870708245101318055564896928521127955254061865274391336390878120430704150902429190742039981437885773442410691223300233832863367973267023852692102483057951204414507052917722075585798198775514160975091387114512887 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,6,false⟩] 50147 :=
  certifyBlock [ev c16] 225 2539506017351461344663963892638136353124134654718042709775942435723346066068765133864767509181426134869681146546105507623167330933484414381028606124168096623152037382799148702337114056595157518306768209090076199305844154067445378001657279909636491369418846128766720487866184950868288375124050617709882390088288772383883084774753296483395058488559331607158892541042209194170874934133897364391075391723224260485150275865171263991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,6,false⟩] 49801 :=
  certifyBlock [ev c17] 220 38099933922533966717923180786898748033184833271268733947741314228645983059969593012405190719241359866747865025118216834252558334613070926418666685907135941853750871996382826134871727054063541107377869258056444300451695144040095600717920420247490333748277910055754966588990439620327393804853440031849717387708316778332793848829317147108879335180024247269693635047461073712764207363439914560811699879678961495941157389926903 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨67,6,false⟩,⟨73,6,false⟩,⟨113,6,false⟩] 49603 :=
  certifyBlock [ev c18] 215 27904788974158782061938243546862587591961996095027195222884578249233567117328432247281105744127654401461916311029972069424121449118538052311067749679318119273395437614701713958939511522469827634678832819195000115155144673485609040077873979931123235814230107103110652087204739560022373426819064937601096607953128936577934289994127460957122765612188571002519789485814457730679255174280485073953901830647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨67,4,false⟩,⟨73,4,false⟩] 193 :=
  certifyBlock [] 218 3937608129926187500262321576667826860519639391699877352273149987124562957964701399749045653927752594580176205946703449179456553699923028780440417529781516538302069172834433766978675211754667554032078722916515285930456524084664357994107912942772134458051323987149113674013237920244995627902967821843778927394402695795025790300240700914943859246490525019318128100258120504073067189905194169614679592919923266891342776193426380225472598316261185418608951664 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨67,4,false⟩,⟨73,4,false⟩] 163 :=
  certifyBlock [ev c20] 223 24706389394161789720146139753462303447764321251288822743525734222067746354816021774468185859312665987799551402065669646242005813867912913910685214914661941972650413226109171867144435888577050773871647101407200918311822031066772774624841413291028213656409781006943826733136936366447155163450839164022052913105487921327568893363432757370296877490413575043863655254798681765492877041254474193028015031071799420621640209498615 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨67,4,false⟩,⟨73,4,false⟩] 137 :=
  certifyBlock [ev c21] 162 3273702161122712545917850604369141739526662566138184101699013129264835143955154051647971113028644554129278291636330985078752712401561546555500539242365197171110839969893887148296003807995066314451058180044138209366967539995015788574590091779498205081944419531411776862951296187730154834262163396428649733811749724630492139189050367258166242852737352183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨67,4,false⟩,⟨73,4,false⟩,⟨113,2,false⟩] 127 :=
  certifyBlock [ev c12,ev c19] 148 400608109323641403502992610059202315951399909128767031978504292034544157394182972068895416400944680409530487995262567067397185202758253621565571783144977604904345887759582857065568852856429336309602883632900598421369829730741210222583735899781517072162487163246607698708492246869963415519587176177504945143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 136963 :=
  certifyBlock [] 24 1053408576458703172705188324590799495960570207472172731638215967099893788 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 128291 :=
  certifyBlock [ev c24] 25 140940592057960006124532783804845798000979707911716660659940574057681969655 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 115891 :=
  certifyBlock [ev c25] 17 6691383744135742381466142130326445246964215 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 100411 :=
  certifyBlock [ev c26] 55 1237385408846071106121011603605855291798268912284169791184601856203111134869141784809139337681202357471503203517181545425803486315294792355383307177240448524791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 84181 :=
  certifyBlock [ev c27] 183 76500392180374324768873096452272625940731767497179211533827010647219806917301932444327383212625274050531207014949566807475629027826090449983768147591221300808124284779057672053314365075959637496764557293967156875336464425478780861010971049714838813232534471395941977335032290456577725259233135917629529466066114633853851879854435217483546298030176129633640815200967477375935169614334446744937570493572154451270436677495156100995440445110819056558135475512952962813385898472026549275124215 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 80537 :=
  certifyBlock [ev c28] 194 8457143891568522040962218134148186123789657403830010051934644762949997276797899425854883015784484535018419418936660494988546878635675323887210832818853685198752137443653424407573849894403879564612805162685727818071596663321235991213006298738950549973096843502191731800056576712944492772039791257939780392763480842072730064135893063199354670554571274124968825371206583395358787701858655488259468061938456590126834582405595172548033887666679 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 78979 :=
  certifyBlock [ev c29] 223 1398999468165319113922613263933323319685635983147747652690243412830033647363629571391114747968770554281771916727596347308395921935728250176841428608174095395007050797347668393586939099316028267062308500497048529121852867043182103441808705029409049113673894916211831681996606213896411755902301054122113302432352760764772570373591633056649849425792340011991488083102653289086100547888451162353412889781644470826646375249715887489534997366525769362454490178039 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 78173 :=
  certifyBlock [ev c30] 225 295656705429956502270419864855180695721444774561633369042617816864232405831306932490093813255324783515122789887077834232711964984021282958413100710761429221209036677849222291528076292870107057313737138913706367131229751336433790932597377392943657035120421434874775882968439835100416185727427390318566512536777486120907229779904336240994814202277617897700445102432360564913713390560339659911939462290339061731616162295 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 77573 :=
  certifyBlock [ev c31] 224 20495618741726343609875916905574739931561428841677491562173268683507561685640664878200834429086222269885172365386400178530336413443781126046430733133046158374266762907586367599391839410178698043459286999706936678599498990983918937340743921875017970388669401651977884097375448374772377036298339990362581501147631742196750650687412731690793361624581007694261995667610873543084327647743582225222442826662391 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 77201 :=
  certifyBlock [ev c32] 223 338414070709931548882200870177132975436917382805607516722750169628227958480267920472853784690472589100237491489854423673693266396529056090845032006053379136448141002612900197355184500396068815025167489880459644508671089417356747658976590794034994236063738056681567992039598476332978050497131107906785180894063931256148879215864626707487054105496411639927727301056635044898979149902242599548825802393661349021455039756103146078711 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 76829 :=
  certifyBlock [ev c33] 224 2254604880964464672453725403500774845540848689689589487279780943099822707412290990205210409697342691529126274290137822931889037654248241057071156071774762436101769933556206011656118379104789543866674440522020538889484534530541321950309974750001604739761585324439795667807036718914843040599722697666944266975099349564846244244022066399724720673181106668748937675557155856409075178273221538292585791991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 76597 :=
  certifyBlock [ev c34] 211 120513554280066039233101656963401461144243103048071368410974319596408300394328537441812546916900418058468675369939661813837788501963959999607265260275740257793702461263768852856278715840589369036927752602178609906765565572939809975533396287291723163177522497724281319007008273762013999243154769658636271734877732253553515098454427017028797905614180247429782612803232242919199085179602885992951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨67,6,false⟩,⟨79,6,false⟩,⟨101,6,false⟩] 76463 :=
  certifyBlock [ev c35] 213 1158176920614485646768370457000781488089661942314251680710796534805926980669950680261589960957728580323098524168229604879182234905535384970610940515733048281179752838462023030677563813845590755298463005364460946990402767449736497004102056237339541183062580082909843786279905394698815944160580621695793627119380228358043121232018543462448382641661341909811205258899616134891327285242686674106401828173560321122237729085741226756520789185899830768833129521635569492471 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨67,4,false⟩,⟨79,4,false⟩] 173 :=
  certifyBlock [] 199 132238390233665807968165602317809698920217205200140451516692087980841379503464944122700793161394990401807907431422803164971851801907701704182236404112038975955488944934630667347387110306347518337171449763896339826866010853433301915922622257838560445477438055361957279404118925773853050241673936473427282659792435326768361074105614594665474924386631501395136919437082249106157879903023191736918047231144800 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨67,4,false⟩,⟨79,4,false⟩] 137 :=
  certifyBlock [ev c37] 203 18538497707681942896544857361711817896699755326287823304895676207417304601054196506214036756791961049823665935722297950286353061835534763745794393389050499003615965099736894519794087682660598944399177785532982754211806597145123943552914369814846948699616243100407294344577332973435488317488953385445179475356220504096058449479129002876788067724633890150141732529531559941928687302530457854060588970827547127 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨67,4,false⟩,⟨79,4,false⟩] 109 :=
  certifyBlock [ev c38] 165 925678518383670719513439555794597771369958914995416885144250288248336074866716688791230972439721109821027473333326679214567509596002405743188061583623382992245112573577978435338861497054224336032348684203398734453458519402473306268055175766588168394486506784599211194930369490192203482720679582773595911878091767384047922528584111514545847751708144715399671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨67,4,false⟩,⟨79,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [] 144 118130228810741698962047111823754411608859073257240375722634314547702070725907890373321188581267411163734184026964056611533359558543022866832205929682984817177588374536799715848717893433236755007334004242558373054604311195518951136260863030624944283645024015429968028956756298074140 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨67,6,false⟩,⟨83,4,false⟩,⟨97,4,false⟩] 4813 :=
  certifyBlock [] 216 398698210602666631441750804328462337651108367328406039201538921395700477158449235615824797857931360745398395728974933210007909852026044172112300568815592469362390343771100459007182409173703605448361548056882300535082271928609611704324183932024730114455890814739847315691926302020490423823718207856419816648871816435973513359557407401816577477918503947374568446455917411421477152905350633982911907499691856030485636473581596 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨67,4,false⟩,⟨83,4,false⟩] 163 :=
  certifyBlock [] 218 2892850770818829453119313258642662441899549029937122196446768478857836695322370908877319502875660617104558455077078720809918703034990783076004516371551489268568036221315856226755898651956119132068252475224631998473196856528151618945910849335411881587346624308591472336099386554655577864543894046797130396710273630123441542890967187178223128203390918774449524309834864630751493508544613983351649244142994565592301936 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨67,4,false⟩,⟨83,4,false⟩] 109 :=
  certifyBlock [ev c42] 209 15754816785242347842288299495694160002461371837021628652424590695306514842517472480379898845443266970572529234564491260569737487421404818598625655067119599554619261456892682271248707576259286464268059023804874292448702112684281403488110451364700472427067533484388800310753048961015735930546344508334547499955232609209982386535751483760800713864774146902021104469982546636899723260538621448145150932187538695483620174820693585700929938797113283991304372727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨67,4,false⟩,⟨83,4,false⟩] 103 :=
  certifyBlock [ev c43] 136 15184796343429586129903835262277106415305322698491784719171510525747036036382928386310635804109489897592487704463633131869156999275813968742452723820799173282562020319054238978073055363302402588996557817829782946196887586572399351855421001588838257852123735892374407572849143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨67,4,false⟩,⟨83,4,false⟩,⟨97,4,false⟩] 101 :=
  certifyBlock [ev c41] 222 264697118668653412128474559171600724324044672287208641224481004148368752768829889357770472171690147665006281749432906823151151736089259386054341551869807853703309988834363681100390222767641501618324670771243915874408047952120899526100156177659714025881508288374803606656241082235090229083401539275246603114477557521555582586212525921746977980920153752908048252227715787736832477802542698352073754369095795931935998455 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨67,4,false⟩,⟨89,4,false⟩] 137 :=
  certifyBlock [] 209 190485652725697357556492703509176258221663114206421459657943391614119187467906536881460734925506051225252108115808990993310209356770742339816759393463601051155988897770786869861460473226594172731565394826973449261212832482129256030504652657740078504499752263521654833690161522857762298287462930370796864508045707574457723999844306766744073468220190946440228338877468922619656935807076663645380438415383623713929424209185461529395696 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨67,4,false⟩,⟨89,4,false⟩] 103 :=
  certifyBlock [ev c46] 205 642531102372691350222926142389984327719422954158092002547491875076262303220543804283344695942163690101066133464976827965835483788469485418012062458155354227287321856264418019660416852055153070453384408106798664762059128157976579067305914740178536061608944567499912987150360164572729117322072798504314890326299698383735800231617883634159925639892679733461659373043935281021160833576826597948382216695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨67,4,false⟩,⟨97,4,false⟩] 127 :=
  certifyBlock [] 209 19602847235017522052171785731314263964518940074339201466201857145032402203971214796310017087621107474278841031286523682410361104980989524077109961277893143020458283121691050565836866417378959578716570434533863656043448257552953174642227950235452401581282532662579854899898706397011177457747862275677508027738451880919580051014569533766060672279890351845534163063315577718630887988394402072621664 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨67,4,false⟩,⟨101,4,false⟩] 127 :=
  certifyBlock [] 220 15298830348858871019923244660080571338534838866129432700701298616883552790327780717385201041877166648824692063336134445630835736936853967623692265299614274010922897842346091130103021985846889980150919611071278090107066117297393689629256872796032337362967950764466390441424412858350114343161671754263126032218147435052634790789577745804623352619969298224313804602638082984434061266848145022927435969058178289788710544897863535716590873122976622080352 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨67,4,false⟩,⟨107,4,false⟩] 113 :=
  certifyBlock [] 225 712887302774793875873286760315864606359252908413079598057637331058544810313791271751703785028176846990264814979326708235327133380138186725054480824088409092546522241533651493798496023884328844177282617648642086070153983938212629526426873588344353583941714058247790235228649286863767354480152535958778184600924141401061524594364247765311099302430992205181997674472804105510011827747059224617572462397888701020642701536 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨67,4,false⟩] 137 :=
  certifyBlock [] 152 1478019659578661753889065669222404248865928280130533291869425469675647835023000663675466470065335111833811849064045707976620001944015571151454843217898290259042731874192045527020711719888946314739254821914908901009498699004952635064825808831990186336 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨67,4,false⟩] 127 :=
  certifyBlock [ev c51] 192 779776132555031746065314886343848716528863685047182616063717259847195838709495451618837324522102828493045426076696472727615584930406646727570916779033955349589508728763625212340891629169618975906770713323473859651034775679178752696063505188154199076802420457077317827620471761548945178797439713590485043175333878345747583752182039031 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨67,4,false⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [] 213 10177982970801289635819504627524595757580352665097740893559267919084858465652720386461309398054902821585209769990779902367066826179890751139153635538667712070010556612980588739927103506993659652054683228803876285005647959522472923316170975625039670851025851675022807695598574550305965740835697559810647412797841007487622323364135758023200121317899871473747160524700696160363448945683589296220374275834480 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨67,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [] 219 98535662297310068831722377218205521519235245796321869720296777118794381709147393473889880087313960921250647830586786617720668834665445166710263159581097719133387499133873438844783842217645069917846302914321202157723885312499133738162589784542744488135838908190135924178870326854982401013232868976286177249439152713888411892101665048062638693473626510529882979541324082005465615787099025465822063975400727037028244578789831630393487763557216480 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨67,4,false⟩] 101 :=
  certifyBlock [ev c49,ev c54,ev c50,ev c53,ev c52] 209 162480568563762712181167436172453284489692847053765718338359566602057616226291410365250503385829088981237833416116614074393020506776442742925353156912859215124132352084495279043158122703904238023551680901866588921381260347393967944480349426034127090332135145286443783893458120271349719598668916978936150423737337929732371022864796552314605317451892479837563291632938416834159547689863567275251113711335143134084205047 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨67,4,false⟩] 89 :=
  certifyBlock [ev c47,ev c48,ev c55] 180 345119816579909426488437715864054575140994498561798133148143682443658687085305409277231255154359789480635097228584921883878528086346048779434568818845758405703946957389946546900551717996004044292729565928376683286051452249568197957717270856675735435580314337502122000998578785717728926113486293544519101523430792174411510264115532352373851595907425051920566830954997419373838167278682683336422254071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨67,4,false⟩,⟨79,4,false⟩] 83 :=
  certifyBlock [ev c36,ev c40,ev c39] 224 14762307436908901182131499035108989566338510301890670897748579793637029180910407326038902509220848691702621183077287683713318608655967822994540948760192014422168376258418725540959536259172174655018820543815635233156117207517086981156639775983261071357225985968528236782828614005393769708821854845570325163970675806658240135767226631587764780482509451953575326786073026383890793700252764727954773226489305084866750894914824979419230055125228461955602355099427746179505750082283867511227334021243664199656623277559 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨67,4,false⟩,⟨73,4,false⟩] 79 :=
  certifyBlock [ev c23,ev c22] 149 1905081907232063573281832157548869568789692135485382912372824066126989549106878713643554871989485792887138213738494782490194531232089203152655793612880036631710336490231830856179981305527206597375956221798511066809259597691130968063232589797827768900894514606316546232141645613351391441667928885527543 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨67,4,false⟩] 71 :=
  certifyBlock [ev c2,ev c6,ev c58,ev c57,ev c45,ev c44,ev c56] 171 7513990893646053152525759975767278884081202100155064658281060328059325965402937258231647922712651902712207187605840860203559151395433077579468890857309902128578422172719735110975290447720441256297669841127553602920796693362318117793317561107405870931203825102169962351457895536753564635619566159797857678241126553378027669945462526896444860537209965569109583384735223 (by decide +kernel)

end FivePrimeCofactor67

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro m odd card lb pd a b e n3 _ _ _ _ _ _ _ _ _ _ _ _ eq
  exact FivePrimeCofactor67.initial (p := 67) (len := 1) odd card (by norm_num)
    (by decide) pd lb a b (by
      intro q hq
      rcases hq with h | ⟨qp, gt, test⟩
      · exact h.symm ▸ n3
      · exact e q qp gt test) eq (by decide +kernel) FivePrimeCofactor67.checked
