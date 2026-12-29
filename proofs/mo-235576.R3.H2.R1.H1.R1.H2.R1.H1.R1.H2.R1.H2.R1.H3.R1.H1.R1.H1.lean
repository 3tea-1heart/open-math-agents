import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Five prime factors in the cofactor, least prime 71.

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




namespace FivePrimeCofactor71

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
private theorem pr43 : Nat.Prime 43 := by norm_num
private theorem pr79 : Nat.Prime 79 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr211 : Nat.Prime 211 := by norm_num
private theorem pr281 : Nat.Prime 281 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr727 : Nat.Prime 727 := by norm_num
private theorem pr811 : Nat.Prime 811 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr5023 : Nat.Prime 5023 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr57787 : Nat.Prime 57787 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr113 : Nat.Prime 113 := by norm_num
private theorem pr677 : Nat.Prime 677 := by norm_num
private theorem pr459007 : Nat.Prime 459007 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨113,pr113⟩,⟨677,pr677⟩] (by decide +kernel)
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr701 : Nat.Prime 701 := by norm_num
private theorem pr492103 : Nat.Prime 492103 := certify 23 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨701,pr701⟩] (by decide +kernel)
private theorem pr197 : Nat.Prime 197 := by norm_num
private theorem pr1181 : Nat.Prime 1181 := by norm_num
private theorem pr1395943 : Nat.Prime 1395943 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨197,pr197⟩,⟨1181,pr1181⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr28792661 : Nat.Prime 28792661 := certify 2 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨37,pr37⟩,⟨41,pr41⟩,⟨73,pr73⟩] (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 := by norm_num
private theorem pr39449441 : Nat.Prime 39449441 := certify 7 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨79,pr79⟩,⟨3121,pr3121⟩] (by decide +kernel)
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
  [⟨28792661, forbid 25 pr28792661 (by decide +kernel)⟩,
   ⟨10332211, forbid 24 pr10332211 (by decide +kernel)⟩,
   ⟨153436090543, forbid 38 pr153436090543 (by decide +kernel)⟩,
   ⟨29, forbid 5 pr29 (by decide +kernel)⟩,
   ⟨3, Or.inl rfl⟩,
   ⟨211, forbid 8 pr211 (by decide +kernel)⟩,
   ⟨57787, forbid 16 pr57787 (by decide +kernel)⟩,
   ⟨991, forbid 10 pr991 (by decide +kernel)⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨30103, forbid 15 pr30103 (by decide +kernel)⟩,
   ⟨39449441, forbid 26 pr39449441 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨10303, forbid 14 pr10303 (by decide +kernel)⟩,
   ⟨811, forbid 10 pr811 (by decide +kernel)⟩,
   ⟨281, forbid 9 pr281 (by decide +kernel)⟩,
   ⟨5023, forbid 13 pr5023 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨492103, forbid 19 pr492103 (by decide +kernel)⟩,
   ⟨8011, forbid 13 pr8011 (by decide +kernel)⟩,
   ⟨691, forbid 10 pr691 (by decide +kernel)⟩,
   ⟨151, forbid 8 pr151 (by decide +kernel)⟩,
   ⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨1395943, forbid 21 pr1395943 (by decide +kernel)⟩,
   ⟨727, forbid 10 pr727 (by decide +kernel)⟩,
   ⟨459007, forbid 19 pr459007 (by decide +kernel)⟩,
   ⟨86143, forbid 17 pr86143 (by decide +kernel)⟩]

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

private def small2591 : ℕ := 7827300456539477189745292077485853696451416594273394737813230677880014466797841518020866355455980360810914466971914774068325461225872483930242330581770451989137026532569758046729229965529027413325255927930287237341878409306826006629176074047265329067153412554280876008593973763237531704731300072981329194834615441561
private theorem gcd2591 {p : ℕ} (hp : p.Prime) (lt : 2591 < p) : Nat.gcd p small2591 = 1 := by
  let s : List ℕ := [797, 809, 821, 823, 827, 829, 839, 857, 859, 877, 883, 907, 919, 929, 937, 941, 971, 977, 983, 997, 1013, 1019, 1039, 1049, 1051, 1063, 1069, 1087, 1097, 1103, 1109, 1123, 1151, 1153, 1171, 1181, 1193, 1201, 1213, 1217, 1229, 1259, 1279, 1291, 1297, 1319, 1361, 1409, 1427, 1433, 1471, 1483, 1499, 1531, 1543, 1549, 1553, 1567, 1579, 1607, 1619, 1627, 1663, 1699, 1709, 1741, 1747, 1759, 1801, 1823, 1873, 1951, 1987, 1999, 2017, 2069, 2083, 2113, 2129, 2131, 2137, 2179, 2221, 2243, 2269, 2273, 2293, 2309, 2311, 2351, 2357, 2371, 2399, 2441, 2477, 2503, 2521, 2531, 2557, 2591]
  rw [show small2591 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small22637 : ℕ := 297594732240180990192702959999673847353832644689924532358187916197923329535387651248068728853653895050793647091606647073534981117805768685220879595088885932616841171149869346848490865497926335047320594445489041048846598856756822629149932077
private theorem gcd22637 {p : ℕ} (hp : p.Prime) (lt : 22637 < p) : Nat.gcd p small22637 = 1 := by
  let s : List ℕ := [2609, 2671, 2693, 2699, 2777, 2797, 2833, 2851, 2879, 2903, 2927, 3001, 3079, 3121, 3167, 3203, 3221, 3253, 3257, 3407, 3413, 3461, 3469, 3499, 3517, 3527, 3529, 3557, 3607, 3733, 3739, 3931, 4093, 4139, 4219, 4327, 4339, 4597, 4637, 4721, 4813, 5051, 5101, 5261, 5527, 6131, 6659, 6949, 7121, 7187, 7411, 7547, 8167, 8171, 8807, 9041, 9319, 9883, 10903, 11551, 13121, 13151, 16073, 16649, 22637]
  rw [show small22637 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 22637 && (
    Nat.gcd p small2591 != 1 ||
    Nat.gcd p small22637 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 22637
  · simp [oddComposite, composite_false hp, gcd2591 hp (by omega), gcd22637 hp (by omega)]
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
private theorem c0 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 213669 :=
  certifyBlock [] 2 9015324 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 202669 :=
  certifyBlock [ev c0] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 187183 :=
  certifyBlock [ev c1] 6 82531289285082065461751 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 176183 :=
  certifyBlock [ev c2] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 165183 :=
  certifyBlock [ev c3] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 154181 :=
  certifyBlock [ev c4] 5 6842558806286839 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 138577 :=
  certifyBlock [ev c5] 9 143927246809484773459717317111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 122579 :=
  certifyBlock [ev c6] 6 2711003934041410929484279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 112291 :=
  certifyBlock [ev c7] 189 837908667959205637055493768340027203900556508128194315209563454066160826343358866168041924539318586086009045987669630310878389844554777374588998970971583164048711655677685614706536125616044503950471544392638173106260535284989854440325923720570036996199816618504956385368829352671471632405280244735628996323700310890689203773692850736555176835173868682307913178241866058229542418890443776116214726434378594562657735827583440583151086823179708562472431165432311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨71,2,true⟩,⟨73,8,false⟩,⟨103,6,false⟩] 111581 :=
  certifyBlock [ev c8] 224 92038793279162990179092511347183906619254720946064416241993743568479056345492781330967371602430643844201100941146040041624325643663963375004604681848263775231863688836685515895691260220879170749794301866167106978974470654353368908747028857956862440125739893870250189426245183507872941987103879912764999343380812292518957116101001308393988967277954800485463261736028230950703281639689483762236260701074149840499522330845144496896948237165047 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨71,2,true⟩,⟨73,4,false⟩] 173 :=
  certifyBlock [] 191 28994954705245893734645179166664122733955354964774221340362566974041493164761848956711003895521990838295025089305509914977885659404596928954759822016269807525633711614942643092640322778126342583410129621550439643631693783342819725863805839561515401737221620732817290578679492162374206160954380380302256815479358463909960044853370852470904113621212704706378194660589945053563920356655856 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨71,2,true⟩,⟨73,4,false⟩] 113 :=
  certifyBlock [ev c10] 214 27898988363456524236886166020782112290514251359923977156528847469010398692496831638190014535714487033989577755961464942032713469983042691893009478368688384675773836778073420652401186286465955024153871810113121786590798485036840866629326716456219706600696634041766647986128327385243783697223727909660182024867575459641393300055011597854804142172637138112307938902225886055319894860617482627553075932800209476945023713920400923864442937033327095 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨71,2,true⟩,⟨73,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [] 193 17969745280449154551600737799071634324601115974717299190123218337231962591074997196161844778987748178476015362431164599689739569231956002134759813808994177795435069254917515029486053322361825794155678672950502045575922347136213873704902219451821273921619201640099356291522135457060586507540470784049211589444170358565374175880210089027208576967165855112256976108475156059422685952707753758748 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨71,2,true⟩,⟨73,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev c9] 168 553243282858778458316183988837547204626747177647946101237701743451765312948519505810926378639937964922647260852663496329311908764113899978117282054051577379741763937185068208027822061090386173938747577402525530576174534606151387328522965579842378210676342500179308735234786024376356079742352036559303491374272259049095720869545623932602028243253087502839 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨71,2,true⟩,⟨79,4,false⟩] 163 :=
  certifyBlock [] 206 619635736927369866905537133961069227443941459215627485989673714947154661635091723691259964869171785579836344885672491464244043794819814068705186041647209894299643467157437055393377277846112755774808936363778762273660242149381038122315719484229693711052125407545955325541017599192772785177468259440276606369762096524893901449334892213674925080374117154142598598563810252855768359303490224624 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨71,2,true⟩,⟨79,4,false⟩] 107 :=
  certifyBlock [ev c14] 222 8980043173172684432227955280218641595930151534198021227282438329350141454004151511752183181262499122220877098461126699833362190139629062648395549096913183742399138558961318185067213212840377556359145645867838207754079513707888723044734815245535713040297258643380003139451593927197601440376638526181996391914704641408230405298427338735334174423435451740744388797354291225897456690149440193634289428813488466847926604200337841532260030968857180566639933529058225102747620076164973452296695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨71,2,true⟩,⟨79,4,false⟩,⟨97,4,false⟩] 101 :=
  certifyBlock [] 124 386160683907156621958052429087445880035358871522918463001910311758201001494406757804625303892742527749642687130599735199515890396090826357303802543270466978104310075253771080989781422989482127667408622575485105007099826525230015976015376042510987695177019040736 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨71,2,true⟩,⟨83,4,false⟩] 137 :=
  certifyBlock [] 218 6516263503055388574508607924049359927975895809983698896726099999931685482401434792524963932020740495556109508970552617525180124153114790557841010059804967117653286257737393818518117765178423309005710582573786361750287762373716353343166577681731487497333074388121039156823306525303768188594915306447855519776058162270071952477981214632801677311255831418346275848267522942385805582321436642067906774254516148311946454365507346922040633508208 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨71,2,true⟩,⟨83,4,false⟩,⟨89,2,false⟩] 97 :=
  certifyBlock [] 85 138670193473473531935271545256418217420773907357044031944241758716386592476870759584414355794667032842619556558448597425814669441235547902787747755835263433376852736326250872623923807506532360831619691261664847687520284 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨71,2,true⟩,⟨89,4,false⟩] 127 :=
  certifyBlock [] 214 51359873927900564978177015616314171108339936693952219117963141178787366124694107846320936627346365510167277449745698098100312395973770822423114892242767775194448850745502672825898396358327554333096728682946735304186453501428505544559915300528707906857064877297482074413534781132267802334748671968672387829523790713127538589255735411856145554272138424920239088702048839874414503589855993350034775513769616934422284502924999684704 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨71,2,true⟩,⟨97,4,false⟩] 113 :=
  certifyBlock [] 217 648414464179810434102452099892055711868562385324938974668361575709372792600847180118997637971054996522559233645281252181717541173926500060740190902049899565386978630956185668862426381817110844821862080228339299263547918752979327444757594547497495595925319044376332889239274306000176106027738649881483402124039473700937284507953067901330262519361908276719083444351074247289072248753846288226323706239107440 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨71,2,true⟩,⟨101,4,false⟩] 107 :=
  certifyBlock [] 225 21297281209420612916951094275125982215190361998295346020791785960029691870054246231030992312828506300420276033836961927864589030202291976288433282218685152489163503327274461918833333849255308089641687740550610969806733509072874201955278108168928834999791350556318037832830034522254371759071517281912635675298669993597120359916959667990683335023998658888664789588254257902285029841084314686137766877511749335825058103673200 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨71,2,true⟩] 127 :=
  certifyBlock [] 221 4144047805770403307015017354215633329109368882228409799661273612107640791177608175194653710951754047839457728581767167894503644825293895001750706168590842248783104621841562182490233014307825220201837441239444984429644512003180245422458896241207815668275949154338054563874967150209087519397531001281926167725050824579925473482612306865830000508874386784307247355076657504 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨71,2,true⟩,⟨109,4,false⟩] 113 :=
  certifyBlock [] 184 5925747405767470905739385340743794333250817123061032702241938638391791100673642605049216693053155403534323909577425967214943580131829283866340304533024640104143954749526082150727046969450108763236397078968843712639626214193311167667689962685400724653479868005928567718913089852273005446912501237496419260364508251261252301266381816304 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨71,2,true⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [] 158 608696950658892740628901395617608812931777370037361154630091782638074000982396262017926075550565747680310927280151253297864141358073040634474500678555095579001657095518121326697623507275296612050319588027732087889843631124769165841689624007775080770015003797825307550623261352119452106522335161729776 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨71,2,true⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [] 191 3569229237485089098532094790605404947804358432886537696120067060843990879679852178502478998361574594145821202575063713536540529264817164937466809453680338468736046712585679065204359091725696109149789897842166637539960726926415999999869666700419853395841881957119494088954304948231263736860160082130431768775668875697874360975352779675238612737347328455130914064664656966368 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨71,2,true⟩] 97 :=
  certifyBlock [ev c20,ev c21,ev c25,ev c24,ev c23,ev c22] 220 63285960442184319273290514002995408395405979647467341798713635122743103554552674033982206519193309502631308255555939248952384111672707310183552425986009793007240806365182162891861315945427020487529920511707556700922880152862206787856157527162293014917403635167467911204806860372212341127176750706876030414199983164046323343593815883284905865045743580440232907572771210173785328185071775303008509844929656069506546223336765198930228908072222726189355895799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨71,2,true⟩,⟨83,2,false⟩] 89 :=
  certifyBlock [ev c18,ev c17] 219 41945845902742439271161282686382924945567870195786754505500439841776494930136061976870053784472479092062467833533250761306438206334749596663710356670261999806134604311401807606100801636892792857590543406656685710383615113221409116088061732327321921507538070655685150180833255023748139287224602659546515796146438068576886829439527601656207087854126419883527947995245766213485801964265012542143014692228566473390046639120500524474985595951116420087 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨71,2,true⟩] 83 :=
  certifyBlock [ev c27,ev c19,ev c26] 122 6110549418627797403879629734132112084216154923838342208343873521694997784374971182126419619753657397852883068534451488152758554538356693875135113345414501013754414965422941432161449118596631763110639903751038284814470934296822326102038511200768132736967881242717831670628541943 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 313111 :=
  certifyBlock [] 6 450362016405860380 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 302111 :=
  certifyBlock [ev c29] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 291111 :=
  certifyBlock [ev c30] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 280111 :=
  certifyBlock [ev c31] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 269111 :=
  certifyBlock [ev c32] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 258111 :=
  certifyBlock [ev c33] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 247111 :=
  certifyBlock [ev c34] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 235921 :=
  certifyBlock [ev c35] 6 26809490174543716855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 222613 :=
  certifyBlock [ev c36] 9 13695193116610439160062455 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 207971 :=
  certifyBlock [ev c37] 13 32735210804349297399215440046436966903 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 192233 :=
  certifyBlock [ev c38] 13 15165549359200504974186534072074085917175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 176383 :=
  certifyBlock [ev c39] 47 244391542965634940523896893567450714749634492997857581483558759539777557934722973510862705086046151907053420604899815911653204091383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 165449 :=
  certifyBlock [ev c40] 172 7874314812295849774901309848392805428752242707234662272821982702287816833435740427601336481370513684746772421778176536080597393320491561707758832277078678404794999745272993194317007682463068534272718109708062479940139746528692637726216404948019494630161344255734666861378764645128845956326807623559467094608564404262025462092188304105803553599023840170473662934848473697171352925005849331013770327579432283933478189942575817464098731598897275383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 163637 :=
  certifyBlock [ev c41] 207 5050510513330159163245026379966147032922860846958097418384013155682938725824001913347095433925184479533098160668286375022764523228500944352682982748202031473211033608079378381871036082449535232859252690484110303858111896594465676743746945825709080739095938380930222253741401853275192436744677159164012168390697965744455808252262822617207256490976482615418015006813892604648934636935752965173897902932491365575728247124214407671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 162727 :=
  certifyBlock [ev c42] 223 439196450662147925255692253706752797150232063528422284279866030002342507239432390378006837209393708015809799223608189214580617437710170445965898373814274253075078397330425722763359757495232404097157198911761234295495194070820386447471286389519168974639554560257365880821845107779478670324205920369438769249940437359225935031531085976653914886130469357398913884175406398768112428990229438571244247122853253892488406590315816508260855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 161977 :=
  certifyBlock [ev c43] 224 171880982958137118616624426956680482895517818453018457423389122175036085808346489233732399509256189503819748230592518184431875640002712401326521467373400380693797372911882722636126603562882659927826907040034954468084406819510143206085257380347350357741902347939699930703062239898276675357663092229539475837187214053179041304366926613372751850371144357101612359825778913209737576681875415284261473425132321286540482400562813567580006318583 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨71,8,false⟩,⟨73,8,false⟩,⟨103,6,false⟩] 161531 :=
  certifyBlock [ev c44] 220 46144030675736149225314617818047238658492334427605598961307434931923290245687979600329124987800935944559607171151415923279795779020384588269037605246298969511885177863785071764731448913705712036517395501867137301172773109747867749272440085270989013753897137890340269903150276497513417343871785293758154814191177461682860632685964349005239442483087838169276743755504125298787827846571871599386984450137655256320348491578864293358753720099319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨71,4,false⟩,⟨73,4,false⟩,⟨107,4,false⟩] 2699 :=
  certifyBlock [] 222 274148132216570059466668157990771077199260278037213004965479433628842832650148098919459994346294602489331528483694896367742193687519281696525536802969139522827213005887131479826048658882974678369750144526334548087844670882952070761887236764092749825358280920075657112718532631937855840232513797165565063698918698191084699005334158055778560703324669795722999292872752261674589269309727196388516112873106602383030719409407825946363458370408546154255026505756 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨71,4,false⟩,⟨73,4,false⟩] 173 :=
  certifyBlock [] 225 22217167274728138232999878979864999160433196488834826420161813283386620507336931121471767316159613185778877432441746787461090107992464119939514565309393117525061168502780131852538734901042873140043738021068604286530505806076716544984491923209359409007507388537200270436862252675319772295635153811885440126344586956297876410368367768715194739030887998691638711117140983003677709118568146916985880851851407418883485085622837138765083146896112 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨71,4,false⟩,⟨73,4,false⟩] 137 :=
  certifyBlock [ev c47] 184 439388970070858324525585049288100110647004166082436123553351820358556729609708742750413067113982858175374055608006078378658746881360225726221168870469944557623262434922109105264970025439453183126882696492049237278767906406150929677407234197428417008787579567021034758251909315294650610933425597479795387468831004008720116025623564278898189260420840031055479287 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨71,4,false⟩,⟨73,4,false⟩] 113 :=
  certifyBlock [ev c48] 167 3659643300456749235117806081893292234005528063438741664543029641985059664521494320154216150653504665986514044126337657936962920489414596871584916455411011846771037708968928622422877002574963653427207829102624441361432024119819024244564804890245442874642806706430907049259005955123479701222992515093564239245550218507826215875874341721369514511941833632273105399 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨71,4,false⟩,⟨73,4,false⟩] 107 :=
  certifyBlock [ev c46,ev c49] 147 297149879687617620896585283058757613408620960487632707275774721002118710842280842808903388910052797409817092231252231820811985662122467595110600396244316084780286616463358590935012870505502415442223797889403387370237153209440491683748049862399200977372074705879968933652652600962173111180047746798901565535359036785655 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨71,4,false⟩,⟨79,4,false⟩] 149 :=
  certifyBlock [] 223 6545047108626526379785004275720183842815929444249846161203136557656231710426500310931512866469930813463585701603532158260837024915810423038142726571454687117183685651326727242975285824910580193473337353045244558908261393360465314363598568878251900978029625080840498973056734717587953683006905893229276770500572882772164024367992777558004680649521745588536043390229528544245906932391778371960559144990469363327106296160511218160085492369113584 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨71,4,false⟩,⟨79,4,false⟩] 103 :=
  certifyBlock [ev c51] 202 64140630978917223757310619485012118345036825373911748150520687235939973290484251144886690582181240749327249930335083836427398693301135672304537731218330113003480447223849207545881022893606418438305827326483774226754341735004679540609724657946344407877681553537451808714674051426670196447488886470650265273818675783295523836914749714636846684458740249556296052360867141864433708304574987245152688333662531317974194773548761097761211110470862027973378408951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨71,4,false⟩,⟨79,4,false⟩,⟨97,4,false⟩] 101 :=
  certifyBlock [] 179 45410026556996256406923519347614853615006939728435344132959761908098831911263942961897157322465560675070587642096655242169619347045595917514135041631926674043632737258457728045739052954920279240046115773514460843842219152359938367366485703444962742580345503122397945844248672656197944354913950849349938781031911839983866019421567615339203658595869987167649918303058547987273979125980 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨71,4,false⟩,⟨83,4,false⟩] 137 :=
  certifyBlock [] 200 313745935413748125048232015515689794063116634649384298738085365928830507260295346624686295983021998658586936911918944943075050210687539167884139022601267054800080450861998213876775770493796508390026397633541529968333939475367921454634435119701036113400141827442451620768588231953206831364805141765589734804481401938558492312138397879003538461792248136069756274092612375044917745277068186954039716066017648 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨71,4,false⟩,⟨83,4,false⟩] 101 :=
  certifyBlock [ev c54] 212 1368070379478796812592024580661897091598731047927331234419304508427843223800901226054635864886235755551828419922123493004497104405926874725080044390876616009115311012322276748549729595963847136462072960114270651332134161256894910688266461050998881923443521518181551793238695453509616101836952761682652941162112420916646317024684407776614618778005168953088463088786051251345928736986772866331671169104897372952093370007390749175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨71,4,false⟩,⟨89,4,false⟩] 113 :=
  certifyBlock [] 221 29254209623310517148482306058841291006774768160186963723716320144145568706802113086854970179840161830287568413669604374888237247451480170877133041483039096728519722768367243180432293483415799400605114885059729140545266557616598403085880692135299032802391059652173071129561026109838331648392299538103132830894260412599884768088292172592135455700334167368273539232737525189525408219592308299073285336690401332506529261638838637787775565212362578522720 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨71,4,false⟩,⟨97,4,false⟩] 113 :=
  certifyBlock [] 225 60650334531339090723464175624124685094472388861224531582867467232554960020172524727498294909486799412470331278565628165872579474500986584856196355205056865797923340387201172497347154224022131276820442718408711292398724715685282262727565666103269454933119793224954688317879264306842803564135488936421086077702118573731012829966594941708207049066739907986564556345433041007495659618759990700090632616321350060671251212365060129265439733521597860409394708848 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨71,4,false⟩,⟨101,4,false⟩] 109 :=
  certifyBlock [] 222 185168199269360317045733070893535318642369884172093367422451511677203101069562077645304799309589875382589110152599594216000283178344696179095498079803283613526254540015163703734835552377698190527550143347005164254052009834476417855305194037451507284224039180199131330073627030518526323129467040811764598190444393161552271621184183259849010306579830724568748517093126597446356488663699761939576938014163682986987733360 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c59 : Closed 5 [⟨71,4,false⟩,⟨103,4,false⟩] 113 :=
  certifyBlock [] 200 479737585039534248586461545858831674382275382912709746221591900344965574787189625556954410493515566793737591216827353561363522228432772963061052417458146408820863803056819158079001389732625616837055867678680589737481897388243851247339801087563872374341840264292410523431260261065397733280714515568910111870617387849493950806656789273333845447599031556159569614172896 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c60 : Closed 5 [⟨71,4,false⟩] 131 :=
  certifyBlock [] 180 442269285562723413335531706661820378154908253927036765827757994942105248883973064658558130992588161449105055793347012637425477564674359877512379584453717231730881507424583921898831075990183346455414348551169298432368182966358779419987123218660957159395652053830016555386142722168160246739353952 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c61 : Closed 5 [⟨71,4,false⟩] 113 :=
  certifyBlock [ev c60] 169 74277577306146995721212360415348779978570044311007140259134723491658534827454848179879497836020419867884512258540550939918314980945052866943061343465689875428261540278319213395394259560999618787876361956299415863826307624104040969018112643489787541219913190720341291120504184795313151611970811736389190135 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c62 : Closed 5 [⟨71,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [] 156 17715412722334119844558502592356136777505719760708116073456198448032568042547960958685189488742984228307465960856584070894989234876706276147385924650723191440180274534208037008444571076509449484064211375136257626372161414228960580693495089715828357387631436224058438093195434214429682942704 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c63 : Closed 5 [⟨71,4,false⟩] 103 :=
  certifyBlock [ev c59,ev c62,ev c61] 199 546470854387863259506348288655093311800736325733469310341183224737909221096240192955011006812142009825055442216944362254534643375929930608925069344556930036355779305080565427705252108657035217679192601931986544255242483397091659114534176936097082485680786237726172429565917281009105874458211195214780182135790913931615942635187539896501990677620196174410585420244878392842651127 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c64 : Closed 5 [⟨71,4,false⟩,⟨83,2,false⟩] 89 :=
  certifyBlock [ev c55] 173 741890882413898875477402796338695746812459115198207196127528251384192767150145439770995279176356194922620521200456141578508138747423215050856862862762457537775109417560494000006336966820102384352453979928578160994941410572824496363409672727609524418618410130018803767984513685949048766091508797027232720889787493429854342394008434496105626860885485622818390116065960231415 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c65 : Closed 5 [⟨71,4,false⟩] 83 :=
  certifyBlock [ev c64,ev c56,ev c57,ev c58,ev c63] 223 1130907359876304024908646384456189397917964540990075907567377022323335297426333822788032533716398735771175846108623218650785456766798487376935393534575368202098951921703543841107491234835416546058051577999445245144979922033527755453644408028844193884587759763059756792559463483494697189011307068100016352098751965791419319530110395646735214826588130830158913950934508621298623138744504630605315119369608557447212067108553856521115777839282199846841018128820384466713251086513800428348479529616077154807 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c66 : Closed 5 [⟨71,2,true⟩] 73 :=
  certifyBlock [ev c13,ev c12,ev c11,ev c16,ev c15,ev c28] 211 3241605845152777575096934566931471800300857821364007058803133525653740561757662608468305705056149809335849337275640383390568829364568539658666688588559160672835947847513156923133975659546439915255056403235315971748299788967740390956855798252720302247836784980988441822940297549616659530337519264679428924052029856692818482659989306946822683064539205753455565492800360039397886423990408665916462355210028871149057278295723126052608776872201359674467547686562807 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨71,2,false⟩] 73 :=
  certifyBlock [ev c66,ev c45,ev c50,ev c53,ev c52,ev c65] 196 25473641279691177120440964311960477659996143043402686932432092384676771218835611215581057167772384717368221014117619312017152004781468489102360226684716443527335510449213785053318998504803843048334973094478450189280761778696803855730593090749496782248103137981163700772030771681447546324812021880988579361914636209194169406819046571024432965310475323328228945903684219979354368298049245502146600566189047 (by decide +kernel)

end FivePrimeCofactor71

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro m odd card lb pd a b e n3 _ _ _ _ _ _ _ _ _ _ _ _ eq
  exact FivePrimeCofactor71.initial (p := 71) (len := 0) odd card (by norm_num)
    (by decide) pd lb a b (by
      intro q hq
      rcases hq with h | ⟨qp, gt, test⟩
      · exact h.symm ▸ n3
      · exact e q qp gt test) eq (by decide +kernel) FivePrimeCofactor71.checked
