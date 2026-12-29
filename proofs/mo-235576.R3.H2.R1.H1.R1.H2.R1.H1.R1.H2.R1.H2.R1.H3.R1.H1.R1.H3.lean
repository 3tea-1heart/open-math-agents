import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Five prime factors in the cofactor, least prime 61.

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
specified congruence cases. We bound the final prime from above and
test the lower product at the largest possible odd value. For the last
two primes this lets us discard intervals by a checked sweep, branching
only on the exceptions. All computations are verified in the kernel.
-/




namespace FivePrimeCofactor61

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

private def ValidExp (_p e : ℕ) : Prop := Even e

private def firstExp (p : ℕ) : ℕ := if p%3 = 1 ∨ p%7 = 2 ∨ p%7 = 4 then 4 else 2

private theorem nextExp_le {p e a : ℕ} (valid : ValidExp p a)
    (checked : e % 2 = 0) (lb : e ≤ a) (ne : a ≠ e) : e + 2 ≤ a := by
  have ha := Nat.even_iff.mp valid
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

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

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

private def small1601 : ℕ := 333381520278234289859685075535270335720769276608478663004001677105925006933297965209332019627772025593063684842817327546220685737720852576657338406414422021015913446615841174411918128413693625454976482313402197093844843589725602834225052111151177862386070265332792633113181569439521039092490504117390833223
private theorem gcd1601 {p : ℕ} (hp : p.Prime) (lt : 1601 < p) : Nat.gcd p small1601 = 1 := by
  let s : List ℕ := [787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1327, 1373, 1381, 1423, 1429, 1433, 1447, 1451, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1601]
  rw [show small1601 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small6263 : ℕ := 1158940220386143477598787842522939966405225943289662716517863378147577511456878080693603893588590332971761884453099630338515689345753520895375526880174610938902699714468782823382216172427547313945315764788238206529692972521205874258367054989990410294423254530090662168412410948998229057885922070378984028123881095047372215731751728010287460013
private theorem gcd6263 {p : ℕ} (hp : p.Prime) (lt : 6263 < p) : Nat.gcd p small6263 = 1 := by
  let s : List ℕ := [1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1741, 1747, 1753, 1777, 1783, 1789, 1801, 1831, 1861, 1873, 1877, 1889, 1901, 1907, 1933, 1951, 2011, 2027, 2063, 2081, 2087, 2089, 2137, 2153, 2179, 2221, 2237, 2243, 2251, 2281, 2293, 2333, 2339, 2377, 2423, 2441, 2447, 2467, 2521, 2549, 2557, 2579, 2617, 2657, 2659, 2683, 2699, 2711, 2741, 2767, 2777, 2789, 2819, 2851, 2903, 2909, 2999, 3049, 3089, 3187, 3253, 3257, 3307, 3373, 3541, 3613, 3779, 3947, 3989, 4243, 4271, 4273, 4451, 4483, 4517, 4723, 5021, 5077, 5227, 5273, 5399, 5431, 5437, 5527, 5591, 6089, 6263]
  rw [show small6263 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small16829 : ℕ := 1030095842164538053628727455403414906448508111231272508317935846992107903437431648422859
private theorem gcd16829 {p : ℕ} (hp : p.Prime) (lt : 16829 < p) : Nat.gcd p small16829 = 1 := by
  let s : List ℕ := [6367, 6763, 6841, 6967, 6971, 6997, 7057, 7213, 7457, 7621, 7757, 8599, 9539, 9697, 10069, 10163, 11399, 11689, 12511, 13613, 14753, 16829]
  rw [show small16829 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 16829 && (
    Nat.gcd p small1601 != 1 ||
    Nat.gcd p small6263 != 1 ||
    Nat.gcd p small16829 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 16829
  · simp [oddComposite, composite_false hp, gcd1601 hp (by omega), gcd6263 hp (by omega), gcd16829 hp (by omega)]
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
   three-bit codes are 010/110 for raise/prime and 111 for a sweep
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
    · exact Nat.even_iff.mpr (by omega)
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
private theorem c0 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,4,true⟩] 97773 :=
  certifyBlock [] 2 6078492 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,4,true⟩] 86773 :=
  certifyBlock [ev c0] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,4,true⟩] 75773 :=
  certifyBlock [ev c1] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,4,true⟩] 64773 :=
  certifyBlock [ev c2] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,6,false⟩] 98657 :=
  certifyBlock [] 2 5173276 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,6,false⟩] 87657 :=
  certifyBlock [ev c4] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,6,false⟩] 76657 :=
  certifyBlock [ev c5] 2 23068729847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,6,false⟩] 64441 :=
  certifyBlock [ev c6] 6 22321089633284603830775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨61,4,true⟩,⟨67,4,true⟩,⟨163,4,true⟩] 51859 :=
  certifyBlock [ev c3] 94 60472686255689403885042913224379020309725184200171210966442691894268981937827417916592218682586051444834601610993213434735370214068280375176118888418683105797599983935663826806369049743961065988602278355353846671462816352001903878647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,4,true⟩] 88867 :=
  certifyBlock [] 21 569660333763399771320230704792535087310350326907768349366110236 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,4,true⟩] 76393 :=
  certifyBlock [ev c9] 10 4545832077028618020225133895016951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,4,true⟩] 61381 :=
  certifyBlock [ev c10] 21 1076243421170698467792929567107696660934158750848617865719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,4,true⟩] 53129 :=
  certifyBlock [ev c11] 179 59219917441708633740128846938921390194460410410614112110379255195115592882006550696491790690904043600084818864180358648677700442099323278902815539842393675349691289833687502246020363053347391139943775186794347168805103250457431285002771121303547945286231530808651894775009629402180530397021910089530481896804907772329135094337238910688429974800439388136327526812946424873515228560174527373954072571590646883541901815 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,4,true⟩] 52289 :=
  certifyBlock [ev c12] 225 363158876450016611250256452571540341392962280446826281628821730307434229966885028272425083596961354295422933637270269865464536711858197935809471409550183891531475437763769784800368267926578217352192769027341395740638084235891482475042518904646022055972483450515378893489015838632251107873398608356028359107772373510055746173238583767955046127958459766035688257603719447160596023340663624763468474236673955068766709356961128951 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,6,false⟩] 88589 :=
  certifyBlock [] 6 110948385585915932 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,6,false⟩] 75389 :=
  certifyBlock [ev c14] 6 28810452235888871137783 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,6,false⟩] 60029 :=
  certifyBlock [ev c15] 49 152092580859875222650849949714942097761277649000394718522055676416682991140956054657292151720305798586479336267765047799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,6,false⟩] 52903 :=
  certifyBlock [ev c16] 195 19246767688900719621577871292556642900577043116245506330845582930386376785347087682754068040103939251781514058627854039444742864738446315771163272591887599538676386872610667509881675349904096203388736997535663791111363383985648600287950603587489988371027566501884617941338264855400837473825295393143359888639872894254684891903748236580911759601718102408635374994333512679076498192915217127506641266833133180138002585431369608550077474735682496815607 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,6,false⟩] 52163 :=
  certifyBlock [ev c17] 223 748134584148899804569737987245477978813074169303016200040478700683870502181089590894318372507434007206862222390141506087116733310994662901477609701043461147026773574784536419832446771896703553476650006866144072725553040376484175259820981451040998107232101504910195580668440179595655375585279358272517189196810780593844300329590941086266292775166443027621912120940633452149601231072964868138900397866162559847133601356644855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,4,true⟩] 51859 :=
  certifyBlock [ev c13] 207 1763866831106291734677386831698625300093965156754987604362719336083791150332475974812525945396661657339788802403628522681445309307650831955484324759105359287223718869488494824524046702242429137083018518036086453130209228371208012033202169895165436696074610371945818812234150759215618290506903780081472232819465957887612378214381488053146025848206213530970115972497171764232338867352866329423628788215 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨61,4,true⟩,⟨67,6,false⟩,⟨163,4,false⟩] 51859 :=
  certifyBlock [ev c19,ev c18] 181 66079074102578306640018208746724693764416855565068172029723110879242589382784792537185439152824749011943472171359019403260846332192226503059140687715664129764871192272429763592513736846189693013966806796702302047612116166663043928338860925314752352466083674335797072563195052384658008592396163652400904241998122721748968517020991489841095671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,4,true⟩] 88323 :=
  certifyBlock [] 14 221439928886509431243861889654468778086428 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,4,true⟩] 77317 :=
  certifyBlock [ev c21] 5 194911504753143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,4,true⟩] 62633 :=
  certifyBlock [ev c22] 49 15618347295112369649631209847467477454678907921476193268599791989026789752851169557229129883766789660178838265450220716297335923191 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,4,true⟩] 54059 :=
  certifyBlock [ev c23] 188 304383408887630550225079214794506464950538456762767126436638793998099033616286080282694054004051090615445482663180382192243759139994838324839658528076143251774747202747659037907200600036256421145938786796765722261946959083546139286096834097520336000777045293049790418921568019425369745974020362649202343729940821844696444012834539265978738524488857294414530533563337282113902982980051883661257336048634114745826575663213963875874033095147815139446016238071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,4,true⟩] 52903 :=
  certifyBlock [ev c24] 223 484975460253353593779040059058486369318807411967514779132421362221366183831219377868669660812448279681803527134404512206984380500836886860512622324122987058848231286879149903527886476653064661185380386550386561740423139054651286643468572335580943909727142985952426936452835216742984939085817320276092971829060747440831643761109283034050406110179693531631733594601507539453812299713798796816401356748763097396552812010473907055563964919 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,4,true⟩] 52201 :=
  certifyBlock [ev c25] 221 75891323251146241661601416196402514215296756134509191551114245459856216517187214522241697141889218860210390868810157625892724688836595690630279124466165082049813450569592945458398059224243175886320900998381889979231690948738074438028489942572157556039904942544794085644464998645460429856603482828101933327286744042579803515924866947995163048993059140588603052259595834902980052013917267982614526447489605697882381475709431 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,6,false⟩] 89213 :=
  certifyBlock [] 21 10953583044921780666204683827566490305849031043178187526389788 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,6,false⟩] 77101 :=
  certifyBlock [ev c27] 21 1763184410713971860126225394703115830221664138492249170423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,6,false⟩] 61463 :=
  certifyBlock [ev c28] 37 11965579779077572624505706387314049227410918461751751258012580733603403715547894564961918086341111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,6,false⟩] 53939 :=
  certifyBlock [ev c29] 177 1019246375804288501700949613495891764022146165944762397441307011102803143893337585334713825574758647716993740270325945789708531055959957993318780100133864501746645768058150709388611191516625278733448422249303838628552555407506120675393473763966239941172459935674785484495168578736149900784189123348255354542113545760591067217979761718376096774387983107937541715665749369483352263761830753961865839950301162824989922344652363643004408245051895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,6,false⟩] 52951 :=
  certifyBlock [ev c30] 224 2582009224674141367627354018343805176415471835448766476334176781195818587951261700676189590155414286797868556490598460906857565742312206898234900943887505857234750784731533504210168565068992463191995369814473918174540951084160052563733072748936207879057612741825882681562211982057983994374762932765993131756315189877076656696012858254122568277257066313643064439009512717201826204388222744795343593103064236674140320348665348599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,6,false⟩] 52253 :=
  certifyBlock [ev c31] 225 1321943556809241552614054395292561181976710483636559597965688364105145544053169531815926869515076180868590963673194962865856633808984812506389013334646071041834803244299997676899596831246410475879113119255063341835058713589696828382164874948051241534869180619198132358234188987421185867546912548021771143244299419420400646172202151009160295545145184564346089339883826600567471907180095712472455918682427602343517118946211465593335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,6,false⟩] 51869 :=
  certifyBlock [ev c32] 223 5342682520775014163622977807984006570812185842032970790796851627660020788952578010890206326047649878854664763712004775356701778982040599432258525374731751724926887527670490714797632266701528071848043440714905381957892731266007963933009187750425757827858689266494564240963566277997648318150948250694131614844532658289999943907631667942650864886491924330323459976578315495505108712915356004805366145859890105552480149234167 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 91813 :=
  certifyBlock [] 25 4114782532500728903187482631587943602357817406518735888253573958154268 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 78307 :=
  certifyBlock [ev c34] 9 1143707688495128792115765751 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 62533 :=
  certifyBlock [ev c35] 41 110358584344988979981799089993947414133223726732453150286261664311333931328936921755244191903073770443881092170703351 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 55219 :=
  certifyBlock [ev c36] 181 593104148530324241127264627021517406555455750305119393063108914106084819732295334838865083205962049736549847066498282160698953372941480655108638605897922077413875943931362846657416751670898911090608959310995746693519032915451195365212312901212785029963888686909385826773464174842790915615423327538013059715352726041955907630964045264443878460682676638560649874899410640298462164705981112001927150646808018107188096930831479358815421391351 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 53633 :=
  certifyBlock [ev c37] 221 1439371103026426458365726250920503234365004057540796817923727743959304318960546294247604950193290627118363059100456233944891181615417672186312906949202182318427062757029790487212722033788036853821803026660441884255476714274815920932059805297117510242021039490032219828938285365649440307705126657447871265213890404790388415917886191414078953693924410239179305049388516177370419926048068912409783521185738767497589946107355210039565017133386686967 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 52889 :=
  certifyBlock [ev c38] 221 333881211707528301404752628570558386772753737019044005321407725840085940517261118492901827796558800339681985864637709944211139047011024346545789881188707014359063592940099735606119796557269142453041804935642395649383297122735088432554945707642331627423209738335326077229622766421455665477169058762689611898903887170367049523325240029779696092968037692721753857751203411655649377635053704481832090168109834415439888479162349445623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 52369 :=
  certifyBlock [ev c39] 224 238265767404255158970756099626999090575567264821209457105900191732078496480995218023004923220473841115584870676382155463872258859183592419417940306376220579508211753275311633051864705812786850570520100772332013234322524892694035910009007889592705412268889311001310100199590329228392351142989229325919027348031494175606182079348740396715747904303175502555116787131099367635502120236731050999687045985192436215 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 52067 :=
  certifyBlock [ev c40] 219 1235007094330800266439874414865416396551802027472247602148617309234980224745258338809506732158619646786730935309352811770802899905262729414283446578792923036970117403630438900649528101915515982507240781940332773914819845010405415576658191432497598801736796014503283962336958049165081365011151551048695182491422416644813603327863600382940793493983472577430475114738503251977456024838517397328352008631425491447 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 91367 :=
  certifyBlock [] 13 2024753247537377790210831310319634460 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 78583 :=
  certifyBlock [ev c42] 37 168008509216559261270382866786480999047618751599041493019876600365062526912703159678001228278195610103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 63361 :=
  certifyBlock [ev c43] 59 262723141743137381195267293055872515714281115417758122044651929634166010081613604006749022466981481527584759276952099203362575773252496450039 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 54563 :=
  certifyBlock [ev c44] 185 802626299262443651902481477815951061237086548071146149089347212871124324012400091049445173943330305409036302801746463076129357533926310494234813035734577185406699095766533117525730084204823774009494058467754447992302514985958662559885229014293874668636298112690566613414366508619029253363624429581029975357476262825552002761580875594867207745527465878231793366545619346796634403883112292631848392484422152688570311152094029100933623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 53269 :=
  certifyBlock [ev c45] 224 19475343335505257243453327417756824237819583128959516793266725585383391158606577278977436485414893652171820242119224406259762204394516659882518252820624119937117447342040669388584388959681165463551067656561138635326031524051435710100178676936201957132156845224854067967245017421828932992911849630108377919938467672456594996690436011659369080590313009261030042126645918929856389398124378562917525871305004363759915809261213322432615414571008503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 52709 :=
  certifyBlock [ev c46] 222 325598747565587218637683409122380988058064305901888396604610846976586638103489249242042124446327368041622252430545641710658829954419376754413016371076249425583602439609851730922725964208403054449128168692958458578847983497578318356806294617499344862999916988648919463778646805532998820139911076653760692455075949144604233011068522654097594329012370559663519394717780915653100334630487419848862976091939319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 52237 :=
  certifyBlock [ev c47] 225 4911385574954067041798361696451096331412546176286556250171541380571873837857232641532998876326887024174143442304376890303504209086164505038456996741103231490518943101244165534406848011232258783843325220522901051519053201221018093297961933908350885811728590144900161886506293205838433184166560199608906052557886242481154622202191232263293179262690698924430769671802385848487187018233181023108778203121173997457197818359 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,6,false⟩] 51973 :=
  certifyBlock [ev c48] 220 5465505844335783415327378319269300033168566474687270452335167906000860304399694550974859659072148710400565663311257569225695613143866092206672327141983491088404424515171124814068273991541915088215651430602397461251734176987527183019413257607771316726337247869090437733578732952771440164402853001724740568399670596557689993483025131093128663315990037169764553204290109908117262414591566591425015507836527095 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨163,4,true⟩] 51859 :=
  certifyBlock [ev c41] 219 7660919389534133486461588911665136602175026712869634543882451518241220622086432349430337565079037550452421115576644736977570066408920428886863247009507456837262261457334263260903799819818934433053641263885433736416326922466582966791483375776805906114456462155267672416858840243425157114086388705220623390758826720819885317258415799122672055292279313663790286674787545895433638676790851693957995690205531398647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨61,6,false⟩,⟨67,4,true⟩,⟨163,4,false⟩] 51859 :=
  certifyBlock [ev c26,ev c33] 209 3600630550433025183186969347562324473789239635939045772991815229692190141560392749317426508728188671738595044877925114146617637424843033511273376225712782273981181362526320389920166502266703112484410346908808709921947707758567103696859750736779601559202838441230956722683054314788186145505040920905951015703128658938826005156383051936682884788954735131881591918721483699714867673303387827413437569098743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨61,6,false⟩,⟨67,4,false⟩,⟨163,4,false⟩] 51859 :=
  certifyBlock [ev c51,ev c50,ev c49] 204 174300469508300086115516693720239622732495755448168765017448238239943329653945459239905976029313076038711482093534397507858939021641564185318163825129679182509260893982669900519930928184676749635416609189941788336434205857210056203158813310888994469965436153131959789851746061821980127648169183688261216149918561477611314865790897193770122837313323160898099807735 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨61,6,false⟩,⟨67,4,false⟩,⟨167,2,true⟩] 5981 :=
  certifyBlock [] 96 1887250010290078412826098872859868288057691401088229179957633810885274089070510244404195537960774304783554206022261762673158371575038635904564773552714410425813142112110558477075810936044899654287465624359121071948115996 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨61,6,false⟩,⟨67,6,false⟩,⟨167,4,false⟩] 5987 :=
  certifyBlock [] 134 2397377835009994534649110469508151887062184754129343176839388147217499752803296440127586975327967068671491509683220904067880329468894002623994658308730071109985818007082647080110668398132299759425000498995003466168295146011487998699037827589382785933298692124 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨61,4,true⟩,⟨67,4,false⟩,⟨167,4,false⟩] 5987 :=
  certifyBlock [] 189 3076319207217973573141910625080903489362785336538806797934865117165301040573187182969362952287496438137356787993599517836023489983482443223067265787629723726555162374503816188070290263876255411190980515006303863273503931949408950224379518754977095032171749261796694300567701596429725099955916710532732966548037364880170077524000894296825405364339238322458066048908329191184412 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩,⟨167,2,true⟩] 5981 :=
  certifyBlock [ev c53] 98 3374926433655944905399254622098318390138073683674480968856808518492132342366890928336204620411369022283675141383999749085489247055339369836048763649268647282145914430214044404056062438010900404522512709665902291469579026935 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨61,6,false⟩,⟨67,4,false⟩,⟨173,2,true⟩] 2659 :=
  certifyBlock [] 219 744577374244299194668612396351345090012348825486264493517796023343928898379245889029774999936017074459046603317168908054074448651457675801884850932037259144002685637007733893448744379123968657062200760135134021717397069102420328483406252633697347003903821689024850951138125698196967894305978233456049511897851110906944440618440343081059478194750050683883851225452186963702629269919027540313856805502611055135955466268 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨61,4,true⟩,⟨67,4,false⟩,⟨173,4,false⟩] 2659 :=
  certifyBlock [] 217 1338165845216032121616136165483133886766416754296282852564517659684622625994189140484831312906238368772585649852497175630202754490313452331360034822508445501410444956264648172996145064701468689469346102086489908301454119434041408192712158651288157079364926196566148326716178986693241674665849123089562831177454318678038983352464835251245200480985205910077706903883456355927328800901822487527778332 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c59 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩,⟨173,4,false⟩] 2659 :=
  certifyBlock [ev c58] 214 723995236339101182684424311205736521245618875611939838858302567106153926069306070223734051964600390630541563330453165976784099501108915574504088872546004845077776177252542652704263056038818429818994677870021927724546513875018839905212414701398191441429401159273039515441415039376192167819665250986778122085037795549604963129629494384673513248587666616904440299936847924349227042153496985628 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c60 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 311 :=
  certifyBlock [] 212 853603160409270583241314256123959535375286680277474671211047836102212824949950692226594121008790517181547130103953915930260544485419470785802132070874286783365618661286167393229620830647550021873284847131869569239381169036892455186877411503863101790099406872808412687757724832767038481236780048455161116676846925577908223112161172468435556681863301925491431907359525871100578692795728396593616358974445830812992526328607959006176768549462458736 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c61 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 271 :=
  certifyBlock [ev c60] 175 4730812684670473983887151363076544358947516624967246582052295672624974376460411416402847872426302898187289185009942183634111214682185683094811230881483221217617437194440168616922300239363698876745861134773653114038275361316625778570573517247426490946639808260466569122127523737348266419241030380661981252204161683839062157052576247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c62 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 257 :=
  certifyBlock [ev c61] 193 355383264246855082879584965101703328908958553800025292520737138231104702275026254787564196617419770628553162941033911580573792281819584494554835812949248308166123011745327326838022242651096062168734341955182673126807687166259679062005277644306491346194532780828007567551626591942739524797113065908078376585037917640340805886353263454798109787936983843319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c63 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 241 :=
  certifyBlock [ev c62] 174 1714991534400238256351852812463676126713440528390990969438674597766616638535193815701891093797457961853888525500765763701216158332733321859222177627342154228726640911779339438979297667112912960033459887544104506129155435506072431144522253243815934610013229382329503398583449619953068464220878990275195575697911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c64 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 229 :=
  certifyBlock [ev c63] 187 13102222158372477293056579359995967233835908049318774695810206723411776281734003896384979102126047168602948170209926045331043136832795017289890486346441478416506284777119258106173154378334159276393474566160628079978260522040670551100082445255327620470031396654863476302023538408765700976554426973304501038607807553575683188214120949942568059383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c65 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 199 :=
  certifyBlock [ev c64] 212 1078854928067026449567305439129509712159352269100790520866283134207884077528538088883015081722953529589555217105879060831435397422214912189841100345034254946608921046128482967111399801042405113182962852077123288550030856491361397565116351129725381844666698081094480081750738402284546958327060308369692144402195876092149038466922103237271795585922154438418673356615376141924693474398557973198085187404279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c66 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 193 :=
  certifyBlock [ev c65] 212 19825539421624741758437822227181712587744563589949637334739128017967949874578357615721663465660507761099348739211687580384684394672549597606835839879098895714967701789270548377113982543200015464187276061159590734880970741281239548276917428933836114388989919948266347681231478958969657937090690276898982088914767936803876321967575549400702021634018968206015156831334432634667415641641898443255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c67 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩,⟨181,4,false⟩] 191 :=
  certifyBlock [] 174 28393965246899597214603202933129804271743788678422469592628398726478481445344562705188139455824145091228872330233986940511745334223615794059515330388183399231318077772124855324354145761297802787378551141484525777596622846271981642399226956520400942874072723484435057336492249400822336080103982643228 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c68 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩,⟨179,4,false⟩] 181 :=
  certifyBlock [] 193 4596544323440091949454583714250111505611132369790522812297786773392955871406624324496966286016435000021542699884391644473701673106397341474147654364230830794252050482307503020993392133923158723738482148906578361527733886090568933301843017032019181340537510748005664051423953440345619277685704515585999388540399841466035493470430507628968869984751644 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c69 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩,⟨173,2,false⟩] 179 :=
  certifyBlock [ev c57,ev c59] 195 24325640083587399314903775107807645290151748136697459420406641051548299495437441493825739680031641493378735345334516600077772520429960637708686727480235980558440484151858017968556349336003844843191004888223683461389429541178178061198315772857341458085728467813095579132085768649193480306335114914303326350826857026625508481386903952956050723225998366029637113723697595555062859944316298231 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c70 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩] 173 :=
  certifyBlock [ev c69,ev c68,ev c67,ev c66] 128 73552910306031532817489691139599036944775706630453370442276499745817567481214896055915790488828514134760218250955886146134397041685678679611517019115416314460768370929394022702374845132919468337760617701344960252864951318438766891143994247159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c71 : Closed 5 [⟨61,4,false⟩,⟨67,4,false⟩,⟨163,4,false⟩] 167 :=
  certifyBlock [ev c8,ev c7,ev c20,ev c52] 106 1033085988633533898769347722343564558587718475648987882614716542219735822586059362542404717104004121237971277463964530626204469366322093791996524920110579779529909567592020695714774683966034789424675873914541861764985625585600873574771286734445599451127 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c72 : Closed 5 [⟨61,4,false⟩,⟨71,2,true⟩,⟨151,4,false⟩] 2621 :=
  certifyBlock [] 220 599533401981566355888726610296429067041324076711083271938289895474459876561554881815763706063717058233497938938698536095936751885700309878013686773330465440691352585138850098417721465526910292968783734999613107357773131085413466635033928676734694303793372624280421425134436446430436742221793884453659581508397905411686798802141486296257863431257022993922705153624174691470326303835386918430507872519281778779969564 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c73 : Closed 5 [⟨61,4,false⟩,⟨71,2,true⟩] 257 :=
  certifyBlock [] 224 219692176588881476348334590418058496477526130717381818329765956547055743940316289705438916115487470356393820502333405207680089538259864684633359228872329895304033140438778424387950200240954540485467965304598814956240382469683249731860514183365602119342595687866043752190345828084679703772793124330506649196377921915825020957974894192401871029149981364199508157425212985045217475911318573125512437696740544306827799030320726717899637305968227704779439823222008808032 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c74 : Closed 5 [⟨61,4,false⟩,⟨71,2,true⟩] 223 :=
  certifyBlock [ev c73] 217 5838068985544878610404183740982773455421577744746850284165681724524445247708031972129848578257875413035600231443314595248361599344056335615723901784026048626680827899081257532108546942797746491565791619305937370880849884079861849160901104739500182572914955835468702989093387831694298018813043627691578199170220796274466820621158403606100314038511922152702394286176374287859935641173023313861044661349483151234400759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c75 : Closed 5 [⟨61,4,false⟩,⟨71,2,true⟩] 179 :=
  certifyBlock [ev c74] 220 51711240024139052500774563032053371537774838936167068366785909036134045343956020106694591628980701031470666496687384414742120479949399716188877864834618224945460404783655390120561214098893449500891470874584301784285424451149198988640643989942108207295598262845144142484920694170725811503612091547174626196170087570281004300457877159851071919097951058097743514292843376803680819696976484713426553599602921495528475020346403171850491719482213165924855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c76 : Closed 5 [⟨61,4,false⟩,⟨71,2,true⟩] 163 :=
  certifyBlock [ev c75] 209 22321385545919935730792943274094387922020150115389212589422398423407184995943161958381656936596088132076846974643426225312687321326492783943029356291038079255989785588729301889349301619543845235670074426508115173466618694455811122706620554520828070484321312759336834636111169132577841762252792411051049140361623729110847096980255061903409537004580981283086684337383384552912829118022702692048840960648643063 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c77 : Closed 5 [⟨61,4,false⟩,⟨71,2,true⟩,⟨149,4,false⟩] 151 :=
  certifyBlock [] 140 619505083481020497023882589775193408954953580222515820674597692042211553868209062191117191556573888404836382281833447278920417502562622653153605496452236529033372493144583089312964144422397035458678042861639495461111442132214439236979220941417326071301866522789794690827804117450099464220 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c78 : Closed 5 [⟨61,4,true⟩,⟨71,4,false⟩,⟨149,4,false⟩] 3467 :=
  certifyBlock [] 223 11456347587282904105707749463994331871352344033082126789942420327158802149658177096669807175720987849873828819971897793748398828714904992398325766198795266488182171324012221093795002949251032333550973110604573263828839636126186174568397232634888918712047054017654473054014734111822988176117327601718792500739964884108264109617682241889718522870059652947662591688751347478882306203763085654494305646244608062697874096156 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c79 : Closed 5 [⟨61,6,false⟩,⟨71,4,false⟩,⟨149,4,false⟩] 3461 :=
  certifyBlock [] 222 4785427225053486670306726078096536596321499972539598029277299043257029505609039058124332907655822464337010740689854267638956209375093131845392405160521302267737475237735083010020573240743553967111459059606058117485037961510730912545136025167198578656197043116202357658134768534407479079163602780176753348345116865786786625572417555120608195756244924576261349858725347650936486654400493003135647255303723165724 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c80 : Closed 5 [⟨61,6,false⟩,⟨71,4,false⟩,⟨151,4,false⟩] 2621 :=
  certifyBlock [] 207 202914216837717682915526164121572133622953298472650488046547982333710194936816571850676637523919652869931308928296065429597443619336271178846769288701624871451104849671490323950533205936237940802041102169734188505110531654468371389081146738649653958855738924000213327944488719755724852522826565732718443503913609881197075263798962897926352204923076519337197631135772 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c81 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩] 263 :=
  certifyBlock [] 224 1509371701237574133192192722118171457586819096783381708937660966102632690053186111983679444233701131897899688925058045665808884496782192364908235898976054534103543124401607355261474000298543179162873090870176105064768408702534745467730489275800337931430779638538288521014965890911031526639892974687308018884565524369474884619504093735863496961885602501335926843593240942180733942493568593049100949898058967671374533897217402846727538804231252215431776 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c82 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩] 229 :=
  certifyBlock [ev c81] 214 40509636689688560045928151505785757087405388241112420917900386046568995733534057962824791363263336855884181707018212403617929139038524868655219261908735192811999124400786676872003797767555509366319714867400386963207331414316352226895435272040427019195121780247503897269006756410467142342803496402299543254353879085022574140297438825730493470585947688732846156665815916367043775147801800183094936055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c83 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩] 197 :=
  certifyBlock [ev c82] 204 9654443142247286149883727241808164054400967102538639721627460501434303619561070344687959376257125641125872537880981518647042674488262386892393802661870312592361843815204037821248338797331178986265375465714820209361250405137123449751950873861329743809598483502646074786846597899980961314590712682214325209537603748082042745265978377963431604430275644259072453207313270411904311069889451519034011186360451575 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c84 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩] 179 :=
  certifyBlock [ev c83] 162 2252570982785108192570844835769011657039079725217072473308826991131673575415685657140163950014856993792265198366127184008218460334788818466604602380742481157695872709517165291620775683591947110274414555382701323654697456655944721959349748939708532942731318942408797166734873690037945598127367881418944512503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c85 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩,⟨167,2,false⟩] 173 :=
  certifyBlock [] 165 51373277561504179498138243834140750516552106255084041261978254946350306147425032092843776339883111407395177702748455238583857747499316244532702486254418804397524234703216501331570820469356908638900407026903007333458987913306631246740993219065024422155391226065772955274653922424186270466777116 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c86 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩] 163 :=
  certifyBlock [ev c85,ev c84] 202 264061854705615134001843488982228967921649221727878303244079648367490296609857438243816672860853411144746634817432385161770854321863788807399682180677804342401755511611234885608433716810999072398167083846866937987079776436409344479274337008296054883871945912451742935830754001137371326855236538223508914116916566359734513127242783388612992087344379521554670021657950913527 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c87 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩,⟨151,4,false⟩] 157 :=
  certifyBlock [ev c80] 191 2519084961433444008034346470530808488572736175255321569336467752644762033440423705417403103811389155753875487912592621699468774669342045543815052149068698927819073099833485913979546890748501596259437997148647849775490428303495981889643816916699440752741475460104250945127053932121830407471742837173010139417962181331113965163435854404614914262542549495 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c88 : Closed 5 [⟨61,4,false⟩,⟨71,4,false⟩] 149 :=
  certifyBlock [ev c78,ev c79,ev c87,ev c86] 225 38804068093146291267975008889286184736422037440503851207761552050144485974553503949080627453844930813120681965892356663191276717995227221914255453612681811921416340223761479833055883743256405627289794553045539262766844268587966819114496991068249199523357903202313844157735151568798544400927294596900003096372743967796340026651125209732579679275880367497926917701292784883893433567402807313342367735 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c89 : Closed 5 [⟨61,4,true⟩,⟨73,4,true⟩,⟨137,4,false⟩] 11251 :=
  certifyBlock [] 219 5758530353871373395978803413454538025700593746185004564138081408033551211450797922396253459257444989837770760318904930750558387841588356622284565285409637560454821675151237322731089570945754631693017348909246659782462762685414519764495445224448803845653849373340834443258250566396090751144953377925408515464912718948618409156370573736660922566290403947196518062048575858807914670241972964745126234333140500592622954204526517189278414908614010908 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c90 : Closed 5 [⟨61,4,true⟩,⟨73,6,false⟩,⟨137,4,false⟩] 11177 :=
  certifyBlock [] 210 1538116517774779620249481462545262982621133641849648130142286581991586983737176403657725740739206664417091446450701790160712278177199472210017188379299526409650204149382018819849109632054834260395424831826332335773661922616317277246684934039373094520862850489957829368258656499203598433275532380663578963800607697135881597306095023241864987271330873843761298379242416366344350381497898476689092377842869436216832801896442912191855449147135674921407289533900881213468 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c91 : Closed 5 [⟨61,4,true⟩,⟨73,4,true⟩,⟨137,4,false⟩] 10909 :=
  certifyBlock [ev c89] 152 1090216791844465965737587842269377475913534136586075726188731214236772170611988680616705873522026434165712876398071898571443488160822856934240484133758824606411435316463390958313253972239243656789865804689451077501413056135328169042956608951393918160410807624877059755768153054100704302793207 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c92 : Closed 5 [⟨61,6,false⟩,⟨73,4,true⟩,⟨137,4,false⟩] 11393 :=
  certifyBlock [] 191 4925100866324371336820653115230238782444731867582487011540356603535522625400361326423327018274885538207207843395964627276539364835647474333684257838280104001852328405112994946737282813262749966344223189339703806984158056884578819041250212011390786805480158562537567777602033610526596464387626142385631943471959794279866574173637373843267000723751857075282686346242703190377990671946014057695192393737101294000300883773468 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c93 : Closed 5 [⟨61,6,false⟩,⟨73,4,true⟩,⟨137,4,false⟩] 10937 :=
  certifyBlock [ev c92] 224 2393403223079185380697753947673097036025651738309906916006530662003620638514911225036270035895492922059267307304327584816634398935670128231157134424252519536858144184187289205077215670690754127443063080204697291000975182096633066286820645331021600521587282694140171858786980603096136821913860661593320236845032975872797316460483470426654161906471141261022214571756948981682612288176659330504885395959 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c94 : Closed 5 [⟨61,6,false⟩,⟨73,6,false⟩,⟨137,4,false⟩] 11257 :=
  certifyBlock [] 224 169402632541356239387292109985060218494331129678499643217454850440458396922634975743839247337732923453915683247770040722613072071700287418410393597416313878131719488433732167438596260921428200518281834890860616723175944151500367014240692563775579255187866554029959785019473951009265939926780384901630851033019686200534976502720400347821891960195725264434980606597645603411787425944323244824734200949645054596980213186304553958025962206411738816545631039949542436537304726836982934257117212 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c95 : Closed 5 [⟨61,6,false⟩,⟨73,4,false⟩,⟨137,4,false⟩] 10909 :=
  certifyBlock [ev c93,ev c94] 176 66183903250534681600650847422147221333088458423870956901458825480348477877547327540580267893596407197797411123200355981748310010368900995167704138312148587055424566056980018634047379634479046072794781540864249082155923021737677688792913665165051797336310156884181784311196552809177576322972531163975437239705642474572583863287 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c96 : Closed 5 [⟨61,4,true⟩,⟨73,4,false⟩,⟨139,4,false⟩] 5077 :=
  certifyBlock [] 222 591590289492590310782109702001957649104808157918052290585983862216144511265553412096990973409477702224237037382094331648400173605036459295314751977919504231709099024143866651079616882886613981178690905099929321355428969376807212966498639849602684866194328990079089709890328249404220054025481262240496708391290410011617611445640297961572458041396916485381145430068105755490386643433949451953459478278786900740598301432465580060 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c97 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩] 257 :=
  certifyBlock [] 181 23137422969014444433925589797217783896975336993478003811644853179635243258422144653322093537624920134534579575309145108063876076994550823056866728241344383329928935454962539608476442061100004728448182201655463648915573125714838274722845546002614729448980081003250376891939762444269926418834420562122928649133272224701713447469924273952089908162886835040736 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c98 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩] 229 :=
  certifyBlock [ev c97] 188 116273041292807756059487646925686906341764801000250789802175620437510099216762270103191786129762605800487206029265037696708980621227761355454796479336623331898628580817622695741679256211526768776808266112854139157609223432796310837550760235110510652607414236755747304156532303721000555476573379721147690010705114237754405814702329715565907839969003175117303 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c99 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩] 199 :=
  certifyBlock [ev c98] 140 2899523128301929993247043298298114939137269830765382769797003490884121496409614836391684774856411554120721864923593360642474305826582600600167096816618600353043473831034865812872824509328114386886410488449194516864590791520389949439634714023080246620778450889179639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c100 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩] 181 :=
  certifyBlock [ev c99] 214 6729138254466464054405789419099319672869748931770976067117607454373224676499797377440687531613174853030062883878464693627356996802595370338288083234039585234415687451660371670933882628720818447950209895743618870814519941111308753780168897471051930835313417922229527298323321814078344840796503934011815652804373754338030871077843249758506974038873598247261345565054943761653270997380203007672823 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c101 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩] 167 :=
  certifyBlock [ev c100] 210 8872490892761636869709246462325976768632727439867936554576091214771587443789092122808968336870692859855044660855922863698719625009731590656052501046869770281018428881377860320552778920465256192397295092071742493111099513477154178545189079451788921577781758133404423611547434121234577963726576022182547972746405011890098771524156766074562514029410572160493768096642024490182670676219208952867922848593037096092151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c102 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩] 151 :=
  certifyBlock [ev c101] 212 950016772214971538368289845297250562245120440091204957648204841206795967016419729626252732168777048573261966969023448499450064321382096424611914176585493380799168928160791893974048445731759919162949400586742758146293892476820447325466058980847926068000173903689808740204539806394881854980060785268730680045639267164438425372523091692731972893701964111019535468055897196224916786838893724151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c103 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩,⟨139,4,false⟩] 149 :=
  certifyBlock [ev c96] 220 1522130088283555983426594209663843070649876791455898236833211945844812531070425806446152728862990014314892349452907011963980803812090073019077373568765155098852909847934162194884734019334598279898040635433190116756813819592506454238249437234033063427014958655498265667205404714842813471402651835193660826971695311159083643141889664957447111214909840359855829756146219585004243437844652097945846133874870068447799446454812909058978197532 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c104 : Closed 5 [⟨61,4,false⟩,⟨73,4,false⟩,⟨137,4,false⟩] 139 :=
  certifyBlock [ev c91,ev c90,ev c95] 130 444903027413825817189673959626391097718284216928944627186295166182407946879303937072932592535918597534222751020906376428784669486405120260749955835430072227119134450144539422584822719629555008828219100075216335315566197354524440405851532649489911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c105 : Closed 5 [⟨61,4,false⟩,⟨79,4,false⟩] 199 :=
  certifyBlock [] 216 702293205961033551450788714924693252789732746007331337075592114809134703982610143567274996751765814012171995587473726354362082187989387512926254505123107598309491397503625410690883007849387960729612292639749528434370548749612084992797591677032976300195921083274015442199082108859535251664868114589491566836845687324977030605852370865922993343796142559669404647603713272922528936949394887784005386586354071972287750623204308806078153200 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c106 : Closed 5 [⟨61,4,false⟩,⟨79,4,false⟩] 173 :=
  certifyBlock [ev c105] 221 9866005068580234859351800312160015326336335892471783399116369430983561751506633524563464996359284696043688472630755273611468374022211858871831000016386694029376513318206046732187228604139789513571843726960083715773816425672986686366521465754014492864619961272895479619118851787665810262575533082055715910911758309233049372208122356515775582616434580280166379206247510889372285478701320725263169129403929911767679888542106103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c107 : Closed 5 [⟨61,4,false⟩,⟨79,4,false⟩] 139 :=
  certifyBlock [ev c106] 191 348980905880258926390569146503523550810589883193923240354684905263064379232860563373577284740717627748442069067931309794695559433818959799246818782096918675389606274151511507800882522228787524503538032692008452977102299908891538855902272776750255425601581240927846249860918080789043063153774148928473456109972271395031933101292465139288788165622009052529884692142588407 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c108 : Closed 5 [⟨61,4,false⟩,⟨79,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [] 170 53910761723004138187669348848246533852875054691366908634986652903750936117300366996867832092786273067689452299808186422116824666243610189145810762171663240326991198146534381360365852429514594856242778310007893653454251883284639464276537032051776079094209475217867535497793373374382267234947244689436 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c109 : Closed 5 [⟨61,6,false⟩,⟨83,2,true⟩,⟨113,4,false⟩] 4943 :=
  certifyBlock [] 150 8751360533868016058129726074987858835182679871013622406788893717420420615379976035862871169443123740845774287430359107112963119101614418118632397082287682784623808492705590693893164539416396635670336828870539205477706095273812026192619232339273496722450455741198479494848863851485212 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c110 : Closed 5 [⟨61,4,false⟩,⟨83,2,true⟩,⟨113,4,false⟩] 4931 :=
  certifyBlock [ev c109] 148 2499168552199676045239091416825580069601022668452213664047458146495306675431719163786428757570464361032591858289775465231757865935876932780679860396331033969512133640142688259987516387366425058750854159763461713706771695693250553771994323298849994736400479031095605064387232247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c111 : Closed 5 [⟨61,4,false⟩,⟨83,2,true⟩] 181 :=
  certifyBlock [] 218 4970502999164346405911695495066346983378950565495997380760912661804196354085137458638430965506841357483411002471534369961548515181656026749025767348311284775688489602042113247449156150450037865108085207660775398195570861917084430603591006541734230173977062072855278650278097963283094060327956098614004033306437926473497794050799321927787329566976105358865708720118814860502996335192882269184415929825779603053890117930855079832160746714717143664 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c112 : Closed 5 [⟨61,4,false⟩,⟨83,2,true⟩] 139 :=
  certifyBlock [ev c111] 202 109892587334037550076485825417668464697511835145547324907816161774091343955852594372493953361870176134615686765680922454963423426549928704206172787945837473577017600127514702245826471137328956133218456040716518890897589671952995783066359401125762998751400850112285251309277704483066969637273820297957922159920227950474659329633072668288919478651723740378346989743402581545855425648346551824444260855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c113 : Closed 5 [⟨61,4,true⟩,⟨83,4,false⟩,⟨113,2,true⟩] 4967 :=
  certifyBlock [] 86 763749062908105376461028729733158372937913367972633627246705910469698219524341998776776139841717622311359058191472881499477945704008332916826749364153807969275263534832999462767798782694233679339548 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c114 : Closed 5 [⟨61,4,true⟩,⟨83,6,false⟩,⟨113,4,false⟩] 4987 :=
  certifyBlock [] 149 59363355319916935127781893323902485153458593414427865945242308988245347163653626513676631159795492444839336458694269185444208489894055827548376904670689542862237484319193928158732315319344124343459225607599877880392504087526793394495183751703744187766773516911745272606227248367618357415498868481206300 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c115 : Closed 5 [⟨61,6,false⟩,⟨83,4,true⟩,⟨113,4,false⟩] 4987 :=
  certifyBlock [] 174 1195709315392566528406549556399869758392307986760906002500705931918359423319803879106048221151854339857129216290194730352070521959566756936903937610754593717866044628898570731127875048837624108330123424912702483037120067364481386618280580277905221488265797600882423522654803858350970059666328055727292225746683101169116940950808604 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c116 : Closed 5 [⟨61,4,true⟩,⟨83,4,false⟩,⟨113,4,false⟩] 4987 :=
  certifyBlock [ev c114] 148 14316182093101247388737326461779901496728151934986124479171478818195772554291000241376660412304988021144205639390217863167352606461487579122997750970559718597073442817439112526882783738733539564378525969313486525291370646272051816673048112857906256878772810309709335607932154678935150201813281253065207 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c117 : Closed 5 [⟨61,4,false⟩,⟨83,4,false⟩,⟨113,4,false⟩] 4967 :=
  certifyBlock [ev c116,ev c115] 129 16526406588599879900970206435391650746543704360047510516404027330063484800962646930557075374991628261554218375730479261190785504363309278724877908968568335660012590433183608388171670769001034486579634343260097610676290792537452807567349842005706479431708 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c118 : Closed 5 [⟨61,4,false⟩,⟨83,4,false⟩] 193 :=
  certifyBlock [] 221 101813117644345282923577518820740489889044000307743757604859884591659398425793072669294580061903163680378352670846370919189306320191030224570125906134948855126010603297324296373009850938864029521943816500786208048498617552435468532379876587496248678678959357601677439706758377012793273478590780112982610098588438821828488757608281230108777157235858734593538644446048902398741400328871093449510957335554740122481719079413748253296 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c119 : Closed 5 [⟨61,4,false⟩,⟨83,4,false⟩] 157 :=
  certifyBlock [ev c118] 202 15116402812009680416698918449279073030621122310162447075284589906100355975965458653186457858973607012592242978660786677205420826444563701481411223501281327037759943718112819470230079694772508293597345709570724793897871332480520794326155526083032060842111125470416643032721941054232493334795562147947584948876888247980735880083729206390423757736356599886602306424881467159537941010962001920503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c120 : Closed 5 [⟨61,4,false⟩,⟨83,4,false⟩] 127 :=
  certifyBlock [ev c119] 192 2363691203904533676865257396473342610586448823783025978952702788312169552169864198921372559874671577799326809953276674631698707374509282198781255362626190635779681899389633829387129465856760556667736303793845365545870158543176284506136489026068553528574998196596459289017907348586797058416888283338655637356377063157162381125185349582169049639185076391082363108102381700190437552390647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c121 : Closed 5 [⟨61,4,false⟩,⟨83,2,true⟩] 113 :=
  certifyBlock [ev c110,ev c112] 220 13917596447538314227678140924896064461393273468641488265056143408823744945677152286560820465158851634206109033964212252955819224757591614956665129941557005455541473332798323069869843577594130327938622747553365289459040646545342226742952143170309980848102407130319484262409525483702884070183060580873625741721754305826865146549422222697523476669565079906990329108299641287575095595728968674488660293925206006627093686633296094657435798400631799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c122 : Closed 5 [⟨61,4,true⟩,⟨89,2,true⟩,⟨103,4,false⟩] 6481 :=
  certifyBlock [] 223 2631336820057361535024574096010530535067254121669240222244894272937021611273167091007596562282847602044719291602791570513736395582004363771987295062194450672299533820154278246583436313217046112314213249166973493443193231454402408009719337196074393706815552400549846426685545008196851477847259365326254060958341622868381837891829032064391791414105514412836566721670358918455522264464800430981096235288392161623759481013356686062092772814027369675763740 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c123 : Closed 5 [⟨61,6,false⟩,⟨89,2,true⟩,⟨103,4,false⟩] 6709 :=
  certifyBlock [] 205 19144913473674626078872680834280732990682998569290372075387723900891653966710434452675336076583687582885338984046677328610449866199384687993956669634034365933789972204520764483932700422045698642092486551701240626477217890621781477701478995519675156535452862007718227543238980208604560760945983137862303430394770845563156426887364096545642659121094746668370346967468491621705046443830181914687307825127836922776379481034278943276619632100444 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c124 : Closed 5 [⟨61,4,false⟩,⟨89,2,true⟩] 173 :=
  certifyBlock [] 206 125928629105318168758010914048777085411975751662846934783987923558446022077083041678035781354370432000422144775965421269772089072017604930751869158293150135573833636073896773388070989323607664643076980881378149795825342509158601856859219426054654047706936595536878754721960247471216163173077566422461300929245694683019259970257494540805020237797851064777848899656192904840623924273225912459641072 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c125 : Closed 5 [⟨61,4,false⟩,⟨89,2,true⟩] 137 :=
  certifyBlock [ev c124] 181 849032690958688687149826558437240373571875663926001863942416172647169504795452825019511283708773079269221915000879965488913846067841492494458720146230867150707247767629968945444531389370793379115405425607983441939450218059387382837571100841682952433825662400041818130203024583430372305585592832243510527593280717191743513885835006485196048450215856333080334926327 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c126 : Closed 5 [⟨61,4,false⟩,⟨89,2,true⟩] 113 :=
  certifyBlock [ev c125] 163 41721232654004905619179241380768692326454601171356717920736838781119204951005108156246161551608637930841314868766564305084553769460710875815080057232604490401156212848174349498914435738320810455112780751030344041215032385629309043941125811004490284024758238960836986474627165302690110939148474922266011799617739121983991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c127 : Closed 5 [⟨61,4,false⟩,⟨89,2,true⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [] 145 11424542212798127952228186527746719679351272256975662518924144446427956093208397472393607278103538452135189513827945172111111499426097438965159703029067590485735168044301575811427748254540771363177546154332221468618478148936494448649496407754306039453994186943977385780182612387868 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c128 : Closed 5 [⟨61,4,false⟩,⟨89,2,true⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev c122,ev c123] 198 168966095290833384910479950029564552825478851639910569644195831056822592282522186057295759617951929186799513320880684936813204703130304650411802059770218753175173422917799037813207276689550639386287159566347653937791232495883755989409758658482220885147098087271177265064640671059343836412226784774200416804909316445981711624790445945747926416095372114488403814823161563900948841463 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c129 : Closed 5 [⟨61,4,true⟩,⟨89,4,true⟩,⟨103,4,false⟩] 6599 :=
  certifyBlock [] 222 279615153121346666797365075900548564708522849721699125497564398879992614415828913532659119064818041887172961639410416120665915087412248965671334952767669482437862187542175054785799370699533542369613176665283780453133319018538596379715126816254063778940703263908706785467861973328966968833767790881514246072053257777338695325195116913080944485066190854483932734425624714146032822147787704653662523142212973133160042844401942137389998307113541081067750412820508 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c130 : Closed 5 [⟨61,4,true⟩,⟨89,6,false⟩,⟨103,4,false⟩] 6547 :=
  certifyBlock [] 222 3598548954269592360824453817083196020516304888655599926998097834473853245372916850829778227784526668167420208976585272313444306693019315863332389629278971928498810787597504932830592255399035432410455406957148518620311368809125923816816674750606763586410798866345721215769855688023513503046064314573476247871174451655584505932483913834842747791465872710947080155185718137786444791281370436709367212029140795925566434080713395534857498652 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c131 : Closed 5 [⟨61,6,false⟩,⟨89,4,true⟩,⟨103,4,false⟩] 6577 :=
  certifyBlock [] 214 16549442525681570766569928193064960203609864908880766027709052543240138492926633676664077071529314997496442733785139635984977715151480277352303139053887334353628887370242032051950110812240425134311053301048552713418678223825255619554977671037665871723236874168755529882821866575589093679480716551994984843108742057413153590349026083786439792976050229371015373809941022395092892370604540801065746703562908976464077959025721358664675935671970853395762481388554268 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c132 : Closed 5 [⟨61,6,false⟩,⟨89,6,false⟩,⟨103,4,false⟩] 6529 :=
  certifyBlock [] 221 9165902160685535296325857644351389622686068326491306835805553138342267980990579279827864489801582656994112601801299926268786269767821109499629333517647948803485618353892034667012794214453780242690750040533023052297779672325550412114251513517373324349718787690876964034912452964776691513070870171929559401444120162142354032849089477589239105756357063636568426532526431965424171795160772925915580527017400218236473317856646138734957831718717468 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c133 : Closed 5 [⟨61,4,true⟩,⟨89,4,false⟩,⟨103,4,false⟩] 6449 :=
  certifyBlock [ev c129,ev c130] 128 71265309802670617564667617298852181379156190806581562301344984276979802546927419845596581587110853948143716816986673036573100846095553389982604840749123342857596732388667438109130529804893348903818542810786587901556471354402786014901989553114768375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c134 : Closed 5 [⟨61,4,false⟩,⟨89,4,false⟩] 173 :=
  certifyBlock [] 197 114531421179856402596692509121895984839947299311524405173791130904682741358902130863013956809460111759171080453452144768058404720261931052224425334723293145111318343418920517888993283413188180553148792241677001886756829048955041217058397133651617683614956326656613679084117094084269714182315453755280327655569297048435528956897532170010541543652599818365841145898609062841770249208176 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c135 : Closed 5 [⟨61,4,false⟩,⟨89,4,false⟩] 137 :=
  certifyBlock [ev c134] 204 16422599356777658115964346198890085795415092224616008605114851925689376078269269978514936182391030392232531251928066647473166687836401059778285967572318919522257807533987571109979774390355725858603633370367846269046025823935055364014062312239532884434672350263577807141752547460552319825605139638980548496785565453253678469151355510792987263818424544111745163734440080422847771764394787319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c136 : Closed 5 [⟨61,4,false⟩,⟨89,4,false⟩] 113 :=
  certifyBlock [ev c135] 201 130944221316875774966423136889045525082433884708587665638569858999089567898873755524629867449835135049701783404738136539353197978488874790275364331171971967420844676835150494995485327478459622212984089061873598581693060227304094096623910544753724682042856834286656915381279174747416234521043556229390443767452676087777485710968779923305451082843963379395648194042997848638980599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c137 : Closed 5 [⟨61,4,false⟩,⟨89,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [] 158 4703675805308302927698485503290597680561761525057535572730010486855753026778157020614232661735950815148338610309375743529594229685360319017146966518221508412068018264294085474888636220878407934484782204031534416931499400957213267292137875821737900400696172790074050611351412052769982492 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c138 : Closed 5 [⟨61,4,false⟩,⟨89,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev c133,ev c131,ev c132] 130 547417539499278240157057135228420833352036377041774316249774871480467643447453270532158320346688741180906610201029849964143080372305760137770967433860109279372742816642864896255423835245928931859370179052339812856099481768993726349205890551 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c139 : Closed 5 [⟨61,4,false⟩,⟨89,4,false⟩] 101 :=
  certifyBlock [ev c138,ev c137,ev c136] 134 92915126987208533384871300855220806032408265926350622055523667244829100647768566506397094695987091136788603719417798328252908401595979294798517049024245219219260281447221640955089175842752754563869438050898661043275981670273816622894187775479 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c140 : Closed 5 [⟨61,4,false⟩,⟨97,4,false⟩] 149 :=
  certifyBlock [] 206 19609574960103919128174875061413129767762056558162793257664869408866289117283934939318458882202389424505071527333841439903688923414801056647355300461595071037367199100556614155353634547191087031546647162460395665128355395143465678652731780971968579231731358291663191945200410541882629824201067010931165067120435693734567687342862015548852169669551107517833886415393282398117825019616094555275381656699248 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c141 : Closed 5 [⟨61,4,false⟩,⟨97,4,false⟩] 103 :=
  certifyBlock [ev c140] 211 430950785528121142963618774675552732596655060980214813832609948607296040866970123039386728385722260772246519341996713794816351923186458745543082489996915344550881881133532849057554039501840620056786795841144774967112214223325539667797117009360048150464959455236208385686886195202382114213829021991096067216486185924966642859328211675277722157899274878974407128384277980933798513054466267900581069721466744447357488768322646676219331063 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c142 : Closed 5 [⟨61,4,false⟩,⟨101,2,true⟩] 137 :=
  certifyBlock [] 223 1856434108339781932586875882724001446284866129602410416020363603221824885384501990720910728226378593229633111707571943801981057018722971551041912041215502419526146927093019044579445650403721535664852955445747976206281843505371006100821872943568948316866910682776742100517724506001509643616674304500533073803494086666860320937650384307509998660206770746278852100114310432798784139569886151651689598455755542819409318821558533840793833586225471021716111131792306528 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c143 : Closed 5 [⟨61,4,false⟩,⟨101,4,false⟩] 139 :=
  certifyBlock [] 220 4138107811745640309302190520083469555322073487978752830550185890074364196665521937109949875097508375808419989021898165662734512468297537064553375808327648122277412704535981438900198532298533720525313520573691623634518492738519429011628476033800194257296394762198007429191380153450654850432130089015553067854752778215430654784506274085083562313555631133397314657148913748584333782415399993004191210307810652440918975770976 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c144 : Closed 5 [⟨61,4,false⟩,⟨101,4,false⟩] 103 :=
  certifyBlock [ev c143] 177 131210945338109860530027877501925830247949465120154145053733680180782335879228886216162257429436006815900350379426155549781353272252577810523865455980354185302475267283377569385380988488712571513099980840335674559847066445704680191460768617640760062258425060279090239011814706630366062393255570505208755159847568723059616816657048915756765315824801926953447349881635319 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c145 : Closed 5 [⟨61,4,false⟩,⟨103,4,false⟩] 137 :=
  certifyBlock [] 199 136065611688038651561046125128592010636854725975155664152877732242811942069039566850617239292522083714384781885599952719747276825389777198772736360834033977592626203649939125963716298183632116767932804603772859437925578156787177394735612890535021260749128427792070160776351050979449870385884055446657248628451117839087729627030336345057821264225292645568784914319922276939744880200171888 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c146 : Closed 5 [⟨61,4,false⟩,⟨107,4,false⟩] 137 :=
  certifyBlock [] 207 8839554660420188826941111758857159969785779189097557797242032172596535999267016891709845085353414085311003254102022464714616339667117964268696108374876435287213815891213382818777460427792179419487387696611709429140998061114690241076108081461944340244627580466188751141824339614431164744706599493176319631297498927589413485600292482535410482046414421877789679060451083598696092912118268683501210661216 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c147 : Closed 5 [⟨61,4,false⟩,⟨109,4,false⟩] 137 :=
  certifyBlock [] 191 3866193681485662463340857135472853170247346813787149818048918780080915869988401585259038433507284600281506296536565789416284237675772767866740399862230879367006400221300050879958152606187544834920798012583647731597139407083426631236635945376892807604872674319191547967867189311095251959248970358582429500051788328604496706397673149991071470310358438061387913759581536567792 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c148 : Closed 5 [⟨61,4,false⟩,⟨113,2,true⟩] 131 :=
  certifyBlock [] 222 38969592708062461577511030095500429539285930989964367914070874517522759609161990420407750433594217854153123886714873810090108726930588476675914088141093838716199531035570405889912592025314089537184903193922759469497823829648867927921448684959911248115160791801016057618936812484883683526577500671971655794685000519220932226358855577081811491751918789777750523727457464016285816593969139390646444616336367992839545532084832 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c149 : Closed 5 [⟨61,4,false⟩,⟨113,4,false⟩] 131 :=
  certifyBlock [] 192 13332038676067264823214114407650816215265931564884558055543532708825721094173507259935488243612989074445479853715484033276458598318511140379629658650178692039138194481511395405354755410430425275935467844936780030045653587739649076601548438753386249217751549863250780461676652413908111575192584830712231764709209956414506877291225541029241473256697499839927195332847635427936 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c150 : Closed 5 [⟨61,4,false⟩] 149 :=
  certifyBlock [] 199 1285021418790458574609966395620058801319042872922704345725172900120570272269554772888525654140452175557376786017359792844410652761224556791214932379292145406592072466024068972394826849417896648089266189438727545354340905895469852617647672280959504123720228696603748890184095766450904441179765051607445746645065718950856999520 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c151 : Closed 5 [⟨61,4,false⟩,⟨131,2,false⟩] 137 :=
  certifyBlock [] 187 9975980119787316363787683976570120680348805853279032675811614953154902530968945797347797499765515226405066609278302072483974669082671960265875629292809166227619311997755269550624413104819383851718578577586591208598911863010659822896173542668910133867820391492171901607038057029478579186787600258829720089613503628212869341189855591828078136169710064 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c152 : Closed 5 [⟨61,4,false⟩,⟨127,4,false⟩] 131 :=
  certifyBlock [] 160 57964376359519880123184393430802021302835853234498906141978853319324745932910395313190940431923543506289110238552982206948564281033986188656873859400959931233365529279030127494164594692123043194076056820402655061503931388391470368081897080809949954457270128754566928818555275809950511459986128990432 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c153 : Closed 5 [⟨61,4,false⟩] 113 :=
  certifyBlock [ev c148,ev c149,ev c152,ev c151,ev c150] 201 8601774489901374169268964143771320590536346823227143655885445268635317419055255406453837084073118710890175530944463752900508620575315551037496769259343374895750875314164609582791541258389073344924892825231200676247385564546141360780023247911512515529694671907744326410162225060440864937093409499570940780996302337388456192724442206842624948084467956822731833712006847665579795155447 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c154 : Closed 5 [⟨61,4,false⟩,⟨107,4,false⟩] 109 :=
  certifyBlock [ev c146] 176 12130125913220096875080260673099069833006619640598307327276878171831886447648569479658074909069875565900118949657286232775782796332249305678933137907645291729297739363439449231038978905105188507008180437149718673036811162060578295722516412656769251084715664433122344738657138946788546489684285794129471273806664362307651360745816567 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c155 : Closed 5 [⟨61,4,false⟩,⟨103,4,false⟩] 107 :=
  certifyBlock [ev c145] 178 20917007096918407538732854216761687536678433278792419451168856143862107818640834770594072624462869672954062852098026110476803411394863184993357149944647543902517165030325429294774156840025526080220269831523040283977067860562081978773126132984000219851638850886385498782337054667543459300852489738069426105245758405315349996547047927 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c156 : Closed 5 [⟨61,4,false⟩,⟨101,2,false⟩] 103 :=
  certifyBlock [ev c142,ev c144] 147 109392349201508353752315508182606082611445137194695305312049052024170871610918603353177051283642478542686386195372160484622418217763987449519631303078923658352986931228025387467854502716927253788499858171361402307055338377299927707675599907599717153353085509913206883647616204694548784683740213208055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c157 : Closed 5 [⟨61,4,false⟩,⟨97,4,false⟩] 101 :=
  certifyBlock [ev c141] 139 202683193291772067349806111865798430321987928779628253543663954178759509859521854791132952159189596934596256129759197507422096792287546845280596296070658460686141694897596692299195440691996618301257177637277194218656235252972594518115046151996891267682749482985030135 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c158 : Closed 5 [⟨61,4,false⟩] 97 :=
  certifyBlock [ev c157,ev c156,ev c155,ev c154,ev c147,ev c153] 91 1957835755303325073286275315162709256552840051456586376676559462612219207949123795772639004519610969265802402088514604689485241613970869133139395825829597745802655051091374127071523432754167 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c159 : Closed 5 [⟨61,4,false⟩,⟨83,2,false⟩] 89 :=
  certifyBlock [ev c121,ev c113,ev c117,ev c120] 123 5240729223636780968852712131902152774688080712763869774175681893081873400240538848777078343928701524913938040724239531256320357753900953594694413531497733981473998073392361390700463016522949347024888464438260291709486835798809955576956674903207852303393313057635493879 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c160 : Closed 5 [⟨61,4,false⟩,⟨79,4,false⟩] 83 :=
  certifyBlock [ev c108,ev c107] 212 1604517050039408826628352275279656685921454111514706519896632245880942702418915347148614485341428935681950581951969175443707277303858633042401928170253466465235088844332200266606101207481331189808923846592696562728082419489897067395077186043432785246692801539812372081928304309224013344569593492507151104462497796603546550126306086368735406721989721836624569102869956305730565742246134267447965724673015 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c161 : Closed 5 [⟨61,4,false⟩] 79 :=
  certifyBlock [ev c160,ev c159,ev c128,ev c127,ev c126,ev c139,ev c158] 118 349290328623644475881837092699046646306628667498632191390872560193201584570888216449990677300759044411857827656786817047317472701740030716819221967603474328369815385939919811241060456413123239537610296871308475275645678314649169096183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c162 : Closed 5 [⟨61,4,false⟩,⟨71,2,false⟩] 73 :=
  certifyBlock [ev c77,ev c72,ev c76,ev c88] 143 442232557371553950961588072436172178094043288722382267518849824555023635149837991479758025183864100730033235874542020144980090776472771308148763148828387607601246956828376327325241487884618503516230750175213575919508013181533470869550564303803878337243885882726327779256311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c163 : Closed 5 [⟨61,4,false⟩] 71 :=
  certifyBlock [ev c162,ev c104,ev c103,ev c102,ev c161] 114 255072138015734287752356580207066645038524991785945197216848063287807794668429518722558912746284438785216482786603777246893344162562678954611931464498950953744458972773828129853553674022638262329209292737549887991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨61,4,false⟩] 67 :=
  certifyBlock [ev c71,ev c56,ev c55,ev c54,ev c70,ev c163] 115 10146339996791116849945245925979269041126820352968073095074438104844639245960131070212123722637082151004669198772670692346160223500562794299507691801671499631533403974899140194279614279351041869692801099515499250657366305783 (by decide +kernel)

end FivePrimeCofactor61

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro m odd card lb pd a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq
  exact FivePrimeCofactor61.initial (p := 61) (len := 2) odd card (by norm_num)
    (by decide) pd lb a b eq (by decide +kernel) FivePrimeCofactor61.checked
