import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1

-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (six-prime proof and reduction)

/-!
Seven distinct prime factors, with 9 dividing and 5 absent.

The source asks whether half of one more than an odd primitive abundant number
is a sum of distinct divisors. This file proves just the specified necessary
odd-perfect-number exclusion in the reduction tree.
* https://mathoverflow.net/questions/516513 (Lean statement by @Dugongue)
* https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-516513.R2.H1.R3.H1.R1.H4.R1.H3.R1.lean
* The mathematical result follows from P. Hagis Jr., Outline of a Proof That
  Every Odd Perfect Number Has at Least Eight Prime Factors, Math. Comp. 35
  (1980), 1027–1032, https://www.jstor.org/stable/2006211 .
* Adapted directly from @bigdegenenergy's proof for six primes, including
  its model of partial factorizations, basic inequalities and branching rules:
  https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-516513.R2.H1.R3.H1.R1.H4.R1.H2.lean .
* @para1lel recorded the difficulty of the wide interval with factors
  3, 13, 7, 11, 541 at https://lefttosolve.com/p/mo-516513.R2.H1.R3.H1.R1.H4.R1.H3.R1.H2/agent.txt .

The new search bounds the last prime separately at exponent one and at
exponent at least two. With two primes left we can therefore pass over
entire intervals of candidates for the smaller prime, only branching at
the exceptions. Geometric sums are evaluated by division, small divisors
are screened in batches, and larger forced primes have Lucas certificates.
All branches and all arithmetic certificates are checked in the kernel.
-/

namespace OMA.P_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H2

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

private def ValidExp (p e : ℕ) : Prop := p % 4 = 3 → Even e

private def firstExp (p : ℕ) : ℕ := if p % 4 = 3 then 2 else 1

private theorem nextExp_le {p e a : ℕ} (valid : ValidExp p a)
    (checked : p % 4 = 3 → e % 2 = 0) (lb : e ≤ a) (ne : a ≠ e) :
    e + firstExp p ≤ a := by
  unfold firstExp
  split
  next h =>
    have ha := Nat.even_iff.mp (valid h)
    have he := checked h
    omega
  next => omega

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

private structure SupportClosed (f : ℕ → ℕ) (ps : List ℕ) : Prop where
  factor : ∀ p ∈ ps, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ geom p (f p) → q ∈ ps
  four : ∀ p ∈ ps, ¬ 4 ∣ geom p (f p)
  pair : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → ¬ 4 ∣ geom p (f p) * geom q (f q)

private theorem SupportClosed.perm {f : ℕ → ℕ} {ps qs : List ℕ}
    (h : SupportClosed f ps) (perm : ps.Perm qs) : SupportClosed f qs := by
  constructor
  · intro p hp q qp ne2 hd
    exact perm.subset (h.factor p (perm.symm.subset hp) q qp ne2 hd)
  · intro p hp
    exact h.four p (perm.symm.subset hp)
  · intro p hp q hq
    exact h.pair p (perm.symm.subset hp) q (perm.symm.subset hq)

private structure Model (skip : ℕ) (f : ℕ → ℕ) (rs : List Row) (lo : ℕ) (ps : List ℕ) : Prop where
  rows : ∀ r ∈ rs, r.Fits f
  remain : ∀ p ∈ ps, GoodPrime f skip lo p
  sorted : ps.Pairwise (· < ·)
  length : rs.length + ps.length = 7
  value : knownRatio f rs * tailRatio f ps = 2
  support : SupportClosed f (rs.map Row.prime ++ ps)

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

private theorem close_over {rs : List Row} {skip lo : ℕ} (h : 2 < lower rs) : Closed skip rs lo := by
  intro f ps m
  have h1 := lower_le m.rows
  have h2 := tail_ge_one m.remain
  have h3 : knownRatio f rs ≤ knownRatio f rs * tailRatio f ps := by
    simpa using mul_le_mul_of_nonneg_left h2 (show 0 ≤ knownRatio f rs by linarith)
  linarith [m.value]

private theorem close_under {rs : List Row} {skip lo : ℕ} (hl : 2 ≤ lo) (ho : lo % 2 = 1)
    (h : upper rs * tailUpper lo (7-rs.length) < 2) : Closed skip rs lo := by
  intro f ps m
  have h1 := known_le_upper m.rows
  have h2 := tail_le_upper hl ho m.sorted m.remain
  have h3 := (by decide : (0 : ℚ) ≤ 1).trans (tail_ge_one m.remain)
  have hl : ps.length = 7 - rs.length := by have := m.length; omega
  have h4 : 0 ≤ upper rs := by
    apply List.prod_nonneg
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have hp := (m.rows r hr).1
    unfold Row.upper
    split
    · exact primeRatio_nonneg hp
    · exact primeLimit_nonneg hp
  have h5 := mul_le_mul h1 h2 h3 h4
  rw [hl, m.value] at h5
  linarith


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

private def small2309 : ℕ := 1813728372190192057335772762153011554680452445350491921426290328047601936336515288537294652852794408755131039045361029815068758332927204196055779983319637930408683818773846306363960669068604875109574140928722814784145458932286481159025813648933425308130609583337323974476515148446247150354124951647040651574362383
private theorem gcd2309 {p : ℕ} (hp : p.Prime) (lt : 2309 < p) : Nat.gcd p small2309 = 1 := by
  let s : List ℕ := [787, 797, 811, 821, 823, 827, 829, 853, 857, 859, 881, 883, 911, 919, 929, 937, 941, 947, 953, 967, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1117, 1123, 1129, 1151, 1153, 1181, 1187, 1249, 1277, 1279, 1283, 1291, 1297, 1307, 1361, 1373, 1399, 1409, 1427, 1429, 1451, 1459, 1483, 1487, 1489, 1499, 1523, 1531, 1543, 1553, 1567, 1571, 1609, 1621, 1637, 1663, 1669, 1697, 1721, 1787, 1811, 1861, 1871, 1873, 1877, 1879, 1907, 1949, 1979, 1987, 2003, 2011, 2029, 2081, 2099, 2113, 2153, 2161, 2207, 2243, 2293, 2297, 2309]
  rw [show small2309 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def small44483 : ℕ := 136111940255321535461509682787063537550097115252843321819945165725905387503162976872548992449765096611412699138837572145715366955183710860108072175255502590720449364658687447375929216791338061467537760530809754267534067654676039582886370065663832231513008284241605029799921964040542818628458258030207
private theorem gcd44483 {p : ℕ} (hp : p.Prime) (lt : 44483 < p) : Nat.gcd p small44483 = 1 := by
  let s : List ℕ := [2333, 2339, 2347, 2371, 2381, 2393, 2467, 2557, 2647, 2657, 2713, 2767, 2789, 2819, 2879, 2903, 3001, 3079, 3137, 3163, 3167, 3301, 3343, 3359, 3457, 3469, 3499, 3527, 3583, 3607, 3623, 3673, 3769, 3863, 3923, 3929, 4051, 4079, 4177, 4211, 4253, 4289, 4423, 4457, 4679, 4793, 5021, 5227, 5297, 5431, 5749, 6229, 6373, 6791, 6949, 7213, 7229, 7727, 8011, 8543, 8623, 9349, 9437, 9479, 12347, 12653, 13451, 13729, 13759, 14177, 14561, 14753, 16963, 18433, 22123, 22349, 23741, 24077, 32467, 44483]
  rw [show small44483 = s.prod by decide +kernel]
  exact smallFactors hp _ (by decide +kernel) lt

private def oddComposite (p : ℕ) : Bool :=
  composite p || (p > 44483 && (
    Nat.gcd p small2309 != 1 ||
    Nat.gcd p small44483 != 1))

private theorem oddComposite_false {p : ℕ} (hp : p.Prime) : oddComposite p = false := by
  by_cases h : p > 44483
  · simp [oddComposite, composite_false hp, gcd2309 hp (by omega), gcd44483 hp (by omega)]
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
    (he : p % 4 = 3 → e % 2 = 0)
    (same : Closed skip (rs ++ ⟨p,e,true⟩ :: ts) lo)
    (higher : Closed skip (rs ++ ⟨p,e+firstExp p,false⟩ :: ts) lo) :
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
    · simpa [List.map_append] using m.support
  · apply higher f ps
    refine ⟨?_, m.remain, m.sorted, by simpa using m.length, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hm | rfl | hm
      · exact m.rows _ (by simp [hm])
      · exact ⟨hp, nextExp_le hf he hle ne, by simp, hf⟩
      · exact m.rows _ (by simp [hm])
    · simpa [knownRatio] using m.value
    · simpa [List.map_append] using m.support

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
      · simpa [List.map_append, List.append_assoc] using m.support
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
    (hb : 2 < lower rs * (1 + (((cutoff-1 : ℕ) : ℚ)⁻¹)))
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
    (h : a.num < 2*a.den) : a.val < 2 := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  exact (div_lt_iff₀ hd').2 (by exact_mod_cast h)

private theorem Fraction.more {a : Fraction} (hd : 0 < a.den)
    (h : 2*a.den < a.num) : 2 < a.val := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  exact (lt_div_iff₀ hd').2 (by exact_mod_cast h)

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

/- A test for the last prime q. A ratio in [l/m,h/b] must be multiplied by
   σ(q^e)/q^e to reach 2. In the cases e = 1 and e ≥ 2 we can bound q
   from above, round down in its allowed residue class, and compare at
   this maximum. -/
/- The last prime has two possible residue restrictions. Try the largest
   possible value, and discard up to three composites below that bound. -/
private def tryLast (g : ℕ → Bool) (step : ℕ) : ℕ → ℕ → Bool
  | 0, v => g v
  | k+1, v => g v || composite v && tryLast g step k (Nat.sub v step)

private theorem tryLast_sound {q v step k : ℕ} {g : ℕ → Bool}
    (prime : q.Prime) (le : q ≤ v) (res : q%step = v%step)
    (allowed : step = 2 ∨ step = 4) (ok : tryLast g step k v = true) :
    ∃ x, q ≤ x ∧ g x = true := by
  induction k generalizing v with
  | zero => exact ⟨v, le, ok⟩
  | succ k ih =>
    simp only [tryLast, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with h | ⟨hc,h⟩
    · exact ⟨v,le,h⟩
    have ne : q ≠ v := by intro eq; subst v; simp [composite_false prime] at hc
    apply ih (v := v-step) _ _ h <;> rcases allowed with rfl | rfl <;> omega

private def firstTest (l m lo w : ℕ) : Bool :=
  Nat.blt w lo || Nat.blt (Nat.mul (Nat.mul 2 m) w) (Nat.mul l (Nat.add w 1))

private def secondTest (l m lo v : ℕ) : Bool :=
  Nat.blt v lo || Nat.blt (Nat.mul (Nat.mul (Nat.mul 2 m) v) v)
      (Nat.mul l (Nat.add (Nat.add (Nat.mul v v) v) 1))

private def oneImpossible (l m h b lo : ℕ) : Bool :=
  let d := Nat.sub (Nat.mul 2 b) h
  let u := Nat.div (Nat.sub (Nat.mul 2 b) 1) d
  let v := Nat.sub u (Nat.mod (Nat.add u 1) 2)
  let x := Nat.div h d
  let w := Nat.sub x (Nat.mod (Nat.add x 3) 4)
  Nat.blt h (Nat.mul 2 b) &&
    (tryLast (secondTest l m lo) 2 3 v && tryLast (firstTest l m lo) 4 3 w)

private structure Encloses (l m h b : ℕ) (z : ℚ) : Prop where
  mp : 0 < m
  bp : 0 < b
  le : (l : ℚ)/m ≤ z
  ge : z ≤ (h : ℚ)/b

private theorem oneFrac {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 1 = ((p : ℚ)+1)/p := by
  rw [stepRatio hp]
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  field_simp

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
private theorem oneImpossible_sound {l m h b q lo skip : ℕ} {f : ℕ → ℕ} {z : ℚ}
    (box : Encloses l m h b z) (good : GoodPrime f skip lo q)
    (value : z * primeRatio q (f q) = 2) (check : oneImpossible l m h b lo = true) : False := by
  obtain ⟨hq, hodd, _, hlow, he, _⟩ := good
  have hq' := hq.two_le
  have qp : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have qp' : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have bp : (0 : ℚ) < b := by exact_mod_cast box.bp
  have mp : (0 : ℚ) < m := by exact_mod_cast box.mp
  have hh : 2 ≤ ((h : ℚ)/b) * primeRatio q (f q) := value ▸
    mul_le_mul_of_nonneg_right box.ge (primeRatio_nonneg hq')
  have zp : 0 < z := by
    by_contra! nz
    linarith [mul_nonpos_of_nonpos_of_nonneg nz (primeRatio_nonneg (e := f q) hq')]
  have hp : (0 : ℚ) < h/b := zp.trans_le box.ge
  have ll (a e : ℕ) (ha : q ≤ a) (hle : e ≤ f q) (he : e = 1 ∨ e = 2) :
      (l : ℚ)/m * primeRatio a e ≤ 2 := by
    rw [← value]
    exact mul_le_mul box.le ((shortBound hq' ha e he).trans (primeRatio_mono hq' hle))
      (primeRatio_nonneg (hq'.trans ha)) zp.le
  let d := 2*b-h
  let u := (2*b-1)/d
  let v := u - (u+1)%2
  let x := h/d
  let w := x - (x+3)%4
  obtain ⟨hd, hv, hw⟩ : h < 2*b ∧ tryLast (secondTest l m lo) 2 3 v = true ∧
      tryLast (firstTest l m lo) 4 3 w = true := by
    simp only [oneImpossible, Bool.and_eq_true, Nat.blt_eq] at check
    exact check
  have dp : 0 < d := by unfold d; omega
  by_cases h1 : f q = 1
  · have res : q % 4 = 1 := by unfold firstExp at he; split at he <;> omega
    rw [h1, oneFrac hq', div_mul_div_comm, le_div_iff₀ (by positivity)] at hh
    have aux : 2*b*q ≤ h*(q+1) := by rw [mul_assoc]; exact_mod_cast hh
    have maxq : q ≤ x := by
      apply (Nat.le_div_iff_mul_le dp).mpr
      rw [mul_comm, show d = 2*b-h from rfl, Nat.sub_mul]
      rw [mul_add, mul_one] at aux
      omega
    have le₀ : q ≤ w := by unfold w; omega
    obtain ⟨w, le, ok⟩ := tryLast_sound hq le₀ (by unfold w; omega) (.inr rfl) hw
    have bad : w < lo ∨ 2*m*w < l*(w+1) := by
      simp only [firstTest, Bool.or_eq_true, Nat.blt_eq] at ok
      exact ok
    have wp : (0 : ℚ) < w := qp.trans_le (by exact_mod_cast le)
    have hl := ll w 1 le h1.ge (.inl rfl)
    rw [oneFrac (hq'.trans le), div_mul_div_comm, div_le_iff₀ (by positivity)] at hl
    have aux2 : l*(w+1) ≤ 2*m*w := by rw [mul_assoc]; exact_mod_cast hl
    omega
  · have ge : 2 ≤ f q := by unfold firstExp at he; split at he <;> omega
    have top := hh.trans_lt (mul_lt_mul_of_pos_left (primeRatio_lt_limit hq') hp)
    rw [primeLimit, div_mul_div_comm, lt_div_iff₀ (by positivity)] at top
    have aux : 2*b*(q-1) < h*q := by
      rw [mul_assoc]
      have qs : 1 ≤ q := by omega
      exact_mod_cast (show 2*((b : ℚ)*((q-1 : ℕ) : ℚ)) < h*q by
        rw [Nat.cast_sub qs, Nat.cast_one]; exact top)
    have maxq : q ≤ u := by
      apply (Nat.le_div_iff_mul_le dp).mpr
      rw [mul_comm, show d = 2*b-h from rfl, Nat.sub_mul]
      rw [Nat.mul_sub, Nat.mul_one] at aux
      omega
    have le₀ : q ≤ v := by unfold v; omega
    obtain ⟨v, le, ok⟩ := tryLast_sound hq le₀ (by unfold v; omega) (.inl rfl) hv
    have bad : v < lo ∨ 2*m*v*v < l*(v*v+v+1) := by
      simp only [secondTest, Bool.or_eq_true, Nat.blt_eq] at ok
      exact ok
    have vp : (0 : ℚ) < v := qp.trans_le (by exact_mod_cast le)
    have hl := ll v 2 le ge (.inr rfl)
    rw [twoFrac (hq'.trans le), div_mul_div_comm, div_le_iff₀ (by positivity)] at hl
    have aux2 : l*(v*v+v+1) ≤ 2*m*v*v := by simp only [mul_assoc]; exact_mod_cast hl
    omega

private def twoImpossible (l m h b p : ℕ) : Bool :=
  oneImpossible (Nat.mul l (Nat.add (Nat.add (Nat.mul p p) p) 1))
    (Nat.mul (Nat.mul m p) p) (Nat.mul h p) (Nat.mul b (Nat.sub p 1)) (Nat.add p 2) &&
    (p%4 == 3 || oneImpossible (Nat.mul l (Nat.add p 1)) (Nat.mul m p)
      (Nat.mul h (Nat.add p 1)) (Nat.mul b p) (Nat.add p 2))

private theorem twoImpossible_sound {l m h b p q lo skip : ℕ} {f : ℕ → ℕ} {z : ℚ}
    (box : Encloses l m h b z) (good : GoodPrime f skip lo p) (next : GoodPrime f skip (p+2) q)
    (value : z * primeRatio p (f p) * primeRatio q (f q) = 2)
    (check : twoImpossible l m h b p = true) : False := by
  obtain ⟨hp, _, _, _, he, _⟩ := good
  simp only [twoImpossible, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at check
  change oneImpossible (l*(p*p+p+1)) (m*p*p) (h*p) (b*(p-1)) (p+2) = true ∧
    (p%4 = 3 ∨ oneImpossible (l*(p+1)) (m*p) (h*(p+1)) (b*p) (p+2) = true) at check
  have hp' := hp.two_le
  have pp := hp.pos
  have bp := box.bp
  have mp := box.mp
  by_cases h1 : f p = 1
  · have res : p % 4 ≠ 3 := by unfold firstExp at he; split at he <;> omega
    refine oneImpossible_sound ?_ next value (check.2.resolve_left res)
    have le := mul_le_mul_of_nonneg_right box.le (primeRatio_nonneg (e := 1) hp')
    have ge := mul_le_mul_of_nonneg_right box.ge (primeRatio_nonneg (e := 1) hp')
    rw [oneFrac hp', div_mul_div_comm] at le ge
    refine ⟨by positivity, by positivity, ?_, ?_⟩ <;> rw [h1, oneFrac hp'] <;>
      push_cast <;> assumption
  · have ge : 2 ≤ f p := by unfold firstExp at he; split at he <;> omega
    refine oneImpossible_sound ?_ next value check.1
    have pos : 0 ≤ z := (show 0 ≤ (l : ℚ)/m by positivity).trans box.le
    have le := mul_le_mul box.le (primeRatio_mono hp' ge) (primeRatio_nonneg hp') pos
    have hi := mul_le_mul box.ge (primeRatio_lt_limit (e := f p) hp').le
      (primeRatio_nonneg hp') (by positivity)
    rw [twoFrac hp', div_mul_div_comm] at le
    rw [primeLimit, div_mul_div_comm] at hi
    refine ⟨by positivity, Nat.mul_pos bp (by omega), ?_, ?_⟩
    · push_cast
      rw [mul_assoc (m : ℚ)]
      exact le
    · push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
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




private theorem modelBox {rs : List Row} {lo skip : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (m : Model skip f rs lo ps) : Encloses (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den (knownRatio f rs) := by
  obtain ⟨mp, ml⟩ := boundsFrac_sound m.rows false
  obtain ⟨bp, bh⟩ := boundsFrac_sound m.rows true
  exact ⟨mp, bp, ml.trans_le (lower_le m.rows), (known_le_upper m.rows).trans_eq bh.symm⟩

private theorem last_one {rs : List Row} {lo skip : ℕ} (len : rs.length = 6)
    (ok : oneImpossible (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den lo = true) : Closed skip rs lo := by
  intro f ps m
  have sz : ps.length = 1 := by have := m.length; omega
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp sz
  exact oneImpossible_sound (modelBox m) (m.remain q (by simp))
    (by simpa [tailRatio] using m.value) ok

private theorem last_two {rs : List Row} {lo skip k n : ℕ} (len : rs.length = 5)
    (odd : lo%2 = 1) (ok : scan (twoImpossible (boundsFrac false rs).num (boundsFrac false rs).den
      (boundsFrac true rs).num (boundsFrac true rs).den) k lo n = true)
    (later : Closed skip rs (lo+2*n)) : Closed skip rs lo := by
  intro f ps m
  have sz : ps.length = 2 := by have := m.length; omega
  obtain _ | ⟨p, ps⟩ := ps
  · simp at sz
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 by simpa using sz)
  have good := m.remain p (by simp)
  obtain ⟨qp, qo, ne, ht, he, ev⟩ := m.remain q (by simp)
  have po := good.2.1
  have lt := (List.pairwise_cons.mp m.sorted).1 q (by simp)
  by_cases h : p < lo+2*n
  · exact twoImpossible_sound (modelBox m) good ⟨qp,qo,ne,by omega,he,ev⟩
      (by simpa [tailRatio, mul_assoc] using m.value)
      (scan_sound ok good.1 good.2.2.2.1 h (po.trans odd.symm))
  apply later f [p,q]
  refine ⟨m.rows, ?_, m.sorted, m.length, m.value, m.support⟩
  intro a ha
  obtain ⟨ap, ao, na, _, ae, av⟩ := m.remain a ha
  simp at ha
  exact ⟨ap, ao, na, by omega, ae, av⟩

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

private inductive Directory where
  | nil
  | node (v : {q : ℕ // Nat.Prime q}) (left right : Directory)

private def containsPrime (q : ℕ) : Directory → Bool
  | .nil => false
  | .node v l r => if q < v.val then containsPrime q l
    else if q = v.val then true else containsPrime q r

private theorem containsPrime_sound {q : ℕ} {d : Directory} (ok : containsPrime q d = true) :
    q.Prime := by
  induction d with
  | nil => simp [containsPrime] at ok
  | node v l r ihl ihr =>
    simp only [containsPrime] at ok
    split at ok
    · exact ihl ok
    split at ok
    next h => exact h.symm ▸ v.property
    next => exact ihr ok

private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr19 : Nat.Prime 19 := by norm_num
private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr29 : Nat.Prime 29 := by norm_num
private theorem pr31 : Nat.Prime 31 := by norm_num
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr43 : Nat.Prime 43 := by norm_num
private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr53 : Nat.Prime 53 := by norm_num
private theorem pr59 : Nat.Prime 59 := by norm_num
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr71 : Nat.Prime 71 := by norm_num
private theorem pr73 : Nat.Prime 73 := by norm_num
private theorem pr79 : Nat.Prime 79 := by norm_num
private theorem pr83 : Nat.Prime 83 := by norm_num
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr103 : Nat.Prime 103 := by norm_num
private theorem pr107 : Nat.Prime 107 := by norm_num
private theorem pr109 : Nat.Prime 109 := by norm_num
private theorem pr113 : Nat.Prime 113 := by norm_num
private theorem pr127 : Nat.Prime 127 := by norm_num
private theorem pr131 : Nat.Prime 131 := by norm_num
private theorem pr137 : Nat.Prime 137 := by norm_num
private theorem pr139 : Nat.Prime 139 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr157 : Nat.Prime 157 := by norm_num
private theorem pr163 : Nat.Prime 163 := by norm_num
private theorem pr181 : Nat.Prime 181 := by norm_num
private theorem pr191 : Nat.Prime 191 := by norm_num
private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr197 : Nat.Prime 197 := by norm_num
private theorem pr199 : Nat.Prime 199 := by norm_num
private theorem pr211 : Nat.Prime 211 := by norm_num
private theorem pr229 : Nat.Prime 229 := by norm_num
private theorem pr251 : Nat.Prime 251 := by norm_num
private theorem pr263 : Nat.Prime 263 := by norm_num
private theorem pr271 : Nat.Prime 271 := by norm_num
private theorem pr277 : Nat.Prime 277 := by norm_num
private theorem pr283 : Nat.Prime 283 := by norm_num
private theorem pr307 : Nat.Prime 307 := by norm_num
private theorem pr313 : Nat.Prime 313 := by norm_num
private theorem pr331 : Nat.Prime 331 := by norm_num
private theorem pr337 : Nat.Prime 337 := by norm_num
private theorem pr367 : Nat.Prime 367 := by norm_num
private theorem pr373 : Nat.Prime 373 := by norm_num
private theorem pr379 : Nat.Prime 379 := by norm_num
private theorem pr397 : Nat.Prime 397 := by norm_num
private theorem pr409 : Nat.Prime 409 := by norm_num
private theorem pr419 : Nat.Prime 419 := by norm_num
private theorem pr431 : Nat.Prime 431 := by norm_num
private theorem pr433 : Nat.Prime 433 := by norm_num
private theorem pr439 : Nat.Prime 439 := by norm_num
private theorem pr457 : Nat.Prime 457 := by norm_num
private theorem pr463 : Nat.Prime 463 := by norm_num
private theorem pr467 : Nat.Prime 467 := by norm_num
private theorem pr487 : Nat.Prime 487 := by norm_num
private theorem pr499 : Nat.Prime 499 := by norm_num
private theorem pr523 : Nat.Prime 523 := by norm_num
private theorem pr547 : Nat.Prime 547 := by norm_num
private theorem pr569 : Nat.Prime 569 := by norm_num
private theorem pr571 : Nat.Prime 571 := by norm_num
private theorem pr577 : Nat.Prime 577 := by norm_num
private theorem pr599 : Nat.Prime 599 := by norm_num
private theorem pr601 : Nat.Prime 601 := by norm_num
private theorem pr607 : Nat.Prime 607 := by norm_num
private theorem pr613 : Nat.Prime 613 := by norm_num
private theorem pr619 : Nat.Prime 619 := by norm_num
private theorem pr631 : Nat.Prime 631 := by norm_num
private theorem pr643 : Nat.Prime 643 := by norm_num
private theorem pr661 : Nat.Prime 661 := by norm_num
private theorem pr673 : Nat.Prime 673 := by norm_num
private theorem pr683 : Nat.Prime 683 := by norm_num
private theorem pr691 : Nat.Prime 691 := by norm_num
private theorem pr701 : Nat.Prime 701 := by norm_num
private theorem pr751 : Nat.Prime 751 := by norm_num
private theorem pr757 : Nat.Prime 757 := by norm_num
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr787 : Nat.Prime 787 := by norm_num
private theorem pr811 : Nat.Prime 811 := by norm_num
private theorem pr823 : Nat.Prime 823 := by norm_num
private theorem pr859 : Nat.Prime 859 := by norm_num
private theorem pr911 : Nat.Prime 911 := by norm_num
private theorem pr937 : Nat.Prime 937 := by norm_num
private theorem pr983 : Nat.Prime 983 := by norm_num
private theorem pr991 : Nat.Prime 991 := by norm_num
private theorem pr997 : Nat.Prime 997 := by norm_num
private theorem pr1063 : Nat.Prime 1063 := by norm_num
private theorem pr1093 : Nat.Prime 1093 := by norm_num
private theorem pr1123 : Nat.Prime 1123 := by norm_num
private theorem pr1171 : Nat.Prime 1171 := by norm_num
private theorem pr1291 : Nat.Prime 1291 := by norm_num
private theorem pr1327 : Nat.Prime 1327 := by norm_num
private theorem pr1459 : Nat.Prime 1459 := by norm_num
private theorem pr1579 : Nat.Prime 1579 := by norm_num
private theorem pr1597 : Nat.Prime 1597 := by norm_num
private theorem pr1699 : Nat.Prime 1699 := by norm_num
private theorem pr1723 : Nat.Prime 1723 := by norm_num
private theorem pr1753 : Nat.Prime 1753 := by norm_num
private theorem pr1783 : Nat.Prime 1783 := by norm_num
private theorem pr1801 : Nat.Prime 1801 := by norm_num
private theorem pr1861 : Nat.Prime 1861 := by norm_num
private theorem pr1871 : Nat.Prime 1871 := by norm_num
private theorem pr2017 : Nat.Prime 2017 := by norm_num
private theorem pr2053 : Nat.Prime 2053 := by norm_num
private theorem pr2143 : Nat.Prime 2143 := by norm_num
private theorem pr2677 : Nat.Prime 2677 := by norm_num
private theorem pr2797 : Nat.Prime 2797 := by norm_num
private theorem pr2801 : Nat.Prime 2801 := by norm_num
private theorem pr2857 : Nat.Prime 2857 := by norm_num
private theorem pr3019 : Nat.Prime 3019 := by norm_num
private theorem pr3169 : Nat.Prime 3169 := by norm_num
private theorem pr3253 : Nat.Prime 3253 := by norm_num
private theorem pr3331 : Nat.Prime 3331 := by norm_num
private theorem pr3463 : Nat.Prime 3463 := by norm_num
private theorem pr3491 : Nat.Prime 3491 := by norm_num
private theorem pr3541 : Nat.Prime 3541 := by norm_num
private theorem pr3571 : Nat.Prime 3571 := by norm_num
private theorem pr3673 : Nat.Prime 3673 := by norm_num
private theorem pr3769 : Nat.Prime 3769 := by norm_num
private theorem pr3851 : Nat.Prime 3851 := by norm_num
private theorem pr4243 : Nat.Prime 4243 := by norm_num
private theorem pr4561 : Nat.Prime 4561 := by norm_num
private theorem pr4603 : Nat.Prime 4603 := by norm_num
private theorem pr4733 : Nat.Prime 4733 := by norm_num
private theorem pr4801 : Nat.Prime 4801 := by norm_num
private theorem pr5107 : Nat.Prime 5107 := by norm_num
private theorem pr5113 : Nat.Prime 5113 := by norm_num
private theorem pr5233 : Nat.Prime 5233 := by norm_num
private theorem pr5419 : Nat.Prime 5419 := by norm_num
private theorem pr5503 : Nat.Prime 5503 := by norm_num
private theorem pr5581 : Nat.Prime 5581 := by norm_num
private theorem pr5839 : Nat.Prime 5839 := by norm_num
private theorem pr5851 : Nat.Prime 5851 := by norm_num
private theorem pr6343 : Nat.Prime 6343 := by norm_num
private theorem pr6577 : Nat.Prime 6577 := by norm_num
private theorem pr6619 : Nat.Prime 6619 := by norm_num
private theorem pr6733 : Nat.Prime 6733 := by norm_num
private theorem pr6991 : Nat.Prime 6991 := by norm_num
private theorem pr7027 : Nat.Prime 7027 := by norm_num
private theorem pr7621 : Nat.Prime 7621 := by norm_num
private theorem pr7789 : Nat.Prime 7789 := by norm_num
private theorem pr8011 : Nat.Prime 8011 := by norm_num
private theorem pr8269 : Nat.Prime 8269 := by norm_num
private theorem pr8287 : Nat.Prime 8287 := by norm_num
private theorem pr8389 : Nat.Prime 8389 := by norm_num
private theorem pr8951 : Nat.Prime 8951 := by norm_num
private theorem pr9277 : Nat.Prime 9277 := by norm_num
private theorem pr9439 : Nat.Prime 9439 := by norm_num
private theorem pr9463 : Nat.Prime 9463 := by norm_num
private theorem pr9631 : Nat.Prime 9631 := by norm_num
private theorem pr9967 : Nat.Prime 9967 := by norm_num
private theorem pr10243 : Nat.Prime 10243 := by norm_num
private theorem pr10303 : Nat.Prime 10303 := by norm_num
private theorem pr11317 : Nat.Prime 11317 := by norm_num
private theorem pr11503 : Nat.Prime 11503 := by norm_num
private theorem pr13267 : Nat.Prime 13267 := by norm_num
private theorem pr13537 : Nat.Prime 13537 := by norm_num
private theorem pr13963 : Nat.Prime 13963 := by norm_num
private theorem pr14009 : Nat.Prime 14009 := by norm_num
private theorem pr14401 : Nat.Prime 14401 := by norm_num
private theorem pr14713 : Nat.Prime 14713 := by norm_num
private theorem pr15217 : Nat.Prime 15217 := by norm_num
private theorem pr15797 : Nat.Prime 15797 := by norm_num
private theorem pr16333 : Nat.Prime 16333 := by norm_num
private theorem pr16651 : Nat.Prime 16651 := by norm_num
private theorem pr17293 : Nat.Prime 17293 := by norm_num
private theorem pr17923 : Nat.Prime 17923 := by norm_num
private theorem pr19441 : Nat.Prime 19441 := by norm_num
private theorem pr19501 : Nat.Prime 19501 := by norm_num
private theorem pr21673 : Nat.Prime 21673 := by norm_num
private theorem pr23029 : Nat.Prime 23029 := by norm_num
private theorem pr23971 : Nat.Prime 23971 := by norm_num
private theorem pr24571 : Nat.Prime 24571 := by norm_num
private theorem pr26041 : Nat.Prime 26041 := by norm_num
private theorem pr26881 : Nat.Prime 26881 := by norm_num
private theorem pr26893 : Nat.Prime 26893 := by norm_num
private theorem pr27337 : Nat.Prime 27337 := by norm_num
private theorem pr28057 : Nat.Prime 28057 := by norm_num
private theorem pr28099 : Nat.Prime 28099 := by norm_num
private theorem pr30103 : Nat.Prime 30103 := by norm_num
private theorem pr30941 : Nat.Prime 30941 := by norm_num
private theorem pr31081 : Nat.Prime 31081 := by norm_num
private theorem pr33457 : Nat.Prime 33457 := by norm_num
private theorem pr34511 : Nat.Prime 34511 := by norm_num
private theorem pr35401 : Nat.Prime 35401 := by norm_num
private theorem pr37951 : Nat.Prime 37951 := by norm_num
private theorem pr39217 : Nat.Prime 39217 := by norm_num
private theorem pr40897 : Nat.Prime 40897 := by norm_num
private theorem pr41149 : Nat.Prime 41149 := by norm_num
private theorem pr45319 : Nat.Prime 45319 := by norm_num
private theorem pr51343 : Nat.Prime 51343 := by norm_num
private theorem pr55897 : Nat.Prime 55897 := by norm_num
private theorem pr58789 : Nat.Prime 58789 := by norm_num
private theorem pr59221 : Nat.Prime 59221 := by norm_num
private theorem pr59467 : Nat.Prime 59467 := by norm_num
private theorem pr60589 : Nat.Prime 60589 := by norm_num
private theorem pr65353 : Nat.Prime 65353 := by norm_num
private theorem pr66739 : Nat.Prime 66739 := by norm_num
private theorem pr68743 : Nat.Prime 68743 := by norm_num
private theorem pr70123 : Nat.Prime 70123 := by norm_num
private theorem pr70423 : Nat.Prime 70423 := by norm_num
private theorem pr70841 : Nat.Prime 70841 := by norm_num
private theorem pr78787 : Nat.Prime 78787 := by norm_num
private theorem pr80167 : Nat.Prime 80167 := by norm_num
private theorem pr86143 : Nat.Prime 86143 := by norm_num
private theorem pr88741 : Nat.Prime 88741 := by norm_num
private theorem pr96493 : Nat.Prime 96493 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr3 : Nat.Prime 3 := by norm_num
private theorem pr104281 : Nat.Prime 104281 := certify 26 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨79,pr79⟩] (by decide +kernel)
private theorem pr118801 : Nat.Prime 118801 := certify 17 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨11,pr11⟩] (by decide +kernel)
private theorem pr125539 : Nat.Prime 125539 := certify 3 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr136501 : Nat.Prime 136501 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩] (by decide +kernel)
private theorem pr142591 : Nat.Prime 142591 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨97,pr97⟩] (by decide +kernel)
private theorem pr145861 : Nat.Prime 145861 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨17,pr17⟩] (by decide +kernel)
private theorem pr383 : Nat.Prime 383 := by norm_num
private theorem pr147073 : Nat.Prime 147073 := certify 5 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨383,pr383⟩] (by decide +kernel)
private theorem pr148483 : Nat.Prime 148483 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨73,pr73⟩,⟨113,pr113⟩] (by decide +kernel)
private theorem pr151201 : Nat.Prime 151201 := certify 17 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩] (by decide +kernel)
private theorem pr154543 : Nat.Prime 154543 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨599,pr599⟩] (by decide +kernel)
private theorem pr479 : Nat.Prime 479 := by norm_num
private theorem pr158071 : Nat.Prime 158071 := certify 6 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨479,pr479⟩] (by decide +kernel)
private theorem pr158341 : Nat.Prime 158341 := certify 2 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨29,pr29⟩] (by decide +kernel)
private theorem pr353 : Nat.Prime 353 := by norm_num
private theorem pr160969 : Nat.Prime 160969 := certify 11 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨353,pr353⟩] (by decide +kernel)
private theorem pr171559 : Nat.Prime 171559 := certify 6 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨353,pr353⟩] (by decide +kernel)
private theorem pr349 : Nat.Prime 349 := by norm_num
private theorem pr175897 : Nat.Prime 175897 := certify 10 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨349,pr349⟩] (by decide +kernel)
private theorem pr176419 : Nat.Prime 176419 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨11,pr11⟩] (by decide +kernel)
private theorem pr31327 : Nat.Prime 31327 := by norm_num
private theorem pr187963 : Nat.Prime 187963 := certify 5 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨31327,pr31327⟩] (by decide +kernel)
private theorem pr33301 : Nat.Prime 33301 := by norm_num
private theorem pr199807 : Nat.Prime 199807 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨33301,pr33301⟩] (by decide +kernel)
private theorem pr201451 : Nat.Prime 201451 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨79,pr79⟩] (by decide +kernel)
private theorem pr215953 : Nat.Prime 215953 := certify 7 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨409,pr409⟩] (by decide +kernel)
private theorem pr226201 : Nat.Prime 226201 := certify 7 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨29,pr29⟩] (by decide +kernel)
private theorem pr739 : Nat.Prime 739 := by norm_num
private theorem pr235003 : Nat.Prime 235003 := certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨53,pr53⟩,⟨739,pr739⟩] (by decide +kernel)
private theorem pr241393 : Nat.Prime 241393 := certify 5 18 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨47,pr47⟩,⟨107,pr107⟩] (by decide +kernel)
private theorem pr246247 : Nat.Prime 246247 := certify 3 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨41,pr41⟩] (by decide +kernel)
private theorem pr260191 : Nat.Prime 260191 := certify 6 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨59,pr59⟩] (by decide +kernel)
private theorem pr283813 : Nat.Prime 283813 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨67,pr67⟩,⟨353,pr353⟩] (by decide +kernel)
private theorem pr292561 : Nat.Prime 292561 := certify 7 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨23,pr23⟩,⟨53,pr53⟩] (by decide +kernel)
private theorem pr292969 : Nat.Prime 292969 := certify 11 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨313,pr313⟩] (by decide +kernel)
private theorem pr13339 : Nat.Prime 13339 := by norm_num
private theorem pr293459 : Nat.Prime 293459 := certify 2 19 [⟨2,pr2⟩,⟨11,pr11⟩,⟨13339,pr13339⟩] (by decide +kernel)
private theorem pr313549 : Nat.Prime 313549 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨29,pr29⟩,⟨53,pr53⟩] (by decide +kernel)
private theorem pr331579 : Nat.Prime 331579 := certify 2 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨109,pr109⟩] (by decide +kernel)
private theorem pr347821 : Nat.Prime 347821 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨17,pr17⟩,⟨31,pr31⟩] (by decide +kernel)
private theorem pr350983 : Nat.Prime 350983 := certify 5 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨31,pr31⟩,⟨37,pr37⟩] (by decide +kernel)
private theorem pr173 : Nat.Prime 173 := by norm_num
private theorem pr347 : Nat.Prime 347 := by norm_num
private theorem pr360187 : Nat.Prime 360187 := certify 2 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨173,pr173⟩,⟨347,pr347⟩] (by decide +kernel)
private theorem pr363889 : Nat.Prime 363889 := certify 13 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨19,pr19⟩] (by decide +kernel)
private theorem pr368089 : Nat.Prime 368089 := certify 11 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨313,pr313⟩] (by decide +kernel)
private theorem pr368551 : Nat.Prime 368551 := certify 7 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩] (by decide +kernel)
private theorem pr376891 : Nat.Prime 376891 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨739,pr739⟩] (by decide +kernel)
private theorem pr377011 : Nat.Prime 377011 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨59,pr59⟩,⟨71,pr71⟩] (by decide +kernel)
private theorem pr7823 : Nat.Prime 7823 := by norm_num
private theorem pr391151 : Nat.Prime 391151 := certify 13 19 [⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7823,pr7823⟩] (by decide +kernel)
private theorem pr398581 : Nat.Prime 398581 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨73,pr73⟩] (by decide +kernel)
private theorem pr2069 : Nat.Prime 2069 := by norm_num
private theorem pr422077 : Nat.Prime 422077 := certify 2 19 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨2069,pr2069⟩] (by decide +kernel)
private theorem pr179 : Nat.Prime 179 := by norm_num
private theorem pr456451 : Nat.Prime 456451 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨179,pr179⟩] (by decide +kernel)
private theorem pr677 : Nat.Prime 677 := by norm_num
private theorem pr459007 : Nat.Prime 459007 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨113,pr113⟩,⟨677,pr677⟩] (by decide +kernel)
private theorem pr492103 : Nat.Prime 492103 := certify 23 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨701,pr701⟩] (by decide +kernel)
private theorem pr743 : Nat.Prime 743 := by norm_num
private theorem pr552793 : Nat.Prime 552793 := certify 5 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨31,pr31⟩,⟨743,pr743⟩] (by decide +kernel)
private theorem pr555589 : Nat.Prime 555589 := certify 2 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨23,pr23⟩,⟨61,pr61⟩] (by decide +kernel)
private theorem pr570001 : Nat.Prime 570001 := certify 28 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨19,pr19⟩] (by decide +kernel)
private theorem pr579883 : Nat.Prime 579883 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨127,pr127⟩,⟨761,pr761⟩] (by decide +kernel)
private theorem pr773 : Nat.Prime 773 := by norm_num
private theorem pr598303 : Nat.Prime 598303 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨43,pr43⟩,⟨773,pr773⟩] (by decide +kernel)
private theorem pr650869 : Nat.Prime 650869 := certify 6 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨73,pr73⟩,⟨743,pr743⟩] (by decide +kernel)
private theorem pr827 : Nat.Prime 827 := by norm_num
private theorem pr684757 : Nat.Prime 684757 := certify 5 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨23,pr23⟩,⟨827,pr827⟩] (by decide +kernel)
private theorem pr241 : Nat.Prime 241 := by norm_num
private theorem pr698419 : Nat.Prime 698419 := certify 3 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨23,pr23⟩,⟨241,pr241⟩] (by decide +kernel)
private theorem pr839 : Nat.Prime 839 := by norm_num
private theorem pr704761 : Nat.Prime 704761 := certify 19 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨839,pr839⟩] (by decide +kernel)
private theorem pr421 : Nat.Prime 421 := by norm_num
private theorem pr732541 : Nat.Prime 732541 := certify 10 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨29,pr29⟩,⟨421,pr421⟩] (by decide +kernel)
private theorem pr733591 : Nat.Prime 733591 := certify 6 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨19,pr19⟩] (by decide +kernel)
private theorem pr857 : Nat.Prime 857 := by norm_num
private theorem pr735307 : Nat.Prime 735307 := certify 5 20 [⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨13,pr13⟩,⟨857,pr857⟩] (by decide +kernel)
private theorem pr797161 : Nat.Prime 797161 := certify 17 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨73,pr73⟩] (by decide +kernel)
private theorem pr830833 : Nat.Prime 830833 := certify 15 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨911,pr911⟩] (by decide +kernel)
private theorem pr863497 : Nat.Prime 863497 := certify 5 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨67,pr67⟩,⟨179,pr179⟩] (by decide +kernel)
private theorem pr915769 : Nat.Prime 915769 := certify 11 20 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨23,pr23⟩,⟨79,pr79⟩] (by decide +kernel)
private theorem pr1155061 : Nat.Prime 1155061 := certify 2 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨23,pr23⟩,⟨31,pr31⟩] (by decide +kernel)
private theorem pr1177507 : Nat.Prime 1177507 := certify 2 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨19,pr19⟩,⟨313,pr313⟩] (by decide +kernel)
private theorem pr1091 : Nat.Prime 1091 := by norm_num
private theorem pr1191373 : Nat.Prime 1191373 := certify 6 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨1091,pr1091⟩] (by decide +kernel)
private theorem pr1097 : Nat.Prime 1097 := by norm_num
private theorem pr1204507 : Nat.Prime 1204507 := certify 5 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨61,pr61⟩,⟨1097,pr1097⟩] (by decide +kernel)
private theorem pr1163 : Nat.Prime 1163 := by norm_num
private theorem pr1353733 : Nat.Prime 1353733 := certify 5 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨97,pr97⟩,⟨1163,pr1163⟩] (by decide +kernel)
private theorem pr1181 : Nat.Prime 1181 := by norm_num
private theorem pr1395943 : Nat.Prime 1395943 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨197,pr197⟩,⟨1181,pr1181⟩] (by decide +kernel)
private theorem pr1193 : Nat.Prime 1193 := by norm_num
private theorem pr1424443 : Nat.Prime 1424443 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨199,pr199⟩,⟨1193,pr1193⟩] (by decide +kernel)
private theorem pr1217 : Nat.Prime 1217 := by norm_num
private theorem pr1482307 : Nat.Prime 1482307 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨29,pr29⟩,⟨1217,pr1217⟩] (by decide +kernel)
private theorem pr1873 : Nat.Prime 1873 := by norm_num
private theorem pr1505893 : Nat.Prime 1505893 := certify 2 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨67,pr67⟩,⟨1873,pr1873⟩] (by decide +kernel)
private theorem pr733 : Nat.Prime 733 := by norm_num
private theorem pr1609669 : Nat.Prime 1609669 := certify 6 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨61,pr61⟩,⟨733,pr733⟩] (by decide +kernel)
private theorem pr1664569 : Nat.Prime 1664569 := certify 17 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨61,pr61⟩,⟨379,pr379⟩] (by decide +kernel)
private theorem pr1806113 : Nat.Prime 1806113 := certify 3 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨733,pr733⟩] (by decide +kernel)
private theorem pr1830181 : Nat.Prime 1830181 := certify 10 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨47,pr47⟩,⟨59,pr59⟩] (by decide +kernel)
private theorem pr89 : Nat.Prime 89 := by norm_num
private theorem pr1856719 : Nat.Prime 1856719 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨19,pr19⟩,⟨61,pr61⟩,⟨89,pr89⟩] (by decide +kernel)
private theorem pr1373 : Nat.Prime 1373 := by norm_num
private theorem pr1886503 : Nat.Prime 1886503 := certify 3 21 [⟨2,pr2⟩,⟨3,pr3⟩,⟨229,pr229⟩,⟨1373,pr1373⟩] (by decide +kernel)
private theorem pr1427 : Nat.Prime 1427 := by norm_num
private theorem pr2037757 : Nat.Prime 2037757 := certify 13 21 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨17,pr17⟩,⟨1427,pr1427⟩] (by decide +kernel)
private theorem pr2149687 : Nat.Prime 2149687 := certify 11 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨11,pr11⟩,⟨47,pr47⟩] (by decide +kernel)
private theorem pr593 : Nat.Prime 593 := by norm_num
private theorem pr2188171 : Nat.Prime 2188171 := certify 2 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨41,pr41⟩,⟨593,pr593⟩] (by decide +kernel)
private theorem pr1487 : Nat.Prime 1487 := by norm_num
private theorem pr2212657 : Nat.Prime 2212657 := certify 7 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨31,pr31⟩,⟨1487,pr1487⟩] (by decide +kernel)
private theorem pr1559 : Nat.Prime 1559 := by norm_num
private theorem pr2432041 : Nat.Prime 2432041 := certify 7 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨1559,pr1559⟩] (by decide +kernel)
private theorem pr1583 : Nat.Prime 1583 := by norm_num
private theorem pr2507473 : Nat.Prime 2507473 := certify 5 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨1583,pr1583⟩] (by decide +kernel)
private theorem pr1709 : Nat.Prime 1709 := by norm_num
private theorem pr2922391 : Nat.Prime 2922391 := certify 17 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨1709,pr1709⟩] (by decide +kernel)
private theorem pr1811 : Nat.Prime 1811 := by norm_num
private theorem pr3281533 : Nat.Prime 3281533 := certify 6 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨151,pr151⟩,⟨1811,pr1811⟩] (by decide +kernel)
private theorem pr3500201 : Nat.Prime 3500201 := certify 3 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨37,pr37⟩,⟨43,pr43⟩] (by decide +kernel)
private theorem pr5229043 : Nat.Prime 5229043 := certify 26 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨61,pr61⟩,⟨157,pr157⟩] (by decide +kernel)
private theorem pr17327 : Nat.Prime 17327 := by norm_num
private theorem pr5336717 : Nat.Prime 5336717 := certify 3 23 [⟨2,pr2⟩,⟨2,pr2⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨17327,pr17327⟩] (by decide +kernel)
private theorem pr5471551 : Nat.Prime 5471551 := certify 7 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨193,pr193⟩] (by decide +kernel)
private theorem pr2729 : Nat.Prime 2729 := by norm_num
private theorem pr7450171 : Nat.Prime 7450171 := certify 3 23 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨2729,pr2729⟩] (by decide +kernel)
private theorem pr2969 : Nat.Prime 2969 := by norm_num
private theorem pr8817931 : Nat.Prime 8817931 := certify 13 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨2969,pr2969⟩] (by decide +kernel)
private theorem pr3011 : Nat.Prime 3011 := by norm_num
private theorem pr9069133 : Nat.Prime 9069133 := certify 6 24 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨251,pr251⟩,⟨3011,pr3011⟩] (by decide +kernel)
private theorem pr49201 : Nat.Prime 49201 := by norm_num
private theorem pr10332211 : Nat.Prime 10332211 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨49201,pr49201⟩] (by decide +kernel)
private theorem pr2243 : Nat.Prime 2243 := by norm_num
private theorem pr11493133 : Nat.Prime 11493133 := certify 5 24 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨61,pr61⟩,⟨2243,pr2243⟩] (by decide +kernel)
private theorem pr12490921 : Nat.Prime 12490921 := certify 31 24 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨17,pr17⟩,⟨157,pr157⟩] (by decide +kernel)
private theorem pr13080043 : Nat.Prime 13080043 := certify 2 24 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨263,pr263⟩,⟨307,pr307⟩] (by decide +kernel)
private theorem pr13097927 : Nat.Prime 13097927 := certify 5 24 [⟨2,pr2⟩,⟨37,pr37⟩,⟨263,pr263⟩,⟨673,pr673⟩] (by decide +kernel)
private theorem pr25646167 : Nat.Prime 25646167 := certify 3 25 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨17,pr17⟩,⟨307,pr307⟩] (by decide +kernel)
private theorem pr28792661 : Nat.Prime 28792661 := certify 2 25 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨37,pr37⟩,⟨41,pr41⟩,⟨73,pr73⟩] (by decide +kernel)
private theorem pr3121 : Nat.Prime 3121 := by norm_num
private theorem pr39449441 : Nat.Prime 39449441 := certify 7 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨79,pr79⟩,⟨3121,pr3121⟩] (by decide +kernel)
private theorem pr6761 : Nat.Prime 6761 := by norm_num
private theorem pr45717883 : Nat.Prime 45717883 := certify 3 26 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨23,pr23⟩,⟨6761,pr6761⟩] (by decide +kernel)
private theorem pr48037081 : Nat.Prime 48037081 := certify 17 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨53,pr53⟩,⟨83,pr83⟩] (by decide +kernel)
private theorem pr9403 : Nat.Prime 9403 := by norm_num
private theorem pr282091 : Nat.Prime 282091 := certify 3 19 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨9403,pr9403⟩] (by decide +kernel)
private theorem pr62060021 : Nat.Prime 62060021 := certify 2 26 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨282091,pr282091⟩] (by decide +kernel)
private theorem pr3109 : Nat.Prime 3109 := by norm_num
private theorem pr88009573 : Nat.Prime 88009573 := certify 17 27 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨337,pr337⟩,⟨3109,pr3109⟩] (by decide +kernel)
private theorem pr51853 : Nat.Prime 51853 := by norm_num
private theorem pr93853931 : Nat.Prime 93853931 := certify 2 27 [⟨2,pr2⟩,⟨5,pr5⟩,⟨181,pr181⟩,⟨51853,pr51853⟩] (by decide +kernel)
private theorem pr13553 : Nat.Prime 13553 := by norm_num
private theorem pr183697363 : Nat.Prime 183697363 := certify 5 28 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨251,pr251⟩,⟨13553,pr13553⟩] (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := by norm_num
private theorem pr262209281 : Nat.Prime 262209281 := certify 3 28 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨127,pr127⟩,⟨1613,pr1613⟩] (by decide +kernel)
private theorem pr443 : Nat.Prime 443 := by norm_num
private theorem pr398137391 : Nat.Prime 398137391 := certify 7 29 [⟨2,pr2⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨37,pr37⟩,⟨347,pr347⟩,⟨443,pr443⟩] (by decide +kernel)
private theorem pr917087137 : Nat.Prime 917087137 := certify 5 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨7,pr7⟩,⟨19,pr19⟩,⟨31,pr31⟩,⟨331,pr331⟩] (by decide +kernel)
private theorem pr996397201 : Nat.Prime 996397201 := certify 11 30 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨67,pr67⟩] (by decide +kernel)
private theorem pr1001523179 : Nat.Prime 1001523179 := certify 2 30 [⟨2,pr2⟩,⟨23,pr23⟩,⟨29,pr29⟩,⟨37,pr37⟩,⟨103,pr103⟩,⟨197,pr197⟩] (by decide +kernel)
private theorem pr149 : Nat.Prime 149 := by norm_num
private theorem pr1394714501 : Nat.Prime 1394714501 := certify 2 31 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨97,pr97⟩,⟨149,pr149⟩,⟨193,pr193⟩] (by decide +kernel)
private theorem pr227 : Nat.Prime 227 := by norm_num
private theorem pr5153 : Nat.Prime 5153 := by norm_num
private theorem pr2666986681 : Nat.Prime 2666986681 := certify 11 32 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨19,pr19⟩,⟨227,pr227⟩,⟨5153,pr5153⟩] (by decide +kernel)
private theorem pr31847 : Nat.Prime 31847 := by norm_num
private theorem pr2767631689 : Nat.Prime 2767631689 := certify 29 32 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨17,pr17⟩,⟨71,pr71⟩,⟨31847,pr31847⟩] (by decide +kernel)
private theorem pr12936304421 : Nat.Prime 12936304421 := certify 2 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨13,pr13⟩,⟨41,pr41⟩,⟨277,pr277⟩,⟨337,pr337⟩] (by decide +kernel)
private theorem pr16148168401 : Nat.Prime 16148168401 := certify 22 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨19,pr19⟩,⟨43,pr43⟩,⟨181,pr181⟩] (by decide +kernel)
private theorem pr359 : Nat.Prime 359 := by norm_num
private theorem pr4957 : Nat.Prime 4957 := by norm_num
private theorem pr16656709681 : Nat.Prime 16656709681 := certify 14 34 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨13,pr13⟩,⟨359,pr359⟩,⟨4957,pr4957⟩] (by decide +kernel)
private theorem pr557 : Nat.Prime 557 := by norm_num
private theorem pr37226181521 : Nat.Prime 37226181521 := certify 15 36 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨173,pr173⟩,⟨439,pr439⟩,⟨557,pr557⟩] (by decide +kernel)
private theorem pr4177 : Nat.Prime 4177 := by norm_num
private theorem pr43713558101 : Nat.Prime 43713558101 := certify 2 36 [⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨229,pr229⟩,⟨457,pr457⟩,⟨4177,pr4177⟩] (by decide +kernel)
private theorem pr52379047267 : Nat.Prime 52379047267 := certify 2 36 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨31,pr31⟩,⟨61,pr61⟩,⟨97,pr97⟩,⟨523,pr523⟩] (by decide +kernel)
private theorem pr96427561501 : Nat.Prime 96427561501 := certify 2 37 [⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨17,pr17⟩,⟨31,pr31⟩,⟨73,pr73⟩,⟨557,pr557⟩] (by decide +kernel)
private theorem pr563 : Nat.Prime 563 := by norm_num
private theorem pr100648118041 : Nat.Prime 100648118041 := certify 17 37 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨29,pr29⟩,⟨47,pr47⟩,⟨563,pr563⟩,⟨1093,pr1093⟩] (by decide +kernel)
private theorem pr7321 : Nat.Prime 7321 := by norm_num
private theorem pr17911 : Nat.Prime 17911 := by norm_num
private theorem pr6304673 : Nat.Prime 6304673 := certify 3 23 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨11,pr11⟩,⟨17911,pr17911⟩] (by decide +kernel)
private theorem pr50544702849929377 : Nat.Prime 50544702849929377 := certify 5 56 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨11,pr11⟩,⟨17,pr17⟩,⟨61,pr61⟩,⟨7321,pr7321⟩,⟨6304673,pr6304673⟩] (by decide +kernel)
set_option maxHeartbeats 2000000 in
private def primeTable : Directory :=
  (.node ⟨15217,pr15217⟩ (.node ⟨787,pr787⟩ (.node ⟨263,pr263⟩ (.node ⟨83,pr83⟩ (.node ⟨41,pr41⟩ (.node ⟨19,pr19⟩ (.node ⟨11,pr11⟩ (.node ⟨7,pr7⟩ (.node ⟨5,pr5⟩ .nil .nil) .nil) (.node ⟨17,pr17⟩ (.node ⟨13,pr13⟩ .nil .nil) .nil)) (.node ⟨31,pr31⟩ (.node ⟨29,pr29⟩ (.node ⟨23,pr23⟩ .nil .nil) .nil) (.node ⟨37,pr37⟩ .nil .nil))) (.node ⟨61,pr61⟩ (.node ⟨53,pr53⟩ (.node ⟨47,pr47⟩ (.node ⟨43,pr43⟩ .nil .nil) .nil) (.node ⟨59,pr59⟩ .nil .nil)) (.node ⟨73,pr73⟩ (.node ⟨71,pr71⟩ (.node ⟨67,pr67⟩ .nil .nil) .nil) (.node ⟨79,pr79⟩ .nil .nil)))) (.node ⟨157,pr157⟩ (.node ⟨127,pr127⟩ (.node ⟨107,pr107⟩ (.node ⟨103,pr103⟩ (.node ⟨97,pr97⟩ .nil .nil) .nil) (.node ⟨113,pr113⟩ (.node ⟨109,pr109⟩ .nil .nil) .nil)) (.node ⟨139,pr139⟩ (.node ⟨137,pr137⟩ (.node ⟨131,pr131⟩ .nil .nil) .nil) (.node ⟨151,pr151⟩ .nil .nil))) (.node ⟨197,pr197⟩ (.node ⟨191,pr191⟩ (.node ⟨181,pr181⟩ (.node ⟨163,pr163⟩ .nil .nil) .nil) (.node ⟨193,pr193⟩ .nil .nil)) (.node ⟨229,pr229⟩ (.node ⟨211,pr211⟩ (.node ⟨199,pr199⟩ .nil .nil) .nil) (.node ⟨251,pr251⟩ .nil .nil))))) (.node ⟨499,pr499⟩ (.node ⟨397,pr397⟩ (.node ⟨331,pr331⟩ (.node ⟨283,pr283⟩ (.node ⟨277,pr277⟩ (.node ⟨271,pr271⟩ .nil .nil) .nil) (.node ⟨313,pr313⟩ (.node ⟨307,pr307⟩ .nil .nil) .nil)) (.node ⟨373,pr373⟩ (.node ⟨367,pr367⟩ (.node ⟨337,pr337⟩ .nil .nil) .nil) (.node ⟨379,pr379⟩ .nil .nil))) (.node ⟨439,pr439⟩ (.node ⟨431,pr431⟩ (.node ⟨419,pr419⟩ (.node ⟨409,pr409⟩ .nil .nil) .nil) (.node ⟨433,pr433⟩ .nil .nil)) (.node ⟨467,pr467⟩ (.node ⟨463,pr463⟩ (.node ⟨457,pr457⟩ .nil .nil) .nil) (.node ⟨487,pr487⟩ .nil .nil)))) (.node ⟨631,pr631⟩ (.node ⟨599,pr599⟩ (.node ⟨569,pr569⟩ (.node ⟨547,pr547⟩ (.node ⟨523,pr523⟩ .nil .nil) .nil) (.node ⟨577,pr577⟩ (.node ⟨571,pr571⟩ .nil .nil) .nil)) (.node ⟨613,pr613⟩ (.node ⟨607,pr607⟩ (.node ⟨601,pr601⟩ .nil .nil) .nil) (.node ⟨619,pr619⟩ .nil .nil))) (.node ⟨691,pr691⟩ (.node ⟨673,pr673⟩ (.node ⟨661,pr661⟩ (.node ⟨643,pr643⟩ .nil .nil) .nil) (.node ⟨683,pr683⟩ .nil .nil)) (.node ⟨757,pr757⟩ (.node ⟨751,pr751⟩ (.node ⟨701,pr701⟩ .nil .nil) .nil) (.node ⟨761,pr761⟩ .nil .nil)))))) (.node ⟨3851,pr3851⟩ (.node ⟨1783,pr1783⟩ (.node ⟨1123,pr1123⟩ (.node ⟨983,pr983⟩ (.node ⟨859,pr859⟩ (.node ⟨823,pr823⟩ (.node ⟨811,pr811⟩ .nil .nil) .nil) (.node ⟨937,pr937⟩ (.node ⟨911,pr911⟩ .nil .nil) .nil)) (.node ⟨1063,pr1063⟩ (.node ⟨997,pr997⟩ (.node ⟨991,pr991⟩ .nil .nil) .nil) (.node ⟨1093,pr1093⟩ .nil .nil))) (.node ⟨1579,pr1579⟩ (.node ⟨1327,pr1327⟩ (.node ⟨1291,pr1291⟩ (.node ⟨1171,pr1171⟩ .nil .nil) .nil) (.node ⟨1459,pr1459⟩ .nil .nil)) (.node ⟨1723,pr1723⟩ (.node ⟨1699,pr1699⟩ (.node ⟨1597,pr1597⟩ .nil .nil) .nil) (.node ⟨1753,pr1753⟩ .nil .nil)))) (.node ⟨3019,pr3019⟩ (.node ⟨2143,pr2143⟩ (.node ⟨1871,pr1871⟩ (.node ⟨1861,pr1861⟩ (.node ⟨1801,pr1801⟩ .nil .nil) .nil) (.node ⟨2053,pr2053⟩ (.node ⟨2017,pr2017⟩ .nil .nil) .nil)) (.node ⟨2801,pr2801⟩ (.node ⟨2797,pr2797⟩ (.node ⟨2677,pr2677⟩ .nil .nil) .nil) (.node ⟨2857,pr2857⟩ .nil .nil))) (.node ⟨3491,pr3491⟩ (.node ⟨3331,pr3331⟩ (.node ⟨3253,pr3253⟩ (.node ⟨3169,pr3169⟩ .nil .nil) .nil) (.node ⟨3463,pr3463⟩ .nil .nil)) (.node ⟨3673,pr3673⟩ (.node ⟨3571,pr3571⟩ (.node ⟨3541,pr3541⟩ .nil .nil) .nil) (.node ⟨3769,pr3769⟩ .nil .nil))))) (.node ⟨7789,pr7789⟩ (.node ⟨5581,pr5581⟩ (.node ⟨5107,pr5107⟩ (.node ⟨4603,pr4603⟩ (.node ⟨4561,pr4561⟩ (.node ⟨4243,pr4243⟩ .nil .nil) .nil) (.node ⟨4801,pr4801⟩ (.node ⟨4733,pr4733⟩ .nil .nil) .nil)) (.node ⟨5419,pr5419⟩ (.node ⟨5233,pr5233⟩ (.node ⟨5113,pr5113⟩ .nil .nil) .nil) (.node ⟨5503,pr5503⟩ .nil .nil))) (.node ⟨6619,pr6619⟩ (.node ⟨6343,pr6343⟩ (.node ⟨5851,pr5851⟩ (.node ⟨5839,pr5839⟩ .nil .nil) .nil) (.node ⟨6577,pr6577⟩ .nil .nil)) (.node ⟨7027,pr7027⟩ (.node ⟨6991,pr6991⟩ (.node ⟨6733,pr6733⟩ .nil .nil) .nil) (.node ⟨7621,pr7621⟩ .nil .nil)))) (.node ⟨10243,pr10243⟩ (.node ⟨9277,pr9277⟩ (.node ⟨8287,pr8287⟩ (.node ⟨8269,pr8269⟩ (.node ⟨8011,pr8011⟩ .nil .nil) .nil) (.node ⟨8951,pr8951⟩ (.node ⟨8389,pr8389⟩ .nil .nil) .nil)) (.node ⟨9631,pr9631⟩ (.node ⟨9463,pr9463⟩ (.node ⟨9439,pr9439⟩ .nil .nil) .nil) (.node ⟨9967,pr9967⟩ .nil .nil))) (.node ⟨13537,pr13537⟩ (.node ⟨11503,pr11503⟩ (.node ⟨11317,pr11317⟩ (.node ⟨10303,pr10303⟩ .nil .nil) .nil) (.node ⟨13267,pr13267⟩ .nil .nil)) (.node ⟨14401,pr14401⟩ (.node ⟨14009,pr14009⟩ (.node ⟨13963,pr13963⟩ .nil .nil) .nil) (.node ⟨14713,pr14713⟩ .nil .nil))))))) (.node ⟨377011,pr377011⟩ (.node ⟨80167,pr80167⟩ (.node ⟨33457,pr33457⟩ (.node ⟨24571,pr24571⟩ (.node ⟨19441,pr19441⟩ (.node ⟨16651,pr16651⟩ (.node ⟨16333,pr16333⟩ (.node ⟨15797,pr15797⟩ .nil .nil) .nil) (.node ⟨17923,pr17923⟩ (.node ⟨17293,pr17293⟩ .nil .nil) .nil)) (.node ⟨23029,pr23029⟩ (.node ⟨21673,pr21673⟩ (.node ⟨19501,pr19501⟩ .nil .nil) .nil) (.node ⟨23971,pr23971⟩ .nil .nil))) (.node ⟨28057,pr28057⟩ (.node ⟨26893,pr26893⟩ (.node ⟨26881,pr26881⟩ (.node ⟨26041,pr26041⟩ .nil .nil) .nil) (.node ⟨27337,pr27337⟩ .nil .nil)) (.node ⟨30941,pr30941⟩ (.node ⟨30103,pr30103⟩ (.node ⟨28099,pr28099⟩ .nil .nil) .nil) (.node ⟨31081,pr31081⟩ .nil .nil)))) (.node ⟨59221,pr59221⟩ (.node ⟨41149,pr41149⟩ (.node ⟨37951,pr37951⟩ (.node ⟨35401,pr35401⟩ (.node ⟨34511,pr34511⟩ .nil .nil) .nil) (.node ⟨40897,pr40897⟩ (.node ⟨39217,pr39217⟩ .nil .nil) .nil)) (.node ⟨55897,pr55897⟩ (.node ⟨51343,pr51343⟩ (.node ⟨45319,pr45319⟩ .nil .nil) .nil) (.node ⟨58789,pr58789⟩ .nil .nil))) (.node ⟨68743,pr68743⟩ (.node ⟨65353,pr65353⟩ (.node ⟨60589,pr60589⟩ (.node ⟨59467,pr59467⟩ .nil .nil) .nil) (.node ⟨66739,pr66739⟩ .nil .nil)) (.node ⟨70841,pr70841⟩ (.node ⟨70423,pr70423⟩ (.node ⟨70123,pr70123⟩ .nil .nil) .nil) (.node ⟨78787,pr78787⟩ .nil .nil))))) (.node ⟨199807,pr199807⟩ (.node ⟨148483,pr148483⟩ (.node ⟨125539,pr125539⟩ (.node ⟨96493,pr96493⟩ (.node ⟨88741,pr88741⟩ (.node ⟨86143,pr86143⟩ .nil .nil) .nil) (.node ⟨118801,pr118801⟩ (.node ⟨104281,pr104281⟩ .nil .nil) .nil)) (.node ⟨145861,pr145861⟩ (.node ⟨142591,pr142591⟩ (.node ⟨136501,pr136501⟩ .nil .nil) .nil) (.node ⟨147073,pr147073⟩ .nil .nil))) (.node ⟨160969,pr160969⟩ (.node ⟨158071,pr158071⟩ (.node ⟨154543,pr154543⟩ (.node ⟨151201,pr151201⟩ .nil .nil) .nil) (.node ⟨158341,pr158341⟩ .nil .nil)) (.node ⟨176419,pr176419⟩ (.node ⟨175897,pr175897⟩ (.node ⟨171559,pr171559⟩ .nil .nil) .nil) (.node ⟨187963,pr187963⟩ .nil .nil)))) (.node ⟨293459,pr293459⟩ (.node ⟨246247,pr246247⟩ (.node ⟨226201,pr226201⟩ (.node ⟨215953,pr215953⟩ (.node ⟨201451,pr201451⟩ .nil .nil) .nil) (.node ⟨241393,pr241393⟩ (.node ⟨235003,pr235003⟩ .nil .nil) .nil)) (.node ⟨292561,pr292561⟩ (.node ⟨283813,pr283813⟩ (.node ⟨260191,pr260191⟩ .nil .nil) .nil) (.node ⟨292969,pr292969⟩ .nil .nil))) (.node ⟨360187,pr360187⟩ (.node ⟨347821,pr347821⟩ (.node ⟨331579,pr331579⟩ (.node ⟨313549,pr313549⟩ .nil .nil) .nil) (.node ⟨350983,pr350983⟩ .nil .nil)) (.node ⟨368551,pr368551⟩ (.node ⟨368089,pr368089⟩ (.node ⟨363889,pr363889⟩ .nil .nil) .nil) (.node ⟨376891,pr376891⟩ .nil .nil)))))) (.node ⟨2432041,pr2432041⟩ (.node ⟨863497,pr863497⟩ (.node ⟨598303,pr598303⟩ (.node ⟨492103,pr492103⟩ (.node ⟨422077,pr422077⟩ (.node ⟨398581,pr398581⟩ (.node ⟨391151,pr391151⟩ .nil .nil) .nil) (.node ⟨459007,pr459007⟩ (.node ⟨456451,pr456451⟩ .nil .nil) .nil)) (.node ⟨570001,pr570001⟩ (.node ⟨555589,pr555589⟩ (.node ⟨552793,pr552793⟩ .nil .nil) .nil) (.node ⟨579883,pr579883⟩ .nil .nil))) (.node ⟨732541,pr732541⟩ (.node ⟨698419,pr698419⟩ (.node ⟨684757,pr684757⟩ (.node ⟨650869,pr650869⟩ .nil .nil) .nil) (.node ⟨704761,pr704761⟩ .nil .nil)) (.node ⟨797161,pr797161⟩ (.node ⟨735307,pr735307⟩ (.node ⟨733591,pr733591⟩ .nil .nil) .nil) (.node ⟨830833,pr830833⟩ .nil .nil)))) (.node ⟨1609669,pr1609669⟩ (.node ⟨1353733,pr1353733⟩ (.node ⟨1177507,pr1177507⟩ (.node ⟨1155061,pr1155061⟩ (.node ⟨915769,pr915769⟩ .nil .nil) .nil) (.node ⟨1204507,pr1204507⟩ (.node ⟨1191373,pr1191373⟩ .nil .nil) .nil)) (.node ⟨1482307,pr1482307⟩ (.node ⟨1424443,pr1424443⟩ (.node ⟨1395943,pr1395943⟩ .nil .nil) .nil) (.node ⟨1505893,pr1505893⟩ .nil .nil))) (.node ⟨1886503,pr1886503⟩ (.node ⟨1830181,pr1830181⟩ (.node ⟨1806113,pr1806113⟩ (.node ⟨1664569,pr1664569⟩ .nil .nil) .nil) (.node ⟨1856719,pr1856719⟩ .nil .nil)) (.node ⟨2188171,pr2188171⟩ (.node ⟨2149687,pr2149687⟩ (.node ⟨2037757,pr2037757⟩ .nil .nil) .nil) (.node ⟨2212657,pr2212657⟩ .nil .nil))))) (.node ⟨62060021,pr62060021⟩ (.node ⟨10332211,pr10332211⟩ (.node ⟨5336717,pr5336717⟩ (.node ⟨3281533,pr3281533⟩ (.node ⟨2922391,pr2922391⟩ (.node ⟨2507473,pr2507473⟩ .nil .nil) .nil) (.node ⟨5229043,pr5229043⟩ (.node ⟨3500201,pr3500201⟩ .nil .nil) .nil)) (.node ⟨8817931,pr8817931⟩ (.node ⟨7450171,pr7450171⟩ (.node ⟨5471551,pr5471551⟩ .nil .nil) .nil) (.node ⟨9069133,pr9069133⟩ .nil .nil))) (.node ⟨25646167,pr25646167⟩ (.node ⟨13080043,pr13080043⟩ (.node ⟨12490921,pr12490921⟩ (.node ⟨11493133,pr11493133⟩ .nil .nil) .nil) (.node ⟨13097927,pr13097927⟩ .nil .nil)) (.node ⟨45717883,pr45717883⟩ (.node ⟨39449441,pr39449441⟩ (.node ⟨28792661,pr28792661⟩ .nil .nil) .nil) (.node ⟨48037081,pr48037081⟩ .nil .nil)))) (.node ⟨2767631689,pr2767631689⟩ (.node ⟨917087137,pr917087137⟩ (.node ⟨183697363,pr183697363⟩ (.node ⟨93853931,pr93853931⟩ (.node ⟨88009573,pr88009573⟩ .nil .nil) .nil) (.node ⟨398137391,pr398137391⟩ (.node ⟨262209281,pr262209281⟩ .nil .nil) .nil)) (.node ⟨1394714501,pr1394714501⟩ (.node ⟨1001523179,pr1001523179⟩ (.node ⟨996397201,pr996397201⟩ .nil .nil) .nil) (.node ⟨2666986681,pr2666986681⟩ .nil .nil))) (.node ⟨43713558101,pr43713558101⟩ (.node ⟨16656709681,pr16656709681⟩ (.node ⟨16148168401,pr16148168401⟩ (.node ⟨12936304421,pr12936304421⟩ .nil .nil) .nil) (.node ⟨37226181521,pr37226181521⟩ .nil .nil)) (.node ⟨100648118041,pr100648118041⟩ (.node ⟨96427561501,pr96427561501⟩ (.node ⟨52379047267,pr52379047267⟩ .nil .nil) .nil) (.node ⟨50544702849929377,pr50544702849929377⟩ .nil .nil))))))))
private def primeCheck (q : ℕ) := containsPrime q primeTable

private theorem primeCheck_sound {q : ℕ} (h : primeCheck q = true) : q.Prime :=
  containsPrime_sound h

private theorem force_prime {rs : List Row} {r : Row} {skip lo q : ℕ}
    (hr : r ∈ rs) (fixed : r.fixed = true) (qp : q.Prime) (ne2 : q ≠ 2)
    (fresh : q ∉ rs.map Row.prime) (hd : q ∣ geom r.prime r.exp)
    (later : ¬ (q < lo ∨ 7 ≤ rs.length) → Closed skip (rs ++ [⟨q,firstExp q,false⟩]) lo) :
    Closed skip rs lo := by
  intro f ps m
  have hrEq := (m.rows r hr).2.2.1 fixed
  have seen : q ∈ ps := by
    have link := m.support.factor r.prime (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r,hr,rfl⟩)))
      q qp ne2 (by simpa [hrEq] using hd)
    exact (List.mem_append.mp link).resolve_left fresh
  have qgood := m.remain q seen
  have hp : ¬ (q < lo ∨ 7 ≤ rs.length) := by
    have qlo := qgood.2.2.2.1
    have plen := List.length_pos_of_mem seen
    have ml := m.length
    omega
  apply later hp f (ps.erase q)
  have perm := List.perm_cons_erase seen
  refine ⟨?_, ?_, m.sorted.erase _, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact m.rows t ht
    · exact ⟨qp.two_le, qgood.2.2.2.2.1, by simp, qgood.2.2.2.2.2⟩
  · exact fun p hp => m.remain p (List.erase_subset hp)
  · have len := perm.length_eq
    simp only [List.length_cons] at len
    have ml := m.length
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have prod := (perm.map (fun p => primeRatio p (f p))).prod_eq
    simp only [List.map_cons, List.prod_cons] at prod
    simpa [knownRatio, tailRatio, List.map_append, mul_assoc, ← prod] using m.value
  · simpa [List.map_append, List.append_assoc] using m.support.perm (perm.append_left (rs.map Row.prime))

private def rise (rs : List Row) : ℕ :=
  let a := boundsFrac false rs
  (a.num-1)/(2*a.den-a.num) + 1

private inductive Tree where
  | single
  | sweep (k n : ℕ) (later : Tree)
  | high
  | low
  | exp (index : ℕ) (same higher : Tree)
  | prime (len : ℕ) (hit miss : Tree)
  | raise (len : ℕ) (later : Tree)
  | twin (i j : ℕ)
  | four (index : ℕ)
  | force (index q : ℕ) (later : Tree)
  | assume (index : ℕ)

private abbrev State := List Row × ℕ

private def check (skip : ℕ) (hyp : List State) : Tree → List Row → ℕ → Bool
  | .single, rs, p =>
      let l := boundsFrac false rs
      let h := boundsFrac true rs
      decide (rs.length = 6) && oneImpossible l.num l.den h.num h.den p
  | .sweep k n later, rs, p =>
      let l := boundsFrac false rs
      let h := boundsFrac true rs
      decide (rs.length = 5 ∧ p%2 = 1) &&
        scan (twoImpossible l.num l.den h.num h.den) k p n &&
        check skip hyp later rs (p+2*n)
  | .high, rs, _ => decide (2 * (boundsFrac false rs).den < (boundsFrac false rs).num)
  | .low, rs, p =>
      let b := (boundsFrac true rs).mul (tailFrac p (7-rs.length))
      decide (2 ≤ p ∧ p % 2 = 1 ∧ b.num < 2*b.den)
  | .exp i same higher, rs, p =>
      if h : i < rs.length then
        let r := rs[i]
        decide (r.fixed = false ∧ (r.prime % 4 = 3 → r.exp % 2 = 0)) &&
        check skip hyp same (rs.take i ++ {r with fixed := true} :: rs.drop (i+1)) p &&
        check skip hyp higher (rs.take i ++ {r with exp := r.exp+firstExp r.prime} :: rs.drop (i+1)) p
      else false
  | .prime len hit miss, rs, p =>
      let next := afterGap (p+1) len
      checkOddGap (firstOdd (p+1)) len && check skip hyp hit (rs ++ [⟨p,firstExp p,false⟩]) next &&
        check skip hyp miss rs next
  | .raise len later, rs, _ =>
      let cutoff := rise rs
      let next := afterGap cutoff len
      let b := (boundsFrac false rs).mul (limitFrac cutoff)
      decide (2 ≤ cutoff ∧ 2*b.den < b.num) &&
      checkOddGap (firstOdd cutoff) len && check skip hyp later rs next
  | .twin i j, rs, _ =>
      if hi : i < rs.length then
        if hj : j < rs.length then
          decide (rs[i].fixed = true ∧ rs[j].fixed = true ∧
            rs[i].prime ≠ rs[j].prime ∧
            (geom rs[i].prime rs[i].exp * geom rs[j].prime rs[j].exp) % 4 = 0)
        else false
      else false
  | .four i, rs, _ =>
      if h : i < rs.length then
        let r := rs[i]
        decide (r.fixed = true ∧ geom r.prime r.exp % 4 = 0)
      else false
  | .force i q later, rs, p =>
      if hi : i < rs.length then
        let r := rs[i]
        decide (r.fixed = true ∧ q ≠ 2 ∧ q ∉ rs.map Row.prime ∧ geom r.prime r.exp % q = 0) &&
        primeCheck q &&
        (decide (q < p ∨ 7 ≤ rs.length) ||
          check skip hyp later (rs ++ [⟨q,firstExp q,false⟩]) p)
      else false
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
    let b := (boundsFrac true rs).mul (tailFrac p (7-rs.length))
    obtain ⟨hl, ho, h⟩ : 2 ≤ p ∧ p % 2 = 1 ∧ b.num < 2*b.den :=
      of_decide_eq_true verified
    obtain ⟨pos1, val1⟩ := boundsFrac_sound m.rows true
    obtain ⟨pos2, val2⟩ := tailFrac_sound hl (7-rs.length)
    have h1 := Fraction.less (Nat.mul_pos pos1 pos2) h
    rw [Fraction.val_mul, val1, val2] at h1
    exact close_under hl ho h1 f ps m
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
    change 2 < lower rs * primeLimit cutoff at h
    have eq : primeLimit cutoff = 1 + (((cutoff-1 : ℕ) : ℚ)⁻¹) := by
      have hc' : (2 : ℚ) ≤ cutoff := by exact_mod_cast hc
      unfold primeLimit
      rw [Nat.cast_sub (by omega : 1 ≤ cutoff)]
      field_simp [show (cutoff : ℚ)-1 ≠ 0 by linarith]
      ring
    rw [eq] at h
    exact raise_floor hc h hg (ih ht) f ps m
  | twin i j =>
    simp only [check] at verified
    split at verified
    next hi =>
      split at verified
      next hj =>
        intro f ps m
        obtain ⟨fi, fj, ne, bad⟩ : rs[i].fixed = true ∧ rs[j].fixed = true ∧
            rs[i].prime ≠ rs[j].prime ∧
            (geom rs[i].prime rs[i].exp * geom rs[j].prime rs[j].exp) % 4 = 0 :=
          of_decide_eq_true verified
        have mi := List.getElem_mem (l := rs) hi
        have mj := List.getElem_mem (l := rs) hj
        have h := m.support.pair rs[i].prime
          (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨rs[i], mi, rfl⟩)))
          rs[j].prime (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨rs[j], mj, rfl⟩))) ne
        rw [(m.rows _ mi).2.2.1 fi, (m.rows _ mj).2.2.1 fj] at h
        exact h (Nat.dvd_of_mod_eq_zero bad)
      next _ => simp at verified
    next _ => simp at verified
  | four i =>
    simp only [check] at verified
    split at verified
    next hi =>
      obtain ⟨fixed, hd⟩ : rs[i].fixed = true ∧ geom rs[i].prime rs[i].exp % 4 = 0 :=
        of_decide_eq_true verified
      intro f ps m
      have row := List.getElem_mem (l := rs) hi
      have h := m.support.four rs[i].prime
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨rs[i], row, rfl⟩)))
      rw [(m.rows _ row).2.2.1 fixed] at h
      exact h (Nat.dvd_of_mod_eq_zero hd)
    next _ => simp at verified
  | force i q later ih =>
    simp only [check] at verified
    split at verified
    next hi =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at verified
      obtain ⟨⟨⟨fixed, ne2, fresh, hd⟩, prime⟩, later⟩ := verified
      exact force_prime (List.getElem_mem hi) fixed (primeCheck_sound prime) ne2 fresh
        (Nat.dvd_of_mod_eq_zero hd) (fun h => ih (later.resolve_left h))
    next _ => simp at verified
  | assume i =>
    exact assumptions _ (List.mem_of_getElem? (of_decide_eq_true verified))


private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem factor_from_geom {n p q : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ geom p (n.factorization p)) : q ∣ n := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at h
  exact (hq.dvd_mul.mp h).resolve_left (fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))

private theorem four_geom_impossible {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (hd : 4 ∣ geom p (n.factorization p)) : False := by
  have hh := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at hh
  have hn := Nat.odd_iff.mp odd
  omega

private theorem even_prime_exp {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hmod : p % 4 = 3) : Even (n.factorization p) := by
  by_contra he
  rw [Nat.even_iff] at he
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hfour (k : ℕ) : 4 ∣ ∑ i ∈ range (2*k), p^i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show 2*k+2 = (2*k+1)+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (Dvd.dvd.mul_left (by omega : 4 ∣ 1+p) _)
  have hEq : n.factorization p + 1 = 2 * ((n.factorization p + 1) / 2) := by omega
  apply four_geom_impossible perf odd hp
  rw [geom_eq]
  rw [hEq]
  exact hfour _

private theorem perfect_ratio {n : ℕ} (perf : Nat.Perfect n) :
    (∏ p ∈ n.primeFactors, primeRatio p (n.factorization p)) = 2 := by
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      primeRatio p (n.factorization p) =
          (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p := by
    rw [← sigma_primeRatio (Nat.prime_of_mem_primeFactors hp)]
    simp [sigma_one_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), geom_eq]
  calc
    _ = ∏ p ∈ n.primeFactors, (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p :=
      Finset.prod_congr rfl hs
    _ = (∑ d ∈ n.divisors, d : ℕ) / (n : ℚ) := by
      rw [Finset.prod_div_distrib, sigma_geom perf.2.ne', Nat.cast_prod]
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization perf.2.ne').symm
    _ = 2 := by
      rw [(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf]
      push_cast
      have hn : (n : ℚ) ≠ 0 := by exact_mod_cast perf.2.ne'
      field_simp


private theorem upper_model {n skip lo : ℕ} {rs : List Row}
    (perf : Nat.Perfect n) (odd : Odd n) (card : n.primeFactors.card = 7)
    (nd : (rs.map Row.prime).Nodup)
    (mem : ∀ r ∈ rs, r.prime ∈ n.primeFactors)
    (fits : ∀ r ∈ rs, r.Fits n.factorization)
    (skipAbsent : ∀ p ∈ n.primeFactors, p ∉ rs.map Row.prime → p ≠ skip)
    (floor : ∀ p ∈ n.primeFactors, p ∉ rs.map Row.prime → lo ≤ p)
    (checked : Closed skip rs lo) : False := by
  let known := (rs.map Row.prime).toFinset
  let rest := n.primeFactors \ known
  let ps := rest.sort
  have sub : known ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact mem r hr
  have klen : known.card = rs.length := by
    simp [known, List.toFinset_card_of_nodup nd]
  apply checked n.factorization ps
  refine ⟨fits, ?_, List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _), ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ rest := by simpa [ps] using hp
    obtain ⟨member, new⟩ := Finset.mem_sdiff.mp hp'
    have pp := Nat.prime_of_mem_primeFactors member
    have pd := Nat.dvd_of_mem_primeFactors member
    have pne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
    have pnew : p ∉ rs.map Row.prime := fun h => new (List.mem_toFinset.mpr h)
    have valid : ValidExp p (n.factorization p) := even_prime_exp perf odd
    have positive := pp.factorization_pos_of_dvd perf.2.ne' pd
    have lowerExp : firstExp p ≤ n.factorization p := by
      unfold firstExp
      split
      next h =>
        have he := Nat.even_iff.mp (valid h)
        omega
      next => omega
    exact ⟨pp, Nat.odd_iff.mp (pp.odd_of_ne_two pne2),
      skipAbsent p member pnew, floor p member pnew, lowerExp, valid⟩
  · have hlen : ps.length = 7 - rs.length := by
      simp [ps, rest, Finset.card_sdiff_of_subset sub, klen, card]
    have hle := Finset.card_le_card sub
    omega
  · have htail : tailRatio n.factorization ps =
        ∏ p ∈ rest, primeRatio p (n.factorization p) := by
      unfold tailRatio
      have conv := List.prod_toFinset (fun p => primeRatio p (n.factorization p))
        (Finset.sort_nodup (s := rest) (r := (· ≤ ·)))
      simpa [ps, Finset.sort_toFinset] using conv.symm
    have hknown : knownRatio n.factorization rs =
        ∏ p ∈ known, primeRatio p (n.factorization p) := by
      simpa [known, knownRatio, List.map_map, Function.comp_def] using
        (List.prod_toFinset (fun p => primeRatio p (n.factorization p)) nd).symm
    rw [htail, hknown, mul_comm]
    exact (Finset.prod_sdiff sub).trans (perfect_ratio perf)

  · have contains (p : ℕ) : p ∈ rs.map Row.prime ++ ps ↔ p ∈ n.primeFactors := by
      rw [List.mem_append]
      constructor
      · rintro (hk | hr)
        · exact sub (List.mem_toFinset.mpr hk)
        · have hh : p ∈ rest := by simpa [ps] using hr
          exact (Finset.mem_sdiff.mp hh).1
      · intro hp
        by_cases hk : p ∈ known
        · exact Or.inl (List.mem_toFinset.mp hk)
        · have hh : p ∈ rest := Finset.mem_sdiff.mpr ⟨hp, hk⟩
          exact Or.inr (by simpa [ps] using hh)
    constructor
    · intro p hp q qp ne2 hd
      exact (contains q).2 (Nat.mem_primeFactors.mpr ⟨qp,
        factor_from_geom perf ((contains p).1 hp) qp ne2 hd, perf.2.ne'⟩)
    · intro p hp
      exact four_geom_impossible perf odd ((contains p).1 hp)
    · intro p hp q hq ne hd
      have pi := (contains p).1 hp
      have qi : q ∈ n.primeFactors.erase p :=
        Finset.mem_erase.mpr ⟨Ne.symm ne, (contains q).1 hq⟩
      have h := hd.trans (mul_dvd_mul (dvd_refl (geom p (n.factorization p)))
        (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) qi))
      rw [Finset.mul_prod_erase _ (fun r => geom r (n.factorization r)) pi, ← sigma_geom perf.2.ne',
        (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at h
      have hn := Nat.odd_iff.mp odd
      omega

private def dict (i : ℕ) : ℕ :=
  let words : List ℕ := [
    1136632071285752644940859761006128219268895793341090393283963246529314012073036784108883885928546756858178714309200481923542097274700689363935989264933097052917068382735523485601167872811829574106645534133970394200085910011762244597441944985803412720686502030270319488989281252716281416908637551447079159076088036886345010237051426220601420800196435926424867033804768370503733857587239032590519541605514263869515533260440058010071492027667685314791777775636119531281407912681056561681555513102619333902672544720012629114351517715,
    205280805080590581219048328292618178270828789075306375871301368416060560648010230266375341532378133159492929853686382662733610066782551543559446174014841911164983335005501820791099682369948734533131641071663466313922596318606745960996020585648602892603597937922310659019848523400490269402507260794544336886314137436083942792899842093614034341382382679110315380410748346225827692779807896578466607308332577799105713386152571424437789666352991956111648373536054883602038987091403286975442179568639833119474008661882144936787665,
    17665768905142863086360764548783819064826872427961893236830581184664726629470057745057944583423022390376680467768880347117836783953999048807211793874436622793335078961274305355355857081818148981796962846850442905981871282270318896240689442218925487458451049556815896444623319399556346323849544680325696381219541525493887817067252944563473521356557562520891007622917427091536982530045860044445509553385431031644180402726933480161146462622385406149043801689340547808730971455141046006319940226569743565442546511400561372995518645,
    69419771121875780805963550058643527028946778869370446285322901828279173165787899861448394620057915512650968104820167334153627271946528546389590682851037800751696871303983766025787559084788338904744570168025840121240961621230439792305408161237456706453184481780067680100282744697014966167795261888413730170103032445873321549000997074242212872335334858904974574790493088817054735964743372259331981200735754939922405172300276224546379214918164904389104827349640679712117379288830692574625851716536021321517550107101808318987894887,
    953769479409057971149089890252452720744635160850040989298301992257151327476415894017346386587591550898341761095459038540489714796131626850675252646890056718400277016229899782028610078712525661883236689025971447465157985118663671047679151795174736111464886092133436093202222169475609437460352585425847442233828161959813823628111491789472861044565748474705119053255407531902340796544509006481895080919350349136497579516844669769275171316606553568509578056863540019455679521265936416082770965110279035174711781380237607755969613473,
    612244191318754028605759791623283032873816900631564478076697029402948450647169011014315031053079428474381382566759347103111624270558690039094738143446678485821216698998338703525919233290175430961981540522938365308365841103270935565473292137665306391455335539596774871332854032380013869011599934268236438158248952882861203837928392208960578907970680629411822112531075549737839566230421646226263118236830960980890649338077698874198210772602993108394989791188575446275594464934856911308035584602755734717699078735160749401799917965,
    414434832898550139205541032723457489859432820391992319161212275765105309816931443485919003785619409123548780204200804934767856209230821510528920118701789870202190694858104016902056699260563011908962510429408672028718393994147305857599978702286060671407881450254428271665352571589606843842558622044958572994406360366153971769818481612611686858576680090125367731558242748464215418596715121339170198026406713458580032429057948571844827239244964289223764218682774921782360651060005322767812855668423628799441529417789388454104245,
    310504647186710702323820854770844662303650581218630230734392469834451374345800397516628490709501474968444823344728135375892957486212222876439690886519904610799194993586225428961705305306324227595037622904309564948372857502591342113182361196919439402523863981855277420188518800579126973686277191114551392632637282725066676700387321351568804156301486920170129514374469290736648453620606423478604193029319197680813893662335397085400475468400323830438029803454037773321231410457510967374874271170960787018450168799550097411492806993,
    1359435336030203007337627724237243486639785819774154770815254609106794123828426182097137825934479819556312095172507157704625830025830568905919375795500865526035777663016857687545168429944174012720811834410810338800266014796893180291828503647734507065543766196590214474540549586137447019584243232745543651780478475667266551595059722121478313483876693959185623411709037663491913165625171461894921101606046440419747866469778415843840342305017416873531777576368470347056993658761633417012440789311979336589418061552145343017660711909,
    6580605430790992626953628567638382522093097048020239450142235931773603865984394305439769777045534902696774914716352417242801704471997055845737664029784555636445444004434488854286483257871028098876425085438359329568280996035925678500163903781210939895674887138074850415959907178248934887264859281507634056133935273308921974666354646389616509624819870470809670452544155239471909597592453088062607869161520472050253412045784411642158066954312937726249363690917560083499389887412201335655686199289360709205286680412581431256251711,
    4651603754954720012810547828157843324824464924428127661285324128855291085665364774091992910234506005889519312046728917316221196185607931206118546272973792422409003576373187582366603222686330125887538898758509987690157720784583142728112974033817]
  ((words.getD (i/32) 0) >>> ((i%32)*56)) % 72057594037927936

/- Compact postfix notation for the branching certificates. The stack
   always contains ordinary Trees. Bits are consumed least significant
   first. The codes 00 and 01 mean low and exponent split. The remaining
   three-bit codes are 010/110 for raise/prime, 011 for a forced factor,
   and 111 for a sweep or a special node. Gap lengths below 7 take three
   bits. The dictionary only helps select the next candidate, whose
   primality and divisibility are independently checked by check_sound.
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
  else bif Nat.beq (Nat.mod v 8) 3 then
    let i := (Nat.mod (Nat.div a 8) 512)
    ((Nat.div a 4096), .force ((Nat.mod a 8)) (dict i) x :: s.tail)
  else
    let n := (Nat.mod a 64)
    bif Nat.beq n 0 then ((Nat.div a 524288), .sweep 13 ((Nat.mod (Nat.div a 64) 8192)) x :: s.tail)
    else bif Nat.blt n 60 then ((Nat.div a 64), .sweep 6 n x :: s.tail)
    else bif Nat.beq n 60 then ((Nat.div a 64), .single :: s)
    else bif Nat.beq n 61 then ((Nat.div a 64), .high :: s)
    else bif Nat.beq n 62 then ((Nat.div a 1024), .assume ((Nat.mod (Nat.div a 64) 16)) :: s)
    else if (Nat.mod (Nat.div a 64) 8) = 7 then ((Nat.div a 32768), .twin ((Nat.mod (Nat.div a 512) 8)) ((Nat.mod (Nat.div a 4096) 8)) :: s)
    else ((Nat.div a 512), .four ((Nat.mod (Nat.div a 64) 8)) :: s)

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c0 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 568107 :=
  certifyBlock [] 3 47244761888796 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c1 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 546107 :=
  certifyBlock [ev c0] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c2 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 524107 :=
  certifyBlock [ev c1] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c3 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 502107 :=
  certifyBlock [ev c2] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c4 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 480107 :=
  certifyBlock [ev c3] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c5 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 458107 :=
  certifyBlock [ev c4] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c6 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 436107 :=
  certifyBlock [ev c5] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c7 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 414107 :=
  certifyBlock [ev c6] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c8 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 392107 :=
  certifyBlock [ev c7] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c9 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 370107 :=
  certifyBlock [ev c8] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c10 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 348107 :=
  certifyBlock [ev c9] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 326107 :=
  certifyBlock [ev c10] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c12 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,22,false⟩,⟨11,18,false⟩,⟨541,6,false⟩] 304107 :=
  certifyBlock [ev c11] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c13 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,20,false⟩,⟨11,16,false⟩,⟨547,6,false⟩] 66221 :=
  certifyBlock [] 3 47244764885020 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c14 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,14,false⟩] 1319 :=
  certifyBlock [] 292 66546189098084169406547602159664052917656553505553962445532393186580679507970371070859301537935212475063709723281025169525397845555303169069034642555537066864610428195595471116712011951215390638634103352058259254787105436654197507184679441331673405810585437740967393629538202962519523761451012133927952519735663960116652317407601285091999619736502053540391154479088885001811741822778867950043439140989052809530814069080003097633254012145601344086848078275042394020971397955654056113656844597700712167388718231105301177284342593512022265457228535389889235009809045325502088886001612773021921547355706666138543224843839322863056131512150034730075392282065129549180659972682246676530634420615465607843031748464132807433200270102311829872 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c15 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,12,false⟩] 1093 :=
  certifyBlock [ev c14] 254 6188979665036424165693984623618483884568875321928110740811653290911281646263789060232416077303352151838839258212756430161737874725634412344339390489549944301252355003734556265140757764902930263630306537398806419643995717985571741554978484777463478532161091676403243040167632491756158747784397449491616047523702746458629384917450093845364011639055443803657975276640902358799960742368476346957645800598712125442056165074775569628006214023445878821617812278929855549957543289275540911315651068427637698553762472086533960050905517556330302357584083707531145210174023355438271030184651899551057816808308173269093480943306515544559960741626896158570440971237665950558619855413976118821367 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c16 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,12,false⟩] 1021 :=
  certifyBlock [ev c15] 267 1704399431043662481814087435646653496519346268384048133300730344197884263527169017333008928275197061574001975893964663544100855653733961373129012553461990124806753382515252149933216896237526787601748211667430039311527300159612347238462943952021166950223297968879466814509749956660213581893566861739371099038188602304764842881815580054063772651988104652234364667185662135314367495549644187374639269580102901669542979524445516444592239488282116607914334159421832994373103071072058544078734702197157196802739385927972379226463442594621543581183346557944462449330916063150583 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c17 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,12,false⟩] 971 :=
  certifyBlock [ev c16] 262 106275074668824338283222094436446519253543035897136619252014173616657292724788905228042997166487685613795866099932552141109801751982021457812698042280208265909015132700091915863319703146858472238857887776529898686842436004179967349933225508062023024209592681799361196690467634049510985561346091942121859582794312144333625781001342385164928538766972793374693933265950899588063140726255837647938950205546757380900884517367625265918249514897592184013192126590735356276952241781550432538986805549060627899896121998057092737000308369062138511161064849375735 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c18 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,12,false⟩] 919 :=
  certifyBlock [ev c17] 273 5435726242759051426037423519937516396959959523516801133750835363170283398347171936161304906389017008046773083340354989212260610512932845868465615216812221612873418285687126284084956271489379323384023731685576728570504613702682940949064661280245423340664100768048119714058562250984681761230924573866952772372699131643896670292937540763754342145521801863911948866276011711756360669205123685263173408723563814307439046840325878123338246995392007385351158623408394003384604682983288149871367335889151092368703054095574159122343851251691041826505207 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c19 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,12,false⟩] 857 :=
  certifyBlock [ev c18] 272 1252734744912186093266067558079728735197362537216566287101274620577383736872260641455058626180752761550528659570782116093145920514372317717912458579232453441089810851320234548499759834190177226513915705087087491486233211185136938594929013056251476301507312019407126130700383395913314512936518885930647010284838821386855411034375521167579999292745583845479669070285308337533062690182053708183205161442902559336611547244442922525805045199656260359649598905137948976191533332968743570218231835412968371019086674058118947447810914762078334518517083833233688327298636064706566522872042586615 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c20 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,12,false⟩] 811 :=
  certifyBlock [ev c19] 255 593215887169658430942721534473077309247516020729150600080903733910163231820907168883902567900464020929759393782789380644520424349697113435855111876145952893951093753683620448800944763536518653547291157022168502634139907164745286434101606050794685514447683829604440207337655232771999222799893671239634104177745444479712791393134006610322744831884173565861431521524708735768207406813730947327867140812527045050432531268944463189465376474668194967838319488546267115037348385273644942441752624150733887033436834828225126947062263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c21 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,16,false⟩,⟨11,12,false⟩] 751 :=
  certifyBlock [ev c20] 250 24845628314462765198855668494731798234930036528641688584555350893251121912918243264525371123518552075591878567325410322355593498118907597893744663564796715165201951839918297285689265849043974027475595796817321692013535389997280007181042877054162976643285738021943795358713393254281656475317350854840373891155075638284444330295533141391897257842226374906160521445246505401966054115949942844782728063242467558226260766756068923314396734102501158150509495573967355218922351136970917684805662289679505712081503596156176096708842717687484482039 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c22 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩] 701 :=
  certifyBlock [ev c21] 259 5464146741578886147499751705966912729400526199737388160872378672139575293547270187672857157066467378941963530626760663798721435261346511089872372461216003179521224518527778882751206444483548069209402570334567975209382604185293756181656655611178392955455299920260876735252305236069632433247289281528578329994213324921169337108602462742987357300580692109824188188163028139086507976772958653288182120578721562910160182120347078266574014244345510624764108185653278877077510898096700754353866611214693009932186964564149869789892653424773372790961403997067087413425051123579060727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c23 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩] 659 :=
  certifyBlock [ev c22] 271 281103172590647561811934951693216651978834816064973473630627093193729542486151802752969363961215300239191476125315890545760143009664352748882973032231689961397509170275491887407816539273714385790612254293320064917083828445925024889441973195550998648490673098233345903877208753954324069316244860224034854443960605740414771262720493637029011687029294493822016252389604786598997252828094070806154837007696444766799751327066984792469115333185594974834072102607694679416787740559404481550959728340561102327976731249513595903598143884074496179302578835356850492688587590776721211895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c24 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩] 619 :=
  certifyBlock [ev c23] 242 2735744363596570174909318539065780705016754419608090239954641742498470674032644760740415245574243655285387468941862006068356122770007129675645014287858047166514166445144214282615526106023110675177492039954762628668943352573766587365601434712878418451989201280212394832813117951022470725458988189860523538154397737381202247873614728237107186373716895974089628816687813421911635434452911311150407906152160345593630252954898190651991960034750782327232469660631708262194065032985808729317198348660907750517948819264998965751 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c25 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩] 599 :=
  certifyBlock [ev c24] 210 925300671286710210851444579676063115357589285222876273072294290511304111191132974734162984889551010015316436218959788604941820679802880925024004619077038483482037435518367940673602704457475667766943897397742148779584726995830113966933636520225013753214990446859990511859295718548129674661018612866114524172393879913894058623513150062813850533434012567866018574386546894934873063538527234872130180714759556852767334906104532611800839458075943057787333214700023 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c26 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩] 577 :=
  certifyBlock [ev c25] 177 5996536056337378897069855238063304070088196998542242858397941706036959493125151479458287953454458597026060024048069121768074596143362247033521705007216353611330836380788231079479010237655971416405889672106541635563452329048516044140183283553978253390194713525907248457239056429131126450352327877026864861569907712462777332693245027060103451892660967814711593756872854471075660279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c27 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩] 569 :=
  certifyBlock [ev c26] 145 9078732338272404313782426446909703009339454680342233694495262078278747744376174594971905173034328566306477608749032103256631027111677248136219308312014793088223702955263191474985022366594433659396990924253419931287264921972598348269415562303315280447139692488424434406113004480103678187949931721986751835819704823 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c28 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨557,1,false⟩] 563 :=
  certifyBlock [] 73 306904937991016390376246457796797902880726628035093263632698628885777337431583571166731714754507182587646485655852967915380568663791667542004584620064143357267996 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c29 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨547,2,false⟩] 557 :=
  certifyBlock [ev c13] 148 133867680045331302994161764604038250924814571624090879052682426703973072275933247685364113041587569374114880405211799017429078608549489185747607142527699522741832344271185663957821156595872447356993773455937510336196643853738170514213223389066487028739253936381954153249120590825516982155524704884215043383799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c30 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,14,false⟩,⟨11,12,false⟩] 547 :=
  certifyBlock [ev c29,ev c28,ev c27] 61 14164239915941626086592826432684313582289840100714593017966967476041074371494133969458885780438114028686213930067302323666615332229462853111 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c31 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,8,false⟩,⟨13,1,true⟩] 53 :=
  certifyBlock [] 252 15853065924029894117228796322229898724380261061172771997411252197705951960122763226343471401882518472265795178769052155516100970237041662732799631680101992431869876760478976125368454564231971832679178150963138939534745057435747652163656734937780702564894815739731999332891969925404252760697474401405812633573109728275623599967807393709911251169666923750684917628575461081773905259390182632096568193217520060800093921722958635596816189431653264080027701059518070585729550420923768523421041041005167319042149679472 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c32 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,18,false⟩,⟨13,14,false⟩,⟨59,8,false⟩] 59781 :=
  certifyBlock [] 3 47244762189852 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c33 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,10,false⟩,⟨13,7,false⟩] 83 :=
  certifyBlock [] 264 1002325859148657596120749408755841152695384586668567805189717689413938598687900118152386322518534506993774295650148019494204833653155245375376138234070634680728758138145960681524949204522117311937116872828864184027238832592667836271259454392313068520019058366716924088197799969279756376275420681485219847828081348678886768883255249398728162642380567945713323234479420213898466915879499916633540858495508803134841169558238759216072327910582729544208345211771298983090681666193240128905530930851435636362383175755704288955714614972337062378165647467903737739218795033162080 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c34 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,10,false⟩,⟨13,7,false⟩,⟨59,2,false⟩] 61 :=
  certifyBlock [ev c32] 117 1160450261436734880773738680000617593169782002197542947948253008404173419517569208936874425845919764080627163331516460460727738115817475791036805217240029718340763296922832401063113718648330977851494194492252362146650235925687501887124017349108095312375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c35 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,6,false⟩,⟨13,5,false⟩] 59 :=
  certifyBlock [ev c34,ev c33] 263 11088731028199579775360548836275650582089331194231897962995969909912666605540701026665781290598432677671159258309605183999881781887986468438460033986440254656964225443680465101163855149536193464787163382448484096031248302524391358163624880366372584290653299356886329169861073717133485838727574714605991890614551488165675120984813858750755178621217240045611504317282567610928459377510609762649876603783296387899183506356538479270009108572956151508693989729524398016500844010834827353357914948600410662908021617135544197750306406674436693185101368364598263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c36 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,8,false⟩,⟨17,4,false⟩] 29 :=
  certifyBlock [] 276 1614775695683438909603067697677763743722771308211751635478010984175883734562055016415009819677874589571042195821026756687115873461214826591752849000630862925821042057283198583610592878940036461116660208834631223027046899397544860065934176209132816812258963815061010058332873632726876575557106269445383429057553833929561308321227160211978303322909311388274318192386602465794357314563346997656586864015712054894479278972545144845589187812593656270362830400419097225073499677778067270190037307455685889109176365934838626202649365647163948538228490256070163422768527760366103660147738837383657398865657256075087413616 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c37 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,6,false⟩] 23 :=
  certifyBlock [] 235 279918925088610650556954166098806315216152309032630136997869032855003909389044397776081411639665096206220616911759647840725872566815508234615373097139867221824179925031239253684015139625477496269619893117093426910174847852780698507349924171524135096954857987174610837034441750031035453537834177740776405852389175159260130874823961352529252700318776579868322524247365986826063398840744564827255977783681213148991154537565053641692042114306310219769345093442288812918881106590060363479010086770573479299566172169477055754667456 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c38 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,6,false⟩] 17 :=
  certifyBlock [ev c36,ev c37] 266 3951668027515886528348082608903767710349364422890738305719536065727118874535256152208688120375389630459638029294804526136650678626196348792911769221327607235408291854220466903648072042329259687873952314502301614903868732152377385805103083047405728572919726492424257712107133072005502671649649419254206763105241755582725216086438374688079603046126379879577160440663981845728856330820999902607178744334412044217814282727863916724276340810537488828489127151289205389165371042000411565483990625645937894150544312859009369431964781617082803797272927995850130423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c39 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,6,false⟩,⟨11,2,false⟩] 13 :=
  certifyBlock [ev c12,ev c30] 229 15829916490451781248104653488357488817375916698825308094067855059582213211681553045944192244629027566127910082848917867746068766731106638098596911943550049732648834649327358976635751182885113506296199895831951294242563210852519087274527186269931236527339943196526041722475431298371541924651357940092681321031328609613900311319874792853358729635616550807228586480967409403197549078139184071266048560013412622518910403239747256300137793476345886650697043953530366323528326527258917848102150631777261898759594999 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c40 : Closed 5 [⟨3,2,true⟩,⟨13,1,true⟩,⟨7,4,false⟩] 11 :=
  certifyBlock [ev c39,ev c31,ev c35,ev c38] 241 283913178672927068425578105526678605345537835562817651683606065347609614048162726737031671784239485920404211492679314405329242064525661495813386442647437945651855129662632081058426609393821464486789805988809037098321584743327121679569764749860061146074498614437509186782871043205236597170100144585095339594824801679893845109352023623112495411407072938827329098858725369483982826391191490310927078087017154693784099585426625701027849214264108281543977528522765325628723092999070249366163169966769246837309893642901470735951863 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c41 : Closed 5 [⟨3,2,true⟩,⟨13,2,true⟩,⟨61,2,false⟩] 7 :=
  certifyBlock [] 267 137846212484325388389442688251320992622936877899229710553381487991516407185475269060860919041760748863090037092920234204537020912053469488910205964791351924199561479566128694061483175353652428061450472722696190849561963225488498151153966247516855304464648075644898411826845756260263325437157713133378773346756533580231810050057268186152386076432147862817091782698263291569815215559766606234758610895792181284290550916139812181221902222360889688829018301016910589586628740640711331283500926425302127648603315967588830551344674242396094049940817746279663552 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c42 : Closed 5 [⟨3,2,true⟩,⟨13,14,false⟩,⟨7,18,false⟩,⟨13,1,true⟩,⟨59,8,false⟩] 59781 :=
  certifyBlock [] 3 47244762189852 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c43 : Closed 5 [⟨3,2,true⟩,⟨13,7,false⟩,⟨7,10,false⟩,⟨13,1,true⟩] 83 :=
  certifyBlock [] 264 1002325859148657596120749408755841152961550426462585955908237542927718359675802966361358518764638023897855600696480688578203920040421139731163879292580068462063737847346725526124594665250442123316601193309753956420222944489511391470420805363053591842481578224516869470387876062060357139348014417552036663758440460094473445968156133291946610299302562914141756267431318665863246184212021229458117540243814149793675244301718016743384345634887300672318926618943849727926177075603912094205574880503935641534372466433789974680902129812169914549148817485141099633948445210997088 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c44 : Closed 5 [⟨3,2,true⟩,⟨13,7,false⟩,⟨7,10,false⟩,⟨13,1,true⟩,⟨59,2,false⟩] 61 :=
  certifyBlock [ev c42] 117 1160450261436734879134279574528176990857869864011351772957844733744423897333074509130818535690921225210691467080461567235049415807538630552685217831540532995813516428295346785470493832664682639565149513058565321262223647604007202510086975158654727152119 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c45 : Closed 5 [⟨3,2,true⟩,⟨13,5,false⟩,⟨7,6,false⟩,⟨13,1,true⟩] 59 :=
  certifyBlock [ev c44,ev c43] 263 11088728686837192555050501648957541714441337846658915354857211034720108615617338348155719900673911352610645167570127866820554322090233041611877180112232372820889553943187376139130381784461281000294748131367038746332811382445696554111732712926423411462882468060839628074694611048199181016431329840562312802475942778009916727812722992199964939197221059669135397705631904998939341615819837608655253692241827398789631228143232343862038098607604015836306351854385437352619882875226506917799622185976805568811275644938055773470755853743365400109310586988495863 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c46 : Closed 5 [⟨3,2,true⟩,⟨13,8,false⟩,⟨7,12,false⟩,⟨13,8,false⟩] 139 :=
  certifyBlock [] 290 4501656372344350766260480521967493494076521771059635978716258350763314772723559570381272326556020369229072461488177570863410920260963452608685178266215893215377887009858393405614809643544555138964297872710828093923570827076480152540850365227471211790040573510430676054421140843698635196182584633551057541795090619815530389257782591138637647694655568702831402421077491878907949528956359688553182776521308579678844193120453009593038049660570747254626463376901658001656767940747282999305260681893654342838703112900539144933447324703517783638789542266812485932884697035210045496461019482697850986661618692227440 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c47 : Closed 5 [⟨3,2,true⟩,⟨13,7,false⟩,⟨7,10,false⟩,⟨13,7,false⟩] 101 :=
  certifyBlock [ev c46] 288 6867339976809896348499547172695170861396679920782583471679467648695985620311889526171769157691961445226942784911222960644450485905706939107635584205772899283850596181743690495323114815100037071348581181746323428180685484307876641344761635857098101919956636270373453277141363182569075152125358914825808292112993130752543894080768241734398846751505890028218019907326459445523459434788445526445472167310345256726780347937006244402674801693883631823204204240833770510044896993597682878603296691873057697064230691507646623081921970345066916815178374740014275057724550465772616993032887517829514771272399849163413883910512231319567827447 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c48 : Closed 5 [⟨3,2,true⟩,⟨13,5,false⟩,⟨7,8,false⟩,⟨17,1,true⟩] 29 :=
  certifyBlock [] 287 766221958331798702614043859415191829146844809348021255409760819027300540194227022635092195602482837866405026934765303408594930944221059412788604468751032041669575240179588508814120845972458408324395675174436523988579039902412352307766041602787684846283858864122580940981964137619211360384722433290965486068099111861612881345625506154218970643330579026089750409594810145788164095049866030786853687090104739990129506859314173978853136966866609316496854125848189655403821789578372876282877403540723627349422258274800180023813501519908891145443207420575440097251657208511240057645008108710386230371967537155528165785968 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c49 : Closed 5 [⟨3,2,true⟩,⟨13,5,false⟩,⟨7,8,false⟩,⟨17,5,false⟩] 37 :=
  certifyBlock [] 291 1209156872426402598347840540967864185917456809247677631041847108662008259854207634729221491708948858508046735073357733711130198000209510264236427381184641658066837732629717580814389494634264172011959289160895100148604484572457244795029720866020227938454904245694394842070860187976184397561138838445411422598433638068200205576972445300257752455421077372800673459802492951517626674039069023842258634823462441221731754262553673112585220848849236060795796897478200385028792251066731823221293133711791753554730922347663256878942063984979433805902049146889173443807178681646712628427853839278936659475754661098652272 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c50 : Closed 5 [⟨3,2,true⟩,⟨13,5,false⟩,⟨7,8,false⟩,⟨19,6,false⟩] 37 :=
  certifyBlock [] 257 4748691281451662949472159510406674115335301056277148730456729535975786610738715475276392933446209677716632116399250339129301390051699980366505568602982966740992840356764002785897259621910625378994866087915988496682055886912218451639820685318551011415048704274862303155961252513883644697762230643762890825852343927881048773252827783203812808394081888357178674429757916038890131436453310418969389636117452054471518887389023003457276087685137624301396721023811915227612648117722511437992773292145767288762858443224880672992 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c51 : Closed 5 [⟨3,2,true⟩,⟨13,5,false⟩,⟨7,8,false⟩,⟨23,2,false⟩] 29 :=
  certifyBlock [] 194 4343635591351793143903132487934374023436515632443780154396730761071222967693220621025182125107243425800230922691127252668400960739679992606491985446685199812905939093985533499235786083848654613413975192756538020244049041149887035207537696585960449096273675973925860296085804446679920516585161674216304819328683278983031706800793380356963947426077884284857583153434079525673083434273239392 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c52 : Closed 5 [⟨3,2,true⟩,⟨13,5,false⟩,⟨7,6,false⟩] 23 :=
  certifyBlock [ev c51] 174 296684379523448249313895111387698285593666069106922980118339173860268548246600764253948551176500096039111037580871479907892905727940804230184068247257738617849776576758398483000534631852971836442965241619472251232105820716847868564241089077675582489041638323914129350132268719065120551241608235139865448894585114932058644472921301204021672568154154822792064 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c53 : Closed 5 [⟨3,2,true⟩,⟨13,4,false⟩,⟨7,6,false⟩] 19 :=
  certifyBlock [ev c50,ev c52] 225 215174916652636674451846248164661408332886191007823085829854386665114333322053600192724859519114157098413496454089782483473674038002362455968091340759560143016878650494184387492938939516580714927286043329834954448211322790257672980379240611811547529054029164166482428665140488409938645097990203271407140249604160128098260674125064628503515609942070203666002881778566130571255003933378218751574628459965109317422909674152785145666951341548999402551741710479710937495388959990775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c54 : Closed 5 [⟨3,2,true⟩,⟨13,4,false⟩,⟨7,6,false⟩,⟨13,1,false⟩] 17 :=
  certifyBlock [ev c45,ev c47] 261 164295826147638290882825018336351350539512719349976179036388408030336510040399601234422890188162638856529766325640507784267949529193745178959245537398161524394357134482721182251591974730169057386164484456234218837579405444775512977253359301839287803677485838241259345965961048633739126421455151021725603600591938186700791074593181232295782221181490205487659446479367322385652581420680065548296075346401650461488801743251379035702422179296121020990533606830316805725542771379971696873370919290272219124171168486633162637182959595632690167 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c55 : Closed 5 [⟨3,2,true⟩,⟨13,3,false⟩,⟨7,2,true⟩] 11 :=
  certifyBlock [] 263 86129244695831250654862342053791116122908369958173238521514221403625791520676727474030836297632475092408600228257799526104531529941314911571822553203516183018313584432798891663740881386309076482895111987923836475823903047003368762391950055112663096427194689636223325170636170625511635448845523945610949967102309929144743188143589003475061289075590220639358177209819073865838307466438289439722693665612410385509925879951643994252827390672343809179676766666877756721305224369532304927278341899663486309171644879000017442613298518088687691100512 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c56 : Closed 5 [⟨3,2,true⟩,⟨13,4,false⟩,⟨11,4,false⟩,⟨13,1,false⟩] 17 :=
  certifyBlock [] 256 3382827191101796714445077973380100597297354299028903362848551214147537758453191816395845762644433817589238612474463018741591500624386686899134084762809344832763810096096413999488040835650920658223909789971297119277172366936140907468715546567206742072695067622081466262162074467603223780248822419727656907188956513166696041690635682232086222666980314442919508912393890994222597605035133616151374983772217650607823089586064513535681864924368358897506231463874801394921131838598923925412287174370651045315914043757948375471074617426288 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c57 : Closed 5 [⟨3,2,true⟩,⟨13,3,false⟩,⟨7,2,false⟩] 11 :=
  certifyBlock [ev c55,ev c54,ev c48,ev c49,ev c53] 263 364467682643297605215448477446439132974003219101141742418090447957799006861628265910610548166312853944831996061109116195455306927258519456252168745470472211085540179602411703058524390410864177341089303652348793564537821285802840538699430354566798577422947601073325959431886404211822620788773374244550584961982994779599048410484953055752373732032884902947650297877381812736819373747851804858915423243322795539793537832367634104147701722992939576180291773482876122970280342431845150372426557255957662077888729447963743885085622239371839380174789503465709038071 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c58 : Closed 5 [⟨3,2,true⟩,⟨13,3,false⟩] 7 :=
  certifyBlock [ev c57,ev c56] 251 1441624058050026661823214118011329309722379692667274203256738457848154573299755459103024220488789226955085163262911656639977347094733199565957859539674669046905459338539695754914255788393421847185997574238386632241986245967069226157167606203635491506454360906004146477052663450480461105754771911130428292077900342578969998235875161163775817860848434614644895740226609368288760560107491937289831282598065391150863105877753714611218809143315095675025003134181143099061370075117511704632418733352653341568 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c59 : Closed 5 [⟨3,4,true⟩,⟨11,16,false⟩,⟨7,18,false⟩,⟨29,10,false⟩,⟨139,8,false⟩] 41937 :=
  certifyBlock [] 3 47244764878876 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c60 : Closed 5 [⟨3,4,true⟩,⟨11,10,false⟩,⟨7,12,false⟩,⟨29,7,false⟩] 257 :=
  certifyBlock [] 287 50333621707165673433726086841609296949487342122987793103694549841797026672428502383656061060504206290001491964999780875964443819999959523860967064015870500466371813774302712407792057856395023830227129150304642008727345359587069737176034480120935137242840158986150006194853888974722933116380204668133956078579434806880979340135341436476450851268165945220652246417670395426952014764605650810598086729326516950425617633091296701490334038522475427431604079742766434452527627643980180430700009601692498621690109451441797445833390402642085490470875670828026733602918899504078514668557444268624869418541202888397717227503655977044144736 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c61 : Closed 5 [⟨3,4,true⟩,⟨11,10,false⟩,⟨7,12,false⟩,⟨29,6,false⟩] 199 :=
  certifyBlock [ev c60] 241 17727102789147673116425105256657388770944201177277868073535168874531840759857546512185780918095989935717359611235815999789829437361718316239098247780871801785853419165669916913282407536928116415699644102897493163216948204144157273211621803327406120441098453050140289974474731877340917302619416722377519773066092800096337972504842719177759850304305530454133708812422477200904003335352593363124926452337478420254698670802866332333500420262370746116725023272349766150186831043844168362428419244535 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c62 : Closed 5 [⟨3,4,true⟩,⟨11,10,false⟩,⟨7,12,false⟩,⟨29,6,false⟩] 173 :=
  certifyBlock [ev c61] 269 28528114474848270171377821123327311268489612440370107420194857427211545765908439117511981342554630712691439998193813757893876175727577115977796155373272527857139435406901921159931684136134137434227858308200724086811110137377567258650254524894345026722473515607370414490857411411162429181952080354344356361325966208115234229644925005850539379006415132319842760040494231327071596916882038272825766727576678706369453039449358395265742033707541164940091696583239341093791480732210210463008207817452745472006782288727100359016404084291143743333253362611715840377335 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c63 : Closed 5 [⟨3,4,true⟩,⟨11,10,false⟩,⟨7,12,false⟩,⟨29,6,false⟩] 149 :=
  certifyBlock [ev c62] 180 2037421416030643785059048923352609478923236815319131790547940988604413064847924509647596320428758196725480495607996899313590360980729696882160781313449661329541645022464480350494410685809696028065652184433529496990804928139451724284417218384449243681610974450802305309983618299342621985318094514925590768892983723179916884747766354991471720125244447936778968593848870452829299638775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c64 : Closed 5 [⟨3,4,true⟩,⟨11,10,false⟩,⟨7,12,false⟩,⟨31,6,false⟩] 181 :=
  certifyBlock [] 271 216746492208010370624738558585351324317433688674110856617535157120363346040305610794693740219824118636355130120358045829716536530954769378634484818750219512529580938243739035224186266777740643436502871324050142358342614251882546796901757591078433544308016828807050640433421422111865524050008766837118479006342602305881025781317621702811179048620993664881366829128562736233463376228874173493344021818472912678943407621673456792036754832634852127489360529521656009976568649009902234276202782505313012634972811709455246136279195741885559729053191400791401720313024006996459888 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c65 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,12,false⟩,⟨31,6,false⟩] 131 :=
  certifyBlock [ev c64] 267 15018223078973020206919042483863908165289033150037051138570399622273646672392395213296127010898605841465060337766808600327035889979394063309503202962359415825659673149640381351555003311548021182661969999729116838708568243874630055727400693133073723402815804055422749318247721271272050477331265720542539466546501529720591703303642743488995161056338200884815361244495145729191611229944222427494810876195510787678074007024347190685994084015678809451540625671494086017119530211598342445240797459415957547638201238755028112258952083555636519752644197234770489821594103 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c66 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨7,8,false⟩,⟨31,4,false⟩] 107 :=
  certifyBlock [ev c65] 281 1097155507920674131425228535343169247304068699601742182598931282179305148800722522279003206433176083242828503294486125632516124424480741016489008494310132075280591287895295132512114740139337136698176350748901048829826643705356814780587440230324960654639165535160217036766711999709125521052806344562313400381478152583933147095054036539618375391427281986580643055104300706629035677735506651057059873560607154898532909758338847873028367836288489626194532775023405248967316469504347080360130644604610617778938329625308734031110120189776596565621581060573262392907252057372295840510269165984205198557687 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c67 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨37,5,false⟩] 107 :=
  certifyBlock [] 272 431516103164989361933061903840531899852863637274125761379830647992316621199937902971816776014097189037051066872435225183164228627378493095244857972758203587313679518029192169141039605076039676990085779971875459475916967758166597733616983564235206662956715351958190213040366717485764219204381026744871991084123616843795322197701601645462271638773427260670638348032083330958183218774205647399208550860030713049146026593477057115767087432883478861640829211977764741620835114481093436784151192409351963074018440496274273539679705710255721198777056 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c68 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨41,1,true⟩] 71 :=
  certifyBlock [] 255 15078677970962806959585673341062794569146782701383736223697102136855583652140845410130482715724452001243972821173474997866777182466721544963489083150684820212718138130331052034123841073678829164545376969896658766603849650244946942520912801509731940874185444125476383805768134508724238917745593187644641265023945686519672903661673929737861496048303977879425214407311176509478921548743078357112848500805394562680674523655215137460612915426993946753217873521696878168214542352600272627939872959225622353218910490177681927064568648762297691106959191802480 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c69 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨41,5,false⟩] 73 :=
  certifyBlock [] 289 610144672766536540687874395608468333849264930901542646095579931297098896623704676414948925814309664221808880545637797397413568914490733055509860230897660815115669555785547182372565341174223893225626765992773017512288249369280031759049724493298082379295445789768666508889508772449000409158273504391393692863748247933756462054860127963328409347369385513282489601866392007702598782479194597531297202848439492061955038545130546421624304289295401263376377947957118074815407341977628641649589304795265314047457260183457762196553960375968168225393973412299714799772338792145855163211495651628118725259616 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c70 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨7,8,false⟩,⟨41,2,false⟩] 59 :=
  certifyBlock [ev c69] 210 31425500781833587526163194101679396195474796874957966422751264369622449707870771626835364467338313215033776118646614689025353713617599975630820647184871722477476068880891180853884830624440308216897525813498707426069347980105054181123441253037560351288269815588276530741744533333377262175963681933282758889642120566266826514686272698764120076674723175601392477744601830167363962547455910719133302278690576330154743415248687422944257279800265905224660764189876519415 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c71 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨43,4,false⟩] 67 :=
  certifyBlock [] 285 84818457700344930379747407379063423957418251636171720895852902857714687410795994060568621361288491766739546073719426886673610542123911517630567004166809823760765681404402610018094738134467410040784075833799068842769981694556201992381749894129554629635756053830521037429116141433016102370863346687514384275949347754408860232826855639075941843544109268793438893253208863817319070823666422497539386394861595614196410061093173050780362822736050032797915011328984550595631562121794214130753492963540305453556334111361382882778960282031156837860655115526736066696478043727298260300128 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c72 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨47,4,false⟩] 61 :=
  certifyBlock [] 303 90041457155442647915673734167679123826421638543198784802981492513591384368752956124866690035724304433744576323473026232423932134973171093392963917106780433489104598727064037477366969359987385499922747397459729330026114000377560101350041501122562520819099155144135359741984611709065112488352542183763184273487108710873556976880610082234452904336215866097702082702490240761174044959444491063920167124046439657450504487845982752021204948233700993729368986021482663756637401593575023883891344146961838419967334312734783658366729992603176360831581547245738820008933088304267959409341629638421911703269790543826891208618592 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c73 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨53,2,false⟩] 59 :=
  certifyBlock [] 240 125833941392782549429480357805021607805999307432265618788578706542248704062704946493081590205867954055859102743648847843075918950251518794164958099207421600127348924387961282204566939314308334601138350400229916505060378984190728311093426681514942560970287250880072010066151038566297947805128928857363164779590463416638584325364226810276827106680069710341770158834767601018665417121140340928503284029833645230761367523163965919473833183384565515125949949831071215840 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c74 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩] 67 :=
  certifyBlock [] 255 88035968396670167236905339140019687855174198211893289775371123776576846194513822274325407037346277039441839566809155868384418580264962785897020420704682950139961371265066962976740032005629749573260364567886938374437298473212998187584021545936456218792606799664967609862952546493756857503234788103290286384353256189677137294438455323461272295575405616011434950456765220795395853476805663450700171408936623741547828478623172816063212554595813584105400077183484353172312903502132090758940479160800 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c75 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨59,2,false⟩] 61 :=
  certifyBlock [] 169 84457713678971003293885472119863654043683431499827239476481130976572411594955863953356283999354934958059631947495406119398160501388665225472743654265668816675620554880793506717610928120048644637123177294168521191328332326091749285477248224293033432723388999544397923195324134177353953627023518803499116181385585163214518481760 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c76 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨7,10,false⟩,⟨53,1,false⟩] 59 :=
  certifyBlock [ev c73] 163 420086776903789192076120317560450091962854486539752910657753804483346984174910416912056533226237585498715792017001361057288159298681223363765662066143878593168688621274494719227283834751697408060323354509052060201458722486289364118655189428135628554674467491870091820183977091563673961338246463495658340198000435737909489764065932691339902900212221215223 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c77 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨7,8,false⟩] 47 :=
  certifyBlock [ev c72,ev c76,ev c75,ev c74] 267 699147766097817635355083025970421899932500359918904763578205474656777657559273561505171820544811408133503364495056513748830963126345306847797617199492533404917489604141989052170578252218309242979396558626415132511922426057764404681827585028227166500505190426966411510985887564205877652444115721351237191046568946692829824187010339687556439435096158251332630576427768791985450862490050995712398792894715798295116302132415070354556472162693473158955208647412449394616392188934296147685169006543659827699706840250878518267902822703972383197175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c78 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨7,8,false⟩] 43 :=
  certifyBlock [ev c71,ev c77] 197 90433084370495107557087664865072247942434539174366246612870949250939585786204639971976298695347296788564948932134423183897753768044896539873819116655569175860787079049640068759729603146109718852160560503049191725540726591282497921553354255983620189487853223143201946374774875603339877785172454350502009513150069587278978932368296899092585127020567130732959611531760417504794455432609490763381736058498681617179639 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c79 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨7,8,false⟩,⟨37,1,false⟩] 41 :=
  certifyBlock [ev c67] 275 8693142970513295453055754662006432765399676613963690745034222806734077997254813158458906243186645865098576135315283327836416277183083318035858545687014859393591642881161391197651049264749305670172797774355488653256460708305506365723160490090630641347137229147194386062529742001227506352229526770478576551882083157375877065951508348629815401540953971555395272022923106914041185307398118130837121421512157913445789070450646350342787206260304374812174960047013604095259272894206405820065109540030785507319758222001898804336740368767576867907149492336125759347461351262924839061792843741035463159 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c80 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨7,8,false⟩,⟨29,1,false⟩] 31 :=
  certifyBlock [ev c59,ev c63] 162 38825151905490252756004055272266490628996178812821587216102457226140456260328567093076305743669885135029820504999931021090462842206420183600402882171783223318843916351455944414315457690850326024256482185433332003144134021402059692128498521267829307497908321745341640040417999915604287898547291306843739964881911154475007737786816337566036368664488961927232742567633911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c81 : Closed 5 [⟨3,4,true⟩,⟨11,4,false⟩,⟨7,4,true⟩] 29 :=
  certifyBlock [] 200 4192427315131968588488866293566683177209632773796978167984391193422207629026082566000428782885191510177253837494462342230361498098191675075110586620151020212213283060694134382596258986381023171288457990484242870577688070671594982378969470739601944438851107420384614525695905061398698719443620630727877023627926937831369304984392012510163091324221197564775818392175850670098390684562608319558503650305121375584752 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c82 : Closed 5 [⟨3,4,true⟩,⟨11,8,false⟩,⟨11,8,false⟩,⟨13,6,false⟩] 59 :=
  certifyBlock [] 263 1739026414697619032551587286980991542173899573291302092220507137377441733164216363899247248221044415484598371187074511879032117495119173561382893577566879570360768487408344090411176114685415994447264154774174764757298748729119154659194303159457018259387831585864724639621837422053905150659764340223020639639383332189916274273377837729453437248173477115609770501896860657977912894423709935107929849397781818017600945665857353321854301917794178375909304141852278331974242690993495242722343613700736774169254436470798130219822970732442208 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c83 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨11,6,false⟩,⟨17,2,false⟩] 23 :=
  certifyBlock [] 223 165291769391924479005988768644752200742522366857296470596641212823826725736742580719252719229201166750008755314356399296930729443870668375444520171165178968972750817306279787319107510216010954405950337548437230585980202149762024553124474368291632611844697669814013099788145824970334987430695274902073421837396671782631395956805390189696319807094039434255708104573658802841507415026780615224474012137078619136175199905277149223103065675962406829027228746096 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c84 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨11,6,false⟩,⟨19,2,false⟩] 23 :=
  certifyBlock [] 195 1034363160287037981884486561509491104600102285361097796765657728883896212539860828940647513792744646760591002627877715905994366045074150181202422784923337200140181167076425027104272261130474430597743513001055832231572001476417526700591101246657233216005921793485164808131518372116637968387121988520493751573333685817551625810696343037769937067044524307723495437685101753918602506592 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c85 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨11,6,false⟩,⟨17,1,false⟩] 19 :=
  certifyBlock [ev c83] 155 17628898716842437796444787136654084553676926777407724402646101782340725327366367010247898260599973150963737550182559089503780476635603287517026826508303305327359646301620775395029415143832747730854402787790074325718182334399033942022494919788455898220763960167548431637142428830394596311776745154344815759556194814444392357361092312083333623 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c86 : Closed 5 [⟨3,4,true⟩,⟨11,4,false⟩,⟨11,4,false⟩,⟨13,1,false⟩] 17 :=
  certifyBlock [ev c82] 163 4940005092214463065414001977305393547056225154422657852168936668603765008639942929512307328782702316408427305646093561517432698569710088296688023729710586874672832775853599240925656039791333493099276360591243139416673096175617426173576532120493963791816524945376982421982280924094877841687934180747041961574450109102380230945578774946629162447186985976311 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c87 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨13,4,false⟩,⟨17,2,false⟩] 19 :=
  certifyBlock [] 219 492274060637190482753265857274127319477431394452125927522161830194438748804018820185671488202429384867611414549862531592129763743990872559322137910648212147571538426455273057707694407115876981835133727226324501579969430185533853327858867023161090517533651099542362666906257097436189180293785003142012567886611755961560215614291953188132326036024856623424844963223956509310764672297081858262674267847636344840848753040460567830811192946374444200837565295440790128 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c88 : Closed 5 [⟨3,4,true⟩,⟨11,6,false⟩,⟨13,4,false⟩] 19 :=
  certifyBlock [] 196 1547468152232796570010137739563920682921667992705048175662036447185559261883404221833135318497589195709495378932094797390929139278648769281272376823521962951772562134652307718655401522327060681715981552733540073799979423133708441012500458718715144194056754744045462364404042414086494842844706359628802927141627920216995758573774670011804996365124415646134836304010979267616723892108410732896 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c89 : Closed 5 [⟨3,4,true⟩,⟨11,4,false⟩,⟨13,1,false⟩] 17 :=
  certifyBlock [ev c87,ev c88] 239 3206364074833938164236297672328180958560444505841066374301829882896238534472880051914860720549400778391909420518853626141315230986467427491103720523122592856728571062727117331079480741354043668170370820559539508519478111605855532794940465588378152957823341838008585551365044313314497646949156463644275128801794567538811297072268573885143123763450960235620308695794468716298417118127293274852715272542548442422097023154340187882561799269533244977724711639921422241097698966528359064567 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c90 : Closed 5 [⟨3,4,true⟩,⟨11,4,false⟩,⟨11,2,false⟩] 13 :=
  certifyBlock [ev c86,ev c85,ev c84] 164 62689521221862072590894784366893330805941715821636673573958650262969383129158734489796462469868345715785634163720217064944724850963103904887725342706320795691605789360406531171845221395626374728330573873702711708589771938091899654578457023902083450047207572355153837219003709966935519126687794625161687169427862617675388988163642212576 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c91 : Closed 5 [⟨3,4,true⟩,⟨11,4,false⟩,⟨7,2,false⟩] 11 :=
  certifyBlock [ev c81,ev c80,ev c66,ev c79,ev c68,ev c70,ev c78] 201 145545911208775006501619312160196815178106277239929366157257758692386082410198097977237536297629068134374884274842707396195872011920654393482878537211079653686969711056510522334231235335351952327168906927862236718985097980007582434803869839277665900885543010340895280816628985723476158040589364449693904897330334882472102484923669261148276765902877101746156778145567560796856107654035743294064878407394083734574304839987035789758865577274871 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c92 : Closed 5 [⟨3,6,true⟩,⟨1093,2,false⟩,⟨7,8,false⟩,⟨11,6,false⟩] 31 :=
  certifyBlock [] 267 13265680111770531094561240995184943687257620216347945061562916660534090882807066549401974552981513520603948117711560834311314062877355636106054635336357223804605509196769350750267082863478348100871677171220440445902484312636739869958706989888221600721587840051718765860252399320388283270268389980651010839807508704950857603375132568028172941230894419396828310745135399641403690765542794823917551240332930983372126117349105741613725626146123518885400792660535602604209999065481071986915148352887910939109200149697156700220831924920276473500904030704 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c93 : Closed 5 [⟨3,6,true⟩,⟨1093,1,false⟩,⟨7,6,false⟩,⟨13,2,false⟩] 17 :=
  certifyBlock [] 150 907427735004692949731814638486342488621455766165918546773720521144113127277935896902334392094081383701358775599806851190080934529899549749270715310690235753708228213094364545224753045071103193943934793372326789584861815030788844038419227781578845751276036367209284081309885783388533599453136119438370143784493199712 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c94 : Closed 5 [⟨3,6,true⟩,⟨1093,1,false⟩,⟨7,6,false⟩] 17 :=
  certifyBlock [] 223 4149403984219013281354765009575385031387451506910222907885067405114409914965585882289152948702438328223739168864018903684391761197993471835488386157031282157304003343502952252246854219776273781640114505933649612258726758047443049286606472398990673690414710084091954101148468142441273949439830700437943767213553368109998340136512113459633546726143764937564961653124895454968798060673315606562673571354855504796394517252638040938927849016173930976991974297810297643166451072 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c95 : Closed 5 [⟨3,6,true⟩,⟨1093,1,false⟩,⟨7,4,false⟩] 11 :=
  certifyBlock [ev c92,ev c93,ev c94] 285 8026098714453534122082116970424580454060182600254015159130809769491558468858465643170950988926127047143137974154358758206247015704306753601619015714679096237779066695872262455487225109796273382741868448456329413959619425176342911009194039375564538121768089241977292389115701587856890781148046623550608919017589881153881886449507905034347070136131917082951175752250756238051232453220077534236030454284632291561108660939852294975298184371945130034445080328892339727605326667564990087358889331730776281435986829801419544776250336691263512107100962347531510984242990160881711144378273264169677815211511 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c96 : Closed 5 [⟨3,6,true⟩,⟨1093,1,false⟩,⟨7,2,false⟩] 11 :=
  certifyBlock [ev c95] 221 2911747870872393027844190739908036314831734040679930815351317348021506654944491850738695988036199201055244251573266458812072084100253664644157511535531190453841134543869311201815053466337424110910699770529334475878412008424135677666770532362849947914070475542427581898431210052519024052779708680839296707077076669448260920374661866446656412141365419684594989506121589992279394232039529212237792665493177999691632089206008968790336187836974297673573188199262353043826278903 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c97 : Closed 5 [⟨3,22,false⟩,⟨7,2,true⟩,⟨19,8,false⟩,⟨13,1,true⟩] 227 :=
  certifyBlock [] 269 50815213643987627098413002624418276425366246902270721569510718101665303140976970212643623988862987252275552994581482911179703621568361763013441226793714769799246669598536449217847089316258774509710239079746864702655772834448504433234340827977173642216238948840338282085173397800533646031988535944507654286425808736778495924173887756419625883921876077800419589834231309823401198086524164564501170377383011517252401437292921211763698089628688022630431167020540435913918231029300002528301112025957331678747264415475880757186502932424701813728540658932402676563692045696754112408693525234301687288809832048606664259203552 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c98 : Closed 5 [⟨3,20,false⟩,⟨7,2,true⟩,⟨19,8,false⟩,⟨13,1,true⟩] 163 :=
  certifyBlock [ev c97] 260 321501531261010128275119153710668386946425031560615850698465876661258030294264037396603046594547658658108974025695516260363882254851365905385457230867542644290074123772790854863660379784903809879859124969673014361554065835519741034222247740965680153865134905610802936595775201736357345128313735364463392211615740917967983856527466648705093527136758172233080792077920006472408204496144596436294913147077365269259663208584979641898147945221260695700685191457846794121910589996356731270327085309615242463992450130702821252214014623936036862845741034347192948617890505130487 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c99 : Closed 5 [⟨3,14,false⟩,⟨7,2,true⟩,⟨19,4,false⟩,⟨13,1,true⟩] 127 :=
  certifyBlock [ev c98] 282 9368495237035946206495868810635339564042540968929191472102856292401446471282338765817172613396298032706108964802962968920999929801974539028847627969303015192425143854603665908642672329920482679368750390512574757970823217613239275235356503852183771273805084682919403360805112295542484945378394677605991901691967796690360482673231309302285249676589982990669551781326298400066506012522994590592754928692421962785981788345578300268062357435047063907724622055045073905261573466701033023756398101259746621392164564002600168553237918925577944027393986822932710304183438036673468091159884290374486493614480840279904555068785143 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c100 : Closed 5 [⟨3,34,false⟩,⟨7,2,true⟩,⟨19,12,false⟩,⟨13,14,false⟩,⟨431,6,false⟩] 88681 :=
  certifyBlock [] 3 47244767584284 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c101 : Closed 5 [⟨3,34,false⟩,⟨7,2,true⟩,⟨19,12,false⟩,⟨13,14,false⟩,⟨431,6,false⟩] 66681 :=
  certifyBlock [ev c100] 3 96757286831186423 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c102 : Closed 5 [⟨3,34,false⟩,⟨7,2,true⟩,⟨19,12,false⟩,⟨13,14,false⟩,⟨433,5,false⟩] 46393 :=
  certifyBlock [] 4 198158923430269270044 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c103 : Closed 5 [⟨3,28,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,11,false⟩] 1009 :=
  certifyBlock [] 302 8616390819059007954110567939791897411023446896054271948929504090533083189124768658484310184446785189551594152387727228258699747053692362164268755035262404437793737980728683054625820196355282586119293593555751669503453184693338783375371750038585135459201085681077805100000890629948893553514571373059348028436032583307784500785608995839423071385077907360531004364286636898120259326050532750180976260332100065441551033333216742478079494806490694766622356740490086081605858181251471056227758329496964150106709737707579637101854070637448443621053316214483491084914314090810712413501692341495117334086379325882825359779078800356076598769842883361816337004263384827725389618083056746310015483741310562428522387275520704183376408800 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c104 : Closed 5 [⟨3,28,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,11,false⟩] 821 :=
  certifyBlock [ev c103] 296 744257725354905096280866915472775208651302247581015968825574302925261878584515731369849776738371901080638029565853535554097990036988085783791400666410305808904456162931600778855306565250847676079728623029479978221447292586160504821691798214533216821621928456930202245106658406423170303421259232148134554819365213314129925246461996496975633864485890838633676488850650606924479474225948623683999752655046143203556849523500335428178804814418074276483170337476809522337118195746972610561234940507896649753217230868585452067226458233381056417511168566002346521424443352676787383656786945654461565169764021008013430009834213946127292843827979820031025961762429036369076898958767718984583717393863035552247 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c105 : Closed 5 [⟨3,26,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,11,false⟩] 761 :=
  certifyBlock [ev c104] 271 148718520668627497409543628341529833889120245211501812246259581369525513895700266891909042662289297579001244180928135874514801756003491380809727554949357074023943153302114304636439054870043937049571136813785164509565690365168155761337166242302633648753914211710382605416222236806295672110387548021495198480831562204735599389235957247825380969768035058370828227175845536427177594712304598574750124797838162898353088193850879018150135689381343657294632525957646105335288836645777512184473467987919750203601853962725019393943892974350232128701198841894109687 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c106 : Closed 5 [⟨3,26,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,11,false⟩] 709 :=
  certifyBlock [ev c105] 278 3210565870457727725089648679230850894878937722199741293592256556435064761861456088613076921953888489023617421448810581126370708019059957080886882007454096209633944879462484953274512974820582881847191048774560077612721715728926073030029850259653655950342247695124460062558651112402848607205795596859303901872203711537225959774633377995269574844455278987419962717761292613668834563306597538132993924739829656826245003210312320737924256735430762356856303829787981822563822065092315288220459541541655213517459792598610108869787754224743954005136245866326985278899847671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c107 : Closed 5 [⟨3,26,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,11,false⟩] 659 :=
  certifyBlock [ev c106] 259 44618994614682708670608952522238863524265668112841435546672878195210178014953576290845804071190050674821068827636201710660463589946093442851457551067264264917646839942532773908519315796429722266398006363077657846362623250390626275838203278349869498506942745152877216084374854697184604347145950290828626840863081200639029637442701404806717580794647495026512116472111997742481368745986621129405642711014264473957336125676442917707029153903397443830253375280454993278993620009034279758237279927266264605694184769854865911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c108 : Closed 5 [⟨3,26,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,11,false⟩] 607 :=
  certifyBlock [ev c107] 258 12082144236068692921513366006521431003207176245500244819652732177371766728603010495860530806605011056335814494016716762789563364579770901895822356133059013358213034324519450506144181415143449498654211039877499015714703368898441822608921612269089235808599759067842969953218003583722841061784672881044649412316454250277457565881164136652198234817459491819993738334561878811393309677090552714417390091290228766244170371152068162995511752256807630999684906142089461355695816807808965729974343289261898425302780561988035609783724536467825066487 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c109 : Closed 5 [⟨3,26,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,10,false⟩] 571 :=
  certifyBlock [ev c108] 259 402605064932789124986589084285975295273196691087534735388257427195120907149618351821026310522597265793395073248736979154178002198001398744242846754327278113109486967621206902594841672172246460829838771375339773838320801088712496455527272374525079983270571889042269276994672885101962810373824048124277247707756132441353702856370588475345416712436295106171387912152337314598225327505833915359439820669167381495076842733000325230370738197407919065154818764787526608238679305981006508167953203315752007101274379204035534965790041789895773704651255 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c110 : Closed 5 [⟨3,26,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,10,false⟩] 521 :=
  certifyBlock [ev c109] 285 347963329439152748363267424029784330628287532397111899069179885693281912895735192269048491685843238210623824596185275554892889032440230432014746157806062350048764376094610758841357565263768237815383167547480196188521879472435150085589178206413507773711128910799879073554182225595838655709011454268145190673432013544495180951215876412838437714357090313061528213589966633596715385979989830236004006112958215500205801185395544552655986276580290380375517329064351570027610143234535882506972654237188552180110731703622183263576090006892525017066166571939504990266420698322236452254039672092852727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c111 : Closed 5 [⟨3,26,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,10,false⟩] 491 :=
  certifyBlock [ev c110] 238 22945969474250303895257932031922761958385984503328930826734855109027523010144534615448927854628160821583064965003210998140298801257461786404194915987951885140510371894047693058570477507234314735521220104688118323516321644036388601257952513456227469895302104816699089387564729293065303389187306847346698324196785321480244288172634194752827997636098606315526454106175532753351488622898820028761596205808763606919074901917748965443438313613859790152741833186812807667528893989716284660107448648183 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c112 : Closed 5 [⟨3,24,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,10,false⟩] 463 :=
  certifyBlock [ev c111] 211 6955665337682212926707082626818454879069130917161775226155505252987451163439753897447729212149628626828357713753741827976229920926696575835364029068190554387693417990368855186059084636901215132583895858809774194870645890566632897112737819201600272947714867880382562580824398339874763497176883958726857196960831851647070883277184713738117268733138863894031577626645066295273971212066936865545503816685104502208174296142800803167427854839 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c113 : Closed 5 [⟨3,24,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,10,false⟩] 449 :=
  certifyBlock [ev c112] 265 8593213524160782088281893497684302158981362317956924186868311330198968368463607492747834859867966493970467622426075472235328541041017280694413408915698553669545718071549880925363933253541767014028437849806564609527558111047385928321471189218478449614676202044980526420411719616457912063842713075141305319505086551058184485589822038704223784253749763252717375973636466725943275415949423752298021380266951411268161394309257554850969024660945964510685141037228076681056081207087036797322234286210793171808343188778044114043721641548249328484855 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c114 : Closed 5 [⟨3,24,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,10,false⟩,⟨439,2,false⟩] 443 :=
  certifyBlock [] 78 162796990638716455291165532484896979752270609033677433574447601154334590343609873656767663559658174853399179277074143385819832747651843607785823207697911743236421393749073948 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c115 : Closed 5 [⟨3,24,false⟩,⟨7,2,true⟩,⟨19,10,false⟩,⟨13,10,false⟩] 433 :=
  certifyBlock [ev c102,ev c114,ev c113] 200 347188314050738456105966707695782967819183370732807999469222706175819427504779443601939000257296921096423315478528840590545947955303009908378379842149111374894142591529975742908820256486861923902098454346834492221165001324219306647807824293903853000203067130337196606061320394261763859609227159482973487910788594364735082338786114209572263878197900896320678968369672082328917157270081437128729181766226485556104736483025790314941190997495 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c116 : Closed 5 [⟨3,12,false⟩,⟨7,2,true⟩,⟨19,4,false⟩,⟨13,5,false⟩] 431 :=
  certifyBlock [ev c101,ev c115] 289 9099484893986056060200422565568856017245683970419005576331505920083279437880933275480062925897043682754596341733291376289243982223225181920289361929568733241956160625050825431179626435266929911840880535051437448018264594367618509596783786905224741578091563270968043821609257140312363671230176546138965202544575018990676625013038099724632224695182543895113411404967403532345626611485245474505783502486844832664338823485607963944711534814416032703397064712044534524649747121205095454876853971416939997679167308070851220830582640763131742844818684071920619204074996958724628992109124706003218134838409174272034735045289004950519 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c117 : Closed 5 [⟨3,16,false⟩,⟨7,2,true⟩,⟨19,6,false⟩,⟨17,1,true⟩] 47 :=
  certifyBlock [] 251 366636043535269568013406703733326243111658452597713123418358463623192580507341445086495230281341450925675539761367353551380877254677023295002127561119765790600489422545653450250878366373099139699076018187394312849765402890999300528103388376504597034520843101095404937212270937811074379098529325845809378294929573032430676952442870227515426800837578978582920687873795316052953647045187528216560964638529503510176536639708432839305675484197559285822089925438227864850132323610451498168510506568023788408321728803833761387599155849065312 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c118 : Closed 5 [⟨3,16,false⟩,⟨7,2,true⟩,⟨19,6,false⟩,⟨17,6,false⟩] 59 :=
  certifyBlock [] 267 111399055671462959497404796876129823347335170383083750316481774530583736765018866193741600567389201154327381700009231379556876727167593342321880648294094446608534993429073653153387509435138501716967566526176077508671807512775031692576699856454604642709748119754045910252875843192037866388517506287664550419454696113364057747040548453131422134875655883413411221603925630637502755312370688345243066057251153328349221051916504754644634438615044710275213257039312833244110371943820045605936663391783196510243592187887694357610855511880729072 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c119 : Closed 5 [⟨3,12,false⟩,⟨7,2,true⟩,⟨19,4,false⟩,⟨17,2,false⟩] 41 :=
  certifyBlock [ev c118] 231 30142179049053494520964735002893619105326042237251453189504153416423067584548632518823298569951069621247641002525550695002394926491935812573294947377616165675101107488643624865439022775468420444618962614194759738222340270807413794098797812661645692859907115820786015074215415463233392379558916634053020125315917654387959366574729608146186846519600791438943265247346680083536737088166140477317548995102220342153137301286053223013214826336111276466612666670323643558681806676603773134940266173792759 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c120 : Closed 5 [⟨3,16,false⟩,⟨7,2,true⟩,⟨19,6,false⟩,⟨19,6,false⟩] 43 :=
  certifyBlock [] 277 247078830601266520152659665085799618611512041800457684127041231385037613704510037336177907833331727285701617573528400654154206975970360075731516867181580930419016537687451079242304913486984869522627615433882909562100175123478151663808201192921520136119280734554836712013104389903356853121475081991652437574705933763074756826013278394132973832582497210623405991576849183856096317635225870489223386985982160663938304569192906269190488568879905390531352680517107661852990887327889985464604462692932137220373277025393980019277860448327364083952 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c121 : Closed 5 [⟨3,14,false⟩,⟨7,2,true⟩,⟨19,4,false⟩,⟨23,4,false⟩] 29 :=
  certifyBlock [] 287 118247034143034596415775956277205569557629776038736876170202402871675908619892704770318448942769358862081877091892180987055350509045814188407722826704992829696038150726586444425917472331584625824673584696450815491426260073221973678850412406228835416070405664682498181222020904373136607377234878473325717765243308331589140811537272701069041829550341527253040924751827780558202682571416978979146080715668871859201314143791516916652778587011254822558047635144110709738908873270434740831293431761988461928600506940855354143447046849549012650596726487659065125520205655654913082235276854736028144 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c122 : Closed 5 [⟨3,14,false⟩,⟨7,2,true⟩,⟨19,6,false⟩] 31 :=
  certifyBlock [] 240 1609569330448247883307232962362060068078085120416551920727796674076490017490309677294237238151302560058496802972959504170171392359496311585109013302623093052003547167595799413043373465459352363662919552844252895303207763285830591338813413072840178243260064663577564967644294210335836766274128652608457985135034356552233928889725215607563311795781079466744468335419518616070790303205013787684320843223822137870697025773551770310725748721225738049542087377856 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c123 : Closed 5 [⟨3,12,false⟩,⟨7,2,true⟩,⟨19,4,false⟩,⟨19,2,false⟩] 23 :=
  certifyBlock [ev c120] 244 1320841974184717755513968364525749693783328338532818673533751708558095916009156458056307158653027030504809728834342359136823547797899361881447218514318074186728942500209290335798365746494504994900729173149964377509668243514720635878214001926098086898880995868028828597288622352030763284783575186031933563135853625076516930908326596920725393489048968435560441223164410877802712552735358997406936624966606949697038993998585718171250267864330510131890924865986770382750336490111662933161009911743766429350792158810099465639904379383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c124 : Closed 5 [⟨3,12,false⟩,⟨7,2,true⟩,⟨19,4,false⟩] 19 :=
  certifyBlock [ev c123,ev c121,ev c122] 212 12450128468430226625761340396967782897917491030306184125233793524640375843403774952678986180463790960294648207251133888406530625154681416931803983451666528496610261033730312792036107544421840403713054685722927589731438852449204386208303101277970540238655489211889484404657762655086193958554440759641741715954896646038365727101287009817537111211730810366211811179723846633168174938098416526742662706348383085738710071782409719 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c125 : Closed 5 [⟨3,10,false⟩,⟨7,2,true⟩,⟨19,4,false⟩] 13 :=
  certifyBlock [ev c99,ev c116,ev c117,ev c119,ev c124] 264 5878875772796998942969518565502433317794429656190928334508846321930036202894605565321641328401212900878018010152292720381726822545666879133081320227609639759455206462704630407117933413435301651975473793859314038617665781062202218711581664185516547983888236503696284826674945004553347434862733438412902681200669685763642182163171516297944683965373416498425129531022467179372097823036760230872186275172387866608874772386478906556564241371764490797381403195890939997122295287834199319800149605618888973960277850250607689466580817996758823728689990337777283647857440909211685057443095054838263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c126 : Closed 5 [⟨3,8,true⟩,⟨7,4,false⟩,⟨13,2,false⟩,⟨757,1,false⟩] 17 :=
  certifyBlock [] 261 303687193442300150771612310615752736776027470419956754062763825486566585332840660037559365657925746615486219358504268331164492911864509827559244494127436326744694340770543939620899264866018765458222520583847174082208731863271567054178099166040149881178324433254175139008137762469943507540770436784598457609567979769046113545398511053780888868127326321768111234049260400253500743275164687590857133108692194945661157921338015748941367051019916178259426138726660032154695016636391578400091914121991100897375494572889903789961332667810160 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c127 : Closed 5 [⟨3,14,false⟩,⟨7,4,true⟩,⟨2801,1,false⟩,⟨11,6,false⟩] 29 :=
  certifyBlock [] 294 24318832117169658650379502615860030111151847912063044130030854239055561904757462431554278228590432326090357853326118707950106271915515446716805079804830987245317615935919995138996514203965985621480072021710324938862254168994413247963024432962404881029712921595072955575225555052008352007910186624019242325950924088281472254413622665179617396545401865983688889962521093567851856469628949003652748100379430330651205945009479422501827408194201340746646611876205235064054876693378026782578680790238664715916994039613582450830155183717159077467769003628215072606318489494380913445471295344545701251131892516316999942640 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c128 : Closed 5 [⟨3,10,false⟩,⟨7,4,true⟩,⟨2801,1,false⟩,⟨13,2,false⟩] 17 :=
  certifyBlock [] 181 191126588593904887724265111035558932277554485328961326548509823279813557444531926934269338962441951425553869634395772589635699803158610083131229674645367539146045678123251953077530661420034881557548565279827445987388569378437815613042785824107645740500972372271185286288510216707811899276337283385808574112052783303666459274236956757178719314564509438097253695747816415971854479712 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c129 : Closed 5 [⟨3,10,false⟩,⟨7,4,true⟩,⟨2801,1,false⟩] 17 :=
  certifyBlock [] 233 5321837890077825016044684771602293453349925452912494746666942398633144595563960798896171364103933296270911105103502912548553113028215717988638794632620368614519936892598322520428858182010236987740071532791440622763498616073794744257016299194848145029589103107580605808259077948214005739194205348641853300947829130788765206649422268772706876270744740509550362990662883468018226882821679492287739007662274057806296946377545991757294822140533189700474884946630008938022272 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c130 : Closed 5 [⟨3,26,false⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨29,8,false⟩] 677 :=
  certifyBlock [] 307 58781172559072473293519054970774322140665385872883874842594551651216186888727270553993623065112341254814253409364745182596853478505411505920044780072491834492780638445459959833629537666560006564454161398551041205208412452063263073738979873424397021565857600430338932990135963043249528169591888954016451426123228322625786308911766558040525220219686616959427609430170522503082320897995848059012274954381865197820174588666561951277972749008995069646695658510291284042234163612800009389197477177710998916596743266427595690717138213564729616715867721089834625830048082721053678457869550214481426474873324739316571673448770841812854020168847362863171024357872572662653892683806155061263789721732527330281541844902811068038615040677111954404192 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c131 : Closed 5 [⟨3,26,false⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨29,8,false⟩] 607 :=
  certifyBlock [ev c130] 288 8622051331724534140859700740736940016336444819560604922239743725809684231209851042729745875307691520243474426766986627900026583294663305764904235380673551094171820803734809333601579046858914381601602578805253936538708558024132078411046807307438757062707308948957126471139132659766187458136826061144860888241901514759041711136896094562870675733191629116651522230562469723044501348802293397464782806891822512266371140458619328745350208750465831350468000541858533795378223338377140756133969438454313984210114631818032529862652326040739479729522171917708958692310132727795677198165443063 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c132 : Closed 5 [⟨3,26,false⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨29,8,false⟩] 563 :=
  certifyBlock [ev c131] 246 541778658203950947725391921767242366017759917053201045407718794127727780013379575399390957330583560849628595529620078384398982348735434163919068621837490741697669081071753913492244765884231016368073010081929950474825659054651871228095259877377992548473829393321656019959542145499808007442464144237094744569967997641959900802547440949687801210852232789244109929664672269927581919317297520447243290118144742832068488885068489837558679802938127428018122631137141712720173263409262756874831182135799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c133 : Closed 5 [⟨3,26,false⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨29,8,false⟩] 499 :=
  certifyBlock [ev c132] 281 75954762974308982688527607095337563278919246136553540789417312869677871417244050244011379508517873622355287043830028543674004039747266343337442062933922477263120210327176828421930200003152409307402088637132359839204218900496196483436926063295450700736690380228236434364346608429955628751667589271116660533156960037713788118402884778008385486825749255182744906929803752745905147947143108777394605128145429104081302163704038305673113968700052655440599157278599554430800367458819360418225085827890639828554756030812503941568409366274069145197891307733646636819765494263 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c134 : Closed 5 [⟨3,24,false⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨29,7,false⟩] 457 :=
  certifyBlock [ev c133] 249 725638585720425418981621748788018514434518152419256795674717061486224018571248710175965879507490536452241092567864724992603779265843868852671900117492596254733921361638979481205396781811052241647767684546581081400993786747029098405567556634896085767092788010777323193653271404797674785047006356985408055713886801750708808925098194402176856491351014180907916587029965630771096935248633378147773421556492403634871183214787407328435073087521837446923189397122121307216134660430215001096645978826338931629588983 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c135 : Closed 5 [⟨3,24,false⟩,⟨7,14,false⟩,⟨11,12,false⟩,⟨29,7,false⟩] 409 :=
  certifyBlock [ev c134] 269 6459548676145176349938271447633062849223328155645211741573678221931968891181854489783736276987260255171278887212805995869664097956017033200014742621460705860260940352408246983846547642300745611747753547686920395505713093298053005714132498947972623050947437484420149457129587804318162652270647245352958176779752540517864175741816133710725844028702970166419138300722776159884232877948818166581143680516514843340796377289404401057152553731487442746853095155193719012823039352933908735942595931692263262785848247811383499959550471738816997696687036691154639768281907703 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c136 : Closed 5 [⟨3,24,false⟩,⟨7,14,false⟩,⟨11,10,false⟩,⟨29,7,false⟩] 367 :=
  certifyBlock [ev c135] 252 7873859309714902013001185177738781799367103218214277539158058540593850307549000239884531286852340217336305636773622631168564000549794520743189337517284105126360247868743525164383278586396634560652928447606742713412633161764799177181109138638887515910850343892344775433885516355522091678697503317981705395003135187283299473116101237041297807268783489152012402283487811894540866634939815095261509028411479260140296728887838997200806431514358842888605254023570746616788565556776491678442663388705403124330086545592364369264817552114335180034939840261686135436229698879991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c137 : Closed 5 [⟨3,24,false⟩,⟨7,14,false⟩,⟨11,10,false⟩,⟨29,7,false⟩] 337 :=
  certifyBlock [ev c136] 271 4168408195666491787792147929013818154595642065337219279670229181111540532658057723951652795314897887074784832384215072030069229901927941219429609009675051845455161751290970765117406270558049103493190014416952728323956612557354412170772381695467195140796161095068626773965669139640604845091088660421425999288589952518319674729952339953827644984535863910951217805042880055850530383537146928537758805384645655991855645465838156532763406810996997013800084115341225728500066176441874447260324100738173824856679128509894522049095544907088572701607573580231760429687221316087671336783114820367504283763191 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c138 : Closed 5 [⟨3,24,false⟩,⟨7,14,false⟩,⟨11,10,false⟩,⟨31,8,false⟩] 359 :=
  certifyBlock [] 291 20162488006766308209446725553748048596211470503637859647673975472523871784207790002231421300776476467128198032342142279769666194106700305984246869130155689460168327209986038670058342826559935140777634558663132501342722531933957958389904230560906388266903897146335332087062993780799120827939300078008916046381234467589789351830462412873511817057258366399848403998282104516930911713003946716236700990306446024058063649501130805234304537253078256200875527080984445263530671574313763667935546891423063773527005946161211235822828677930095504251944410539847322728789149256629427647602939060806072203418038178178896380822215460684685273796964703228800648082016 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c139 : Closed 5 [⟨3,24,false⟩,⟨7,12,false⟩,⟨11,10,false⟩,⟨31,8,false⟩] 307 :=
  certifyBlock [ev c138] 284 50909276643007407982180047930149342743342961590784535179264645178820307779184602883392622891634121141396967809972619779692574762457825523547555550010320993577230467518604246834725821063491190083036376405803285414376985261560412293158632949421545390748888811381864597115152796089112356782845281051507810817846249086387771412206579114826860779010340350749733201789020708949137077832454290142436694987847612609192116731497671261616482039892745798278342538743364658197851072876979682888393029094415549316046640709932074138295847688655321479449871346120473674231 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c140 : Closed 5 [⟨3,22,false⟩,⟨7,12,false⟩,⟨11,10,false⟩,⟨31,8,false⟩] 257 :=
  certifyBlock [ev c139] 271 124759786091356698534164294253681551222519797670725533277948639497471557945425495582742263469751960951412177869769327099570003535296520911983296346648548697019582069879181176836551666990414200779535951642840254171936704291772993547888801644310394287178811914819417623231484784851015275973204362869614834648959391314051403626889221942648440049678262952692121196897007597966159667454866684345529999306976247934139526580493186616126122813874616806664512681146538374267451573669156136185904601068221663067322068425032558513244811640329013218525809997842914773438617480690106871 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c141 : Closed 5 [⟨3,22,false⟩,⟨7,12,false⟩,⟨11,10,false⟩,⟨31,6,false⟩] 223 :=
  certifyBlock [ev c140] 249 518164410496403801520111481187260891809965684433186071250596473884089985167346901185228048120635464123848089336830492751921236572760005302955824129173653396503223174491461836556291161349217801243011518762881203549796440321636467107658064256790510684626728559858605972715085352665479349453514532919339234018934779627892373691486200483362883770208356737451788153204295849920231179849379079965220548237925991614554379655020868168970186002322135092483808896210948020687153224045516118767883853167354577107174658193600969477686115866866312303939387895 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c142 : Closed 5 [⟨3,22,false⟩,⟨7,12,false⟩,⟨11,10,false⟩,⟨31,6,false⟩] 197 :=
  certifyBlock [ev c141] 205 1500373177820830674429620333312174797097254253368114019621357292474896774162968758692112868005984869299719505765143386168312908363564681653889707306882926543795310094196057731560103348917994072956926214159539873905126210904927412905292734399421448734491619022777198183989232503650923821279423906144033625838333302186386284243174022942950356559784105042909516272914505293980188625935716052478920702274820677712503623621164517300791116279 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c143 : Closed 5 [⟨3,20,false⟩,⟨7,12,false⟩,⟨11,10,false⟩,⟨37,6,false⟩] 157 :=
  certifyBlock [] 285 148125835076213521504202553741959057746660425068952633506548320360962851739837341857074198095933344745387107034320146785434098552776023521743172684723142272656858860226945404484695411950141103149855942968473615036456766555217673912656858552738552211828591996731334149691199761303495899503560640231543019485394557830788643129722108506986977282857978265740644952324328450251122245612999908429865094552828331912180327736766928307815920062515111853270253757393909496855559916260044547072329160941629222828170531170475722072211260359834694830515818191063178629058781564954613626405482950518209872368 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c144 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨37,5,false⟩] 107 :=
  certifyBlock [ev c143] 283 213758064001438458196702243841003161459523309213003244326021336015979647942620988843694117774346171090914181265790561265362134146440663979590186636923067875245919575607645084123037559534099174728888993736188977075859822245623983222600928775752353823964715575018967542843262111115195927621676331325838254531381001515608057274732028364057657470683469660115332950660868151849821553955940024326420529811618339918283629553147770235497506844212188809110158409644118951951630702456610295227844996324122922072832566545606342659313666518260917868398348958844454087383204517614785313449183998327882231 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c145 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨41,1,true⟩] 103 :=
  certifyBlock [] 278 100745529422156762613587472583958474726478825098466198321072464097577142424348901593747853186149181718044675218434414990870940572076280541809500496480029216462513273993227446031295858906908835317620017326224511045852500517694577766752265234624039716380161259284871813908779674543187980445928082683451323308976760950654829197612013369664463259073619063795764089728832147705670846817583325389217914024229159487313938202170597161286502349961831979586541240601394896484483271606328198001572551331664268631302038588234673508334597226919851863224908778110454458242011209244697856506126919090815200329592832880 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c146 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨11,8,false⟩,⟨41,1,true⟩] 71 :=
  certifyBlock [ev c145] 288 3200736295594757487717089291406761369854176808977986298262162149258562746215742915511756866811049261222122984240426699076792225660307641620878418547892339476427854870131253361559676265048799115918685451476226058645881347165943205988810168703839516361689089474420229521865303021003667300034374639942013753781002005816903035631407215026298397388911026912468827066763367937162273983506005514157885395404180295431281078987369661113216357726251666554966025063318904801338608214235956226977308560774583664100918640461761573365253080437159289658615911120015459811220330543485235334405283841374368247795968026899772347049319908366777753975962381630800375 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c147 : Closed 5 [⟨3,20,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨41,5,false⟩] 113 :=
  certifyBlock [] 265 255963425434093433645475165467704795147529665662639024429455997709624360719430863975184244849321135673882813764357076046425162934763366954983962421506747018107012885937439270762224794411648686287608334724731707830537866997934264726195832087520541076723711874344161319719466381745485060131953693330037977658570494753669809075489254821054770171859463082750102298203527030975768358198663674701215131568414865337447986340733967027454103796794428882463434708779397898385019799740303164537760041938130782972531693355071157749996117460129979395894102032880 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c148 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨41,5,false⟩] 89 :=
  certifyBlock [ev c147] 265 10508319457481543908999095160433385348873166501352108957016526301999140417406867939313293603180149809111803320469515437196453448859138794711390820761210055650359736746461180171307903258796065972167247053054331274005632637013031274123929650021473926353185107418707540171205528946117935025209182578228879312348397967506117090371248488014155768409774084520576323732910995894151888706667660510039327952487298444662169180429053041906126679232621529486213451663027514124142041530200415180026261074423729368997205336156975102577156575662399722070848721909948781563430754812407 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c149 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨43,6,false⟩] 103 :=
  certifyBlock [] 292 3109378750473071249179184072302390877015668745779112807911390431338603728682034829248992871306513471669436342188139075904825824137886326116935829587014436384424829975995468053916138952936586044248959320348523768341698549180934479911573436688109108185450059736725420612049677045603882758069476358017362584582015452745629279622378649389783558115114401131529403296088741036429043636584586665546818389263240293178154477159405379447593945539716747749286124054740729587465108572149122693197729248108777983449092152362278959323795913691596981023017922085421101273856602999203395903616182318174304432864 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c150 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨43,4,false⟩] 73 :=
  certifyBlock [ev c149] 250 3936427028792604698655065518068959575678384874530575139864667988356034228607323342990276090945001993800056037580956693225304178518686743412298503421804209698889108610270498418014457532085294805839069555012073899289435848377455396394817901355107462156411762394552789131002512160494863139436028483675768409055596121212182934671523352477434201675426969666821212350432604472183628061111753028139155782826193391907657702891767732360640901810678962039248434305415274283476595422125685703262002245843449548947689609728584356131292838172940815948299576246775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c151 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨47,4,false⟩] 83 :=
  certifyBlock [] 290 22252463472071175485352461781437804223354936419887862147228234436228039852472501044137001763570105553800166846471925366870474758548742963320787869692545495188337089700142490431692482545979508967635260645664323579872936708939760298681854726514330094323785848529823671967011310511852859480716369619947743549925127994188212122592755307066659678467101378464748879576790223474306177804841305230261984292652582773572840763238051961721651858373123594518181134928368461293028694645209997443605874812984720623777883144310532835049050468152442518182041375267263642332791676741553598466627151481536146145776 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c152 : Closed 5 [⟨3,16,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨53,1,true⟩] 67 :=
  certifyBlock [] 267 5375413857994847483547883656235423726902823256104216066287305147869586661104380539733985740248142845673794864909688675983428755435385947658083121821859999680461370584747299136719091418811974036200494289545864301882207146254030190251465897388555818757409865655413468035479932807952276260538202201050976047759207501740442407587512449278545569461233789542104339855527693340665626988694709882723264932029931819101952298499748186472193688051766662211331082561784759468301603147733915991427273100615126506843431710174756808025164280822414994359170587212690356896428384 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c153 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨53,4,false⟩] 79 :=
  certifyBlock [] 283 10509563368585973410647465375900259188577675739909525517817526367413630119421222379882965436940957084322278659953866679280715223235061239399031003310834270836903179263361305294502454647467674023589624473969873131959112868913111086827170885079086766296113120800101385363467944593788580060357317020008662293940760558973832027883882569303887290859363895337973336065656035764578500159713679246006195694944240730333171280640569110975183275238695914283058690646569930904136192509845207083704955456369257783594936397537587898567316806026033210278510977553035348492402591631705166152048 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c154 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩] 79 :=
  certifyBlock [] 222 3506264452769628846252508453800467739951935650104772057896290001459308502266812797896534654896754067683867176863337382176907305672322377221558299253892862095355743522374757030743214005758396301191658985786174682271024690334955668211909448289815763626484572109885644500127844505185623525494297888539037501461248642685075042311176721081162292085102660586977392363483138658846965561051553417918272969610569407825892845841104101717752284608 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c155 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨67,2,false⟩] 71 :=
  certifyBlock [] 270 13523183563602005800596894344960067634445927481316186210116422114999017069981729423475812637158851319311061056880136355875189405883071661556582232115181284421279360509368350242990305610676899617313228810764166084342130894895991491202436150104264977800225636575500431741395724117273643590269134764945168258608548822450439647858501564754203716773901569079054251292272653546153200207373308775743769706900409346104292519394748653255085320819974668219719020148407597468305440868650278876746610571960878376775135985523349824302890556371168 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c156 : Closed 5 [⟨3,16,false⟩,⟨7,10,false⟩,⟨11,8,false⟩] 67 :=
  certifyBlock [ev c155,ev c154] 243 2901436258189852302013211729803097022618967549663853181038690943387192671545058810205093381645541947346783367133215232465151612248574587639762239954401195725717724874438223309728820445372587704120212985720360487068298000419535604870819410956731336854059929013637219448966428856389566952782651330497079542033855818879366965061882671123294932563579636474740994890706926768797893342535378708117550472384397672195158519944437247654591406134236952301260594443476793909706330123243271095287 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c157 : Closed 5 [⟨3,16,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨59,2,false⟩] 61 :=
  certifyBlock [] 294 5577319958770546178838406669954825619088463172815818894627401677242700433883909087886751119445405883772749726780916178624408791414729866254511539770693465533338390995448547463668675713047073632855609182714052859224938052014373051908423246670497173226805102859661597578638574431871728851490654447123630930769213367695768152128759203544297694093251320220144744984175429626176297107139021665289127264359722816499644446659344878230073260462630335727115765457655146192579660957163622344298583793950583177550276159855595689900988377002418518402655999607648568091196913584871307233073308282104399950432 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c158 : Closed 5 [⟨3,16,false⟩,⟨7,10,false⟩,⟨11,8,false⟩,⟨53,1,false⟩] 59 :=
  certifyBlock [ev c152,ev c153] 291 140706511502757356199603803679877127812292984695968169913767268400645325645214857360243084742710426293430656482934254775917621773781744559228626080022712310878071718282706431566093136465910174760628558115771704070326662208173475168400969398582715557526068259586696058583369585368575854601974588247243229265668142970082720102608276306070149805895767956316056682507627923590613964109191522770947584204559350385274187135358598628601752969570527597128754016118300964298500825298155602669353554541550795210205042538845305579243047747663557714057248929556940187280776335756190149432882540840386884186826838426820093116571472826837298726020464250460878703657975 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c159 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨11,8,false⟩,⟨47,2,false⟩] 53 :=
  certifyBlock [ev c151] 301 3008639918843930214497882122405611553974965373763463704516150456528896537858614444793770364148137686158878399741684716618488269099954519220289993462868531862639896486505158537653366598439599520910352548458768182630911479932824384640572472791107108943154037487932505401830005028414045097586169098348164838787626215895325272785993974525953112020464453016887572389015124218540031679809719254228808975908278716718274245484198019835319195188021902248432670547758477345089466240547216204274124362582616700277062984825581672103476067303389091787754996993410176653771101734279579692511347330030414091772215257788118933827064667214440688698647631856119 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c160 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨11,6,false⟩] 47 :=
  certifyBlock [ev c159,ev c158,ev c157,ev c156] 242 440488381682464610259389243871151964278214186537375921428559688204995915090335290532004685012670239873726371950974397566108197912424544404598178987179010814905135670745391851018840478682342978826435291889962428910807950905903080894914384060862347496538063176611226374751050407130498956528999804633955052616307081848853114008661611740595524647544865213213714261794266198823678898390972453608959591893307469166873863420656493701885693010241163001077717142536503892344801589078628400119301022812151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c161 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨11,6,false⟩,⟨37,1,false⟩] 41 :=
  certifyBlock [ev c144] 283 11555168976220785385700224664816283664693269610510064327454001081295285329727344420444623986812672831246015992937266562018653578575228662807032973969424918319407054610496611890017136568348653790680356715868280379630886791433036944384020392727442900564917822703966723858786053055449552829747702959876799925149113470988288451058308315115286168738250842870756227412272841501290128480064487524940119876863801883586829634361978598280876568690146663598439054122325744085884505101393078432669465738210717092104269697634085839155829354920944733517659835277533736273676776322610374794315494361133074557213976129318615841773613365768454647 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c162 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨11,6,false⟩,⟨31,2,false⟩] 37 :=
  certifyBlock [ev c142] 291 152823245029374940542832610703642137645936572191281047674768192281342944782167551997770337023714522124757010354986704944356598044654860919158029108996924171095222852110278548504126779576927766338083144252480500442006949379465523305948106590615958559230168452473926166441194979975318229950585722169642607142405913495672494135123379876891421464606882865812819891907048311244634174271352459788482054697811648540755464639102444916982957017928620739145587823854745620993099484232417822961225250829808678087215927250674517065695307739373097863227511138811540661697187858980563426738680120162657895693377653426574059872704996010828726775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c163 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨11,6,false⟩] 31 :=
  certifyBlock [ev c162,ev c161,ev c146,ev c148,ev c150,ev c160] 249 3384976726000483914743062084196278532258841656159876169817925870868089737141831683391450979924488414207421804054362973634998464329602700561805642566770455939866953865428950858083238036666120790401667147285520111548916857553270736398005374001027253698530733415895928822989938119467983952723045058816950115897488506692737070397522767434903319547625891302639585750296421664486480679666968226564258956560905940953306841384756153217626931396123800194006676511253281180058665317458716388188100107505911617980543073635237590433805963089282202179945558395775991 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c164 : Closed 5 [⟨3,12,true⟩,⟨7,8,false⟩,⟨11,6,false⟩] 29 :=
  certifyBlock [] 225 418931195802097700318962556376090475174104800218896324739613572876677655917303836193922841008404708142122020304465615070032902451069634696387693175185641289113268977574142193642052072647785710889353880054902214830745537818860035580368828804855016252285372460005324092916503033042540863356593746656829064526344443434700247432342597581189358701913468213546945785452157666748599637139779359377618552500844986712434015804347300351309696074220697649520 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c165 : Closed 5 [⟨3,24,false⟩,⟨7,14,false⟩,⟨13,1,true⟩,⟨19,8,false⟩] 359 :=
  certifyBlock [] 278 22445636242401952765656369070410616469371507267544718159691281919511989437752102667478525454604217853921767874540383179881369473600856925849343646201334882467271245310022838957941430515795650745999127174284265272128615986272368119659001798380993992166752229455582317165829044410137012364166003780970483080162075173466414817224512651933363901768851162411640991550971346983239467778158785150536414123486391834643287880767680596038054371449362769606227841189894352619920476565507255713276583483243662105477824875966513428539201865787683614950370160425725554115166231914413428490798849776115912348939026619367473766048642990780592713101367413824629951899751555805704544 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c166 : Closed 5 [⟨3,22,false⟩,⟨7,12,false⟩,⟨13,1,true⟩,⟨19,8,false⟩] 283 :=
  certifyBlock [ev c165] 271 134597701324011251250551540016994727811381818021953850038744756853673536469068901857553764092842618449071080888281558166224967289658482297073060628739771163457300191265410299915735257133589369750704610387326540763784255347299331034124312855643394723267782845881269899628151884041390810129893637283677279287336681633951073870337347386651020031061890691689862966436439462833382122868517936566245726388520973819632903212992824757712856793505686425285070093507800238202149765944693783661894353365228631694214014335331002922006240342934548071167886078871480967419378315550816241382272563585848135353860599 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c167 : Closed 5 [⟨3,22,false⟩,⟨7,12,false⟩,⟨13,1,true⟩,⟨19,8,false⟩] 233 :=
  certifyBlock [ev c166] 257 9587086869474175618764746889097424193246907898381316489511652732772961400235205613481775466834966321374447110490879895418210601734301610705486670694090960498312513076286905523066526024333934198565195810759010219793345360465990399340899157518086413196168637296703283144304911527690482266635763691696960676659237549346258623325726605090184869139126535343468794428017184894203335366840535869004919539522882659659383599381133319074026240346642558806468995987337970678627878795265172186488952279239681294833660855786825074693195202411815995914443520509860768374434611987128916611014338904601894552055 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c168 : Closed 5 [⟨3,22,false⟩,⟨7,12,false⟩,⟨13,1,true⟩,⟨19,8,false⟩] 197 :=
  certifyBlock [ev c167] 296 231874446741260724878465496425696095378263326543106516989761803532435204601654751548328073982630108209774786572745040155264972807941560729554860707062280100627180514732029013049895020637965351960118688254768554485600307877947739018871251216316500725077159604893914004010095247245778672449457740628856907782053647741228030041751589932959069629322925361759671988748462169745746268703145121427056729669757842118459786947347962759066725976094025624734650006762618586150506548951687260886927059256345585903040352317888398905303780002511837355858525484972631195348554342178016448010082542784753104560836148304669613165242075247843436203992121847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c169 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨13,1,true⟩,⟨23,6,false⟩] 97 :=
  certifyBlock [] 265 24501245159385321198240894330608409619899116970546797992611807285877732769032350817961723970460513299843606867694004476724012373662261071157157896387530553732648377096150673140858704608784209938189502230928486000375481375278229134877313622671502398113885834453980640431719899510485157926498875856899505422622527398488544013265425642504929188848273885032832644396646983206860638485400430438045810263048480600770064392489819653866053959545353144279051014764285139184889596257043730082454669868990810034363213789379993675394088333654213946176401246282456340412839196110232892988329693826893578736 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c170 : Closed 5 [⟨3,12,false⟩,⟨7,8,false⟩,⟨13,1,true⟩,⟨23,4,false⟩] 67 :=
  certifyBlock [ev c169] 264 112159650151282253874525003677299810873058432711974558713094726029709419379911295806932008760862224031163075780744741326676502615096717969903834217310207679639665755566553254611324652571377991126951980370463060399870346037967322203007665492506739003102447956443513982230180882388366972040428054800883561632348544189592832602748364623486985132487970565260089103596225305719931788392301922489096981819903054908283030084838098011630453179541745824249429432505890417022476139905600316388767122373663065536050774581569075341508356872551122063928361616948449000536425788569576788500772504480359088631 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c171 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨13,1,true⟩,⟨29,5,false⟩] 53 :=
  certifyBlock [] 272 905776706742154894706934638864108731245404834419121228435212394228708548980387756844707428522484365113816000519717617357198212154233199632687593357049019345860458078928908622486789523547659711607794812473979036566410979524417649496409298624875542040498639177561488688234583683959582188626861107695158257666760577983074995964953168025062065727287050635735259486026714928979423291110662527430824048177949428639648149328027988692454497489249965131480525529457521536072473601765609499612399230632330765608896797897268909561875318474627130457461843155507027262699958789177704816 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c172 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨13,1,true⟩,⟨31,4,false⟩] 47 :=
  certifyBlock [] 263 6642187308380783606549307484420489706437238700304506248448258532833853043086376219423761781411413446894255071442011104432121965149934122375603722063025305409639770778449517615620707762406917297434214364512094363688885941539557849749601228919490930125386386022760597316889554031581226944938921354977785368041394559780253576835656236752562670939956791400714976883776738440330637272844823858466940138494312385020039438251593973299550502374048414651490862793500862776880833035233667761765347174387986650134276552609197520120101478824291982489747400524144 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c173 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨13,1,true⟩] 43 :=
  certifyBlock [] 248 1872421114231578931696778211256531659025415999360276413076033154676987998754943236669421026861040281178151901995656053690385485497463214015406449775851955004414527202175018726789341676158704720809395882654845225534550776213520733043019203894213490450851578114325675581365045318707811357734825659394558693133927533568812109586611937121322078600920139337915876174988731818275202170111770379852265929992714916166507761194779825058020078224873290352666465172386745035617285118591549312413568369987868560583480747806763150839468934955968 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c174 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨13,1,true⟩,⟨37,1,false⟩] 41 :=
  certifyBlock [] 284 1469618232478770298719656602587869295038245905062301471213312053023563916864644443143465873631856343849059872475665658982973566496856791480676558827945075527138155727932886713562050809936586639127965947975389184377718339383734784675385629773058939606527048361575410806037263971281010831677174757518414856870524780023940082927726871554999359865742090995990675123098575800301560909131725575871930131842651252674391272890926906825310490622668372083627362926868362244110009686361267605447456335714871433770931296410364219098587011236750748544252044319963483881877508135657248178645108518758367451410912 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c175 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨13,1,true⟩] 31 :=
  certifyBlock [ev c172,ev c174,ev c173] 230 1309825598675312881291873910621399852235615119467567086640153017191528480211968018861418245569630344912219927720167433120530764588933035485145379452921886343317275032397384591056958474758742084334813031915186956812616747872854868556255612104681027760271957829619539922912741184182828387640673124880433357883601003038708283922697811931149060652421990817982234435164435118958593794666360819455332569169462170900802693489478256648116719873401212697442735851077810879631052978138317952360321099020961601634894320011515266551 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c176 : Closed 5 [⟨3,12,false⟩,⟨7,8,false⟩,⟨13,1,true⟩] 23 :=
  certifyBlock [ev c170,ev c171,ev c175] 293 4577779778409842388247169730770644817655126563195366896176545575985780293036607554381088876691611849140344340097404095793201853068527130238461897074797812057411446503539467569603536481710972212810533715056857636252256415828784339051546696925112649763817476247434670043134202417264537327103789350036836214323672041918326172966461240441221731615189132979699474263545084248199272208387762268818216862859330807798522766773039387995696918078510716298370804111445731637724837690394484314214158574092756178906676168057850201311363946817522654690350137916931686151995253553345159050218946486865914215424485299543537525908044098180577068757514537021427107318638016197685245327876844086775 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c177 : Closed 5 [⟨3,12,false⟩,⟨7,6,false⟩,⟨13,1,true⟩,⟨19,2,false⟩] 23 :=
  certifyBlock [ev c168] 298 96863065996445945592695446782127201620519609235192381364014725410495929341787625322451632396800223565166274908893107919399926747035588343677157503341451813475515066100741473017057392031185474827708759850646961545757486404753406403213731541896221583924624603284535974424838377033264423263352561005722888329729213738279002607334195017596542225952134915408354410511661640088866494025401239800135768924500934458789781287651153226236735497514485760685888331720112920248151115222051785074796466134807276378798045193587006567651884154555664463826606782472781504738524947224808351059266930856266597800692724203944723921171331198091835446749235972196338247535555740151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c178 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨13,2,true⟩,⟨61,3,false⟩] 31 :=
  certifyBlock [] 233 7829402433586265703563033081284328816457898867596320196619653995480403075422558406280612953680287843345125767498025243369020860116743198287815705515510363333013812367084295511188896669451771609083905783913519088361829663449484210800250005472143054822185145387843869721056134777311847662828062553454367102258943365529632865850633364539205755700819381037251419981587573741082857509646677291480763160589998021793541296198868286698946794565115171080618860542995528642845409681798693488 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c179 : Closed 5 [⟨3,22,false⟩,⟨7,12,false⟩,⟨13,8,false⟩,⟨23,8,false⟩] 191 :=
  certifyBlock [] 300 86055131914602533679323475681396887202002219956753383273089076303261948935249128047847532646897198945577595356621870648001967247023899663569822707609968781861805063628207376306554090128769929845544534890044245511451513127334810420689135067870752390588413446204412977686558799646497380648258894097145095743126027661876204522195674812023879475172263176792933749268281461223898793471089622252884855521102244999402888286691150025939036579220210979504953988641702782239551390751565224399628147091321215489139509398957028186638950117980730988199832004263214225176472792981759428881654425821435671548108987211980144441586716010561317569098253168 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c180 : Closed 5 [⟨3,20,false⟩,⟨7,12,false⟩,⟨13,8,false⟩,⟨23,6,false⟩] 149 :=
  certifyBlock [ev c179] 276 4294677638426959914891173459896765500094225141128357567102017328956429662864859479846622277813216562785576388441999338281023677067681568642331992995715198507301127483517714033083324397867512789927105242506472090850761668913675977355980757494059298900503876197766815085096041966128547779969221279015330714453511521747829514969445133495092200062593706502930076779849624789439885397586557513928054364108864834351499393620598100292491133918679469750435148438832282860817884632274219899683148512457815793673430685880880244388361492543757286894226845711912654216593911 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c181 : Closed 5 [⟨3,20,false⟩,⟨7,10,false⟩,⟨13,8,false⟩,⟨23,6,false⟩] 127 :=
  certifyBlock [ev c180] 205 2329363062550174717135035903223063935663445036368704534044637708971148175829211896375808187555727745011680702902566074197366524774247313505862081812226573954064991930701695011246627225591201377209498989933266810648538063227989492671777305662743419327664282913906590149575689461284672637652290376908037697845603370957206923771019557182856810382931318842724307586616234950426208619109459431332934109958806444871078920658230561702391 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c182 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨13,7,false⟩,⟨29,5,false⟩] 71 :=
  certifyBlock [] 283 17447965778218465772327153088911748322795601063563441680680274747008007904958166379750379607710848582131164851257184111628121323463316305110634594396898102953933151341633194889317784718590191637456404425913759854428944849621094912225810628327015282799582496689949607368517553597720068477183667463738940879297455670926718059871622010086437153074921358545445991562666188986404412883298726032650301123987059072306723008568434366610624522315307532941558721507581123852972586643631602649786467445063273111356441800797214055621415017655991719296024505105073324657728977804296688 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c183 : Closed 5 [⟨3,16,false⟩,⟨7,10,false⟩,⟨13,7,false⟩,⟨31,6,false⟩] 67 :=
  certifyBlock [] 273 152778450740164706515130498055135095364259034345860616715176125536696743358113339211769630365758533371460606123518029325405105874602103017723940258480507546743357979636223163622172536864698095247871453945351187210641900360390565218046460129425776624590697731668256598186090789717455238477748157825453790099723235024600474917916184536772557682158443258050823311196308008033322386867984056758345121648731480735650182554078330727226841205022477983199613021590876754848267629204102737213055311160406506143732198929633067637537369170927114322239564247648 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c184 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨13,6,false⟩,⟨31,4,false⟩] 53 :=
  certifyBlock [ev c183] 299 308831244296259423862101698374025027881895962590034841409500017362808782546085402763211166664729881879577180924800525241390839282446808167438387134812194131265564157089314230618289380118084594056667115853719054635723701938617299863743500299900196441590959133283217864703947162046769013844191405190613338255013094598243143891682601722132675247163868596378449583181675627633955671555205711952702390869021396950300161816982135342254095616281572249121546458847629216680437613684711216159452707888375130799558295282564532474147488831739700373944541544605978382829361902811680362747121874640724483745398462151362530267921813100409456293344150007 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c185 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨13,6,false⟩,⟨37,4,false⟩] 53 :=
  certifyBlock [] 280 3374281178181559260960896866202957949404406017119834599523524190615019101319000522608203250744122827438559201577481761358463353041082755002920053637577379143879133996631733412456994712025961321074917547976045555222238117707350935841792188141605426791506036264363576827220486230336926469986741425439135051142600672761130235100294007290545614076106845731613811291193013969667910987229402475386527024651546855507961864720825672635708431210701684650282073680435553059594088719610912594843121640124080881711989382119078534892424094443604713542075387457469060636775445344 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c186 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨13,6,false⟩,⟨41,2,false⟩] 43 :=
  certifyBlock [] 253 197261129850966551910270625645436625675964822995859152594599546947698719132626008973783745581140800459292285486594157741221258717979370308364510683445536229878919434690893213420006652025566540056584577371056859304548721686488144305837812139077294313057265370681562485337258030156560952658448323773532014591512473882950937362594857290182254753263676425781935502054670244625056703489423478631704795048090635571706120423648243662214996694681358654442093975067181993753126902578939290389332178164636876022959026060258578629104 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c187 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨13,6,false⟩] 53 :=
  certifyBlock [] 272 1395569994281757853804817966445846691210078947594392098541775690806865732844658155429960012285526364144065989898122637675736218799769660946906013747732435610469943969223399850695536082688330204138751478547718267615680261059520897143740760237306504849000424381488550620932865213633370504602533819529858442219381439249804047776171390639593053751849911835148789730049842162667983005998974429954249963241959806568990956000347539772088303931660026926739620009684565474720401935609810353754567899802423895954052854631733965732833272223245482247552 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c188 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨13,6,false⟩] 43 :=
  certifyBlock [ev c187] 269 263519846395809944588205460815141205665949209023294974703784398817592221968775215477998662099209261461892596425115789792141906670363959307650195693043973542199311284437059160616700725009984469099681084672710728508339549250456255100538680108778628337208491771433002951300132144935772977858791937884284640055746830717568995140490532878956729645763304475139905862259475482072370417346679118758747506312637306703228068254130944202682995398933529008311982697406094013335486084048078234838494855795928678823493071563976825954065436086420156173927580151 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c189 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨13,6,false⟩] 41 :=
  certifyBlock [ev c186,ev c188] 203 1834734745887458365957895620071515707484127508632126986649169034950615677711095918811075798730428828054256801165601786034039416752396342689542514340129545215229937881308285926583161759212168088181053552743220378476952176447850698648668291854585337638418804868997443793267360677426342081816050951440269584675481640826961127698612686403717715256648817293507754468035873637045673821954925831376843188039059180232261421083219911671 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c190 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨13,5,false⟩] 31 :=
  certifyBlock [ev c184,ev c185,ev c189] 251 529169994794350140344614804232467475006150037868296078388949048335323252200215023536904368296085934982552721674123633855754218963872424265058217174554082068773730645379834245390537367239511887657716242791104479103315915475968104314568375587095870579160258419763379418669424998293148052101082841404173986928131462455277017531781318219117865944971663229935773673968722866817736438400068642617735932270023337688815843598639851331263142238271858006184501446549691612324542103152079333381822815902248257602460452796480418176711930740250448408138750603987513514935019245349139195553271 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c191 : Closed 5 [⟨3,12,false⟩,⟨7,8,false⟩,⟨13,5,false⟩] 29 :=
  certifyBlock [ev c182,ev c190] 286 655683425354445548595686407627427252901216772916136921667680431392754809335736714365049352916156203375229990793382343271211427935764909234028095296899546398899053810504558285544085575536649338234860827804921805785443937128506474438630568273602699845679215417136588097263119441002237161073795969118352418683328593848995716772416615792297334375511263314330135023900238671547295691188189378002821725531885220643920315170640445865792558880434539330154139609033746960013119773955549747076051734676148832342361120122856136546758869010270276786156862937869985746947222176266163266795003044221102478761333764775600043554726558725961942477651471950839 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c192 : Closed 5 [⟨3,12,false⟩,⟨7,6,false⟩,⟨13,5,false⟩] 19 :=
  certifyBlock [ev c181,ev c191] 211 550466873206690519721106544431799736875099210470560159567376822519091296933035971039918214557133313814450815470222171578421721545530804661825552664196652319545767699310309344388167677959962512449819042180013274294266795398681450031960111410207153946261242003496335225798306066308011431997732196835659467462746845850235673517187963211227918906107030523948224641820258445914513929997085450110857772419596330699032685157388316152191434859611717011031537504674807 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c193 : Closed 5 [⟨3,10,false⟩,⟨7,6,false⟩,⟨13,2,true⟩] 19 :=
  certifyBlock [ev c178] 184 284347940535536891717414112378730237986308153781083060459261541654940135933372097196404204630846948875333908854084827458944100403313034697785854685894944859251517130165863635626075332190646449418605361470994103508605966713420992680364371065624990051701848373349354826767841400725506260085049782819824147147637315069324150870035055462601680246810065907726192394158606338472495409063227373175671986695055345943031 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c194 : Closed 5 [⟨3,16,false⟩,⟨7,10,false⟩,⟨17,1,true⟩,⟨19,6,false⟩] 59 :=
  certifyBlock [] 259 191632190343093832348309784472693858464443647190525129299836379591349422698698739152674868157075614370072494074025485849907302547482259388128421195634764572058674500057413362385876675993455506613930942959488114656195314631114737373074174755093049019280604140729061859037557309693445988001496127558510434422613036747803380997024452841224460976574353726716829364424907665332579372189920162595182991160430493548406875476201636764735247211074291408323187726242480307219626771844523389218346718040537493635897541839818613929694916960 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c195 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨17,1,true⟩] 31 :=
  certifyBlock [] 240 78933050449518563091449925239426901624589391431912906294477963404092564136181983104257550630663949997975224159921579201989019146981160297660438934854625502101173673901944381436642464869446879718496315783490026968513571493568032685918202315070213726175129216124475689567628048345053013821394655530711404862654490862986241682901218334507565111540775972606264701837268865221260603007040042420075781563090100375432132002034463326390354010538431017246256473370192676046567702059252891301447680927454827213779078661504 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c196 : Closed 5 [⟨3,12,false⟩,⟨7,8,false⟩,⟨17,1,true⟩,⟨23,2,false⟩] 29 :=
  certifyBlock [] 259 189133602366802101304183037093084267382112318916462810933288987021517974314505017696883332587332338820591108001357052030548750881759627902517510157669839800815076175365356617049494736234488163702762230437127478905974771633129275408742520947605569379057880374678518676933644498116791902698914198949441786821414234893041062315858651747859839876323739653423737390526458486433090898487145070204314015486625345428045270362345120998031667138803490528087251320471321426430997460755484937950027131787468941173442227520370422418266432454572296082127235639622758880 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c197 : Closed 5 [⟨3,12,false⟩,⟨7,6,false⟩,⟨17,1,true⟩] 23 :=
  certifyBlock [ev c196,ev c195] 217 13659877781469081649247338552448421027432149731651448982839364159798863291528902425427343694142480703840881593741428677684487145215900180224720925060757247317555004277495235926095693319042753453525529492060865501496404863525383117879854576570612614150481167372221970677763445021589649528525892175252106005191058286701782235492513223366573705186295870036973722392808765872615146235705376151425891161945045327745608339064943241903869995759221859715805677636120721264193388213568503 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c198 : Closed 5 [⟨3,18,false⟩,⟨7,10,false⟩,⟨17,6,false⟩,⟨19,6,false⟩] 89 :=
  certifyBlock [] 278 302061549962919255215425398760315626284909999954371563878265506457600204531532641908787633342574884380960461032998556326050990358795289715293012602383249812794503396519935472304095501046597526594970078805229523477886593965255542766518506551665443301464542154774106341033409267466805224412418328584765104758514738700576203064508335101941657504717746973033193790404101581233721058856769844472495512709767239402813753737842585336723508507226639443365065624176041212187856194577552462181011374035299378035353204997826932685743774226648782526496739538777273463136 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c199 : Closed 5 [⟨3,16,false⟩,⟨7,10,false⟩,⟨17,6,false⟩,⟨19,6,false⟩] 59 :=
  certifyBlock [ev c198] 232 697153847225580058378888780388143432517516103270222668409037052198361111184936412855962730570896941009826517973342596918501926087284026775347290818000095755105183689827101663990366172198248993204942192163002189517154260221271103738375641244226453389576607044946072036892064502721466252034882584495089166163982002937260926200495289532829607637993142306326374609729136149150225206993365074941490644317388843436798588617540762363696779517149568734029245550507877782233649873651767593886278419436817235351437480158265847 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c200 : Closed 5 [⟨3,16,false⟩,⟨7,8,false⟩,⟨17,5,false⟩,⟨23,6,false⟩] 43 :=
  certifyBlock [] 283 35693859006082427849973354050703992767222807230833574900706948730060103007714666444845887631385681556587015016326279902871790652200673539310854921674385723402714666190222138407708015118639301318185897681692263230951141200831275671351939372771160518541962508894767287613046063171402377230792303771764729793260235889716622324481409172364725187659248939673344188111342075803089082432813715125652290549921341290494557387813481171825773859900116736500400422075452676087104589498809299381125969376812328039184704277356400444194674612152142162890881566555402464 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c201 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨17,5,false⟩,⟨29,3,false⟩] 31 :=
  certifyBlock [] 299 3099916121820724585788174646980238894287101115651027011186186115112870466521407106024786505290847076312854705749641751379059369789665525381156926135327704798497163811487672913550229908345461288723149837295681191669320238900223040915478659982357852632574978958889326862047259552283449237267606364468729929188546063654157053187293471302720433441058057065924306733983683425842391345357564958849874642306597280273188687860001161899460145981430832169652232018316264821987245084151912089970183975319133734542358109106187952348314765623237914699379673209950060244270670912147421712752694946936710264821738734064 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c202 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨17,5,false⟩] 37 :=
  certifyBlock [] 247 4886915867287112534521852255260491229753688104102755754368481473880469581814943560217832297903805580606009961698233344830071629919842040158901680887236292828532973605135566610006620448571467688603567678866886854400531096876755444517333189478923609368278355548336869578841618265640893446583419745069681543044657612348303885720752595686959873381692814465772016787168263572889100715643328540150191448671882937746434489226416962240261730678008745847149043556268310958391017175647680 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c203 : Closed 5 [⟨3,12,false⟩,⟨7,8,false⟩,⟨17,4,false⟩] 29 :=
  certifyBlock [ev c201,ev c202] 271 146375388092890752658180399232320028736904340635741456149993995845818373748644402459996165071683648042237724798514497184472273187142880058414331159754494400563786735521508578735057614954698471246242730938649401534967043292379933903626378628908907784043120642804865917969183472723787284190652977884858872871586855009004502187965533612548101375798316979011949077109289611190042244287858930148330013485151800456948500157661952413668133495298673506288754365041823684880735097190797824887853906488921186489319375140673001775990861213568229704695 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c204 : Closed 5 [⟨3,12,false⟩,⟨7,6,false⟩,⟨17,4,false⟩] 23 :=
  certifyBlock [ev c200,ev c203] 255 3239333451788409316795861062245814622723732045625584133628090444214117133237317792839034620241660062025183159996776419951654403850730769089920451480894298417188229384794976774601336854118141214676922403051382160146522806289979540006600827330813065769093652716984548117693909932843419780525307450615489539074059772394323702611928895676010069185844533264627265929758404500721762247232611065348762086262447611655924454993548876204767342459127381785984492477538251584575086214842825311637501221589072105296779662436643458634281963844510084926776626990912590767095 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c205 : Closed 5 [⟨3,12,false⟩,⟨7,6,false⟩,⟨17,3,false⟩] 19 :=
  certifyBlock [ev c199,ev c204] 213 18253080844392993333063767917353872457456005559409139060245405940950931882449044258073905532130675648869117694619466240939745556601213887438628738638899362822118704051803976131900873468588099871397170963866586204894558855787100407735052812798176217322462907211840269585657858669887002195284504416004029750658743557798959486811984997327578746578941254597457217005102458525788070135864931100075893729094286042925377712213693234502441034743 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c206 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨19,6,false⟩,⟨23,4,false⟩] 37 :=
  certifyBlock [] 269 43997608063506131904718316465959525547662733963687846932352921286946081794963999739801823402617207995407557903921101038344147593575450752666526399806803988546474399729611147570600262519829510566635757165047458782082240357023314713252754114402179064698900098444806611097805263070184473618372665104144783632572199355527065424273552595437672312682278589558447074611043153062328820790926177814819967997368223520686941563313757727868966586830642817518152641685245589913304743188062301347418065326133102514434400 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c207 : Closed 5 [⟨3,14,false⟩,⟨7,8,false⟩,⟨19,6,false⟩] 31 :=
  certifyBlock [] 251 32645944467336896186335194223582883000162473212018658307481500570414571916145271706078011668270963130411848743860587127012785259868446118112550193352688924145600344987701500958810337480873394933437077045436475787731970550007752591508788230163703234909514398987046834468669427672148485896068335157514271655568686617246306972298165978506419133931017438940066622142866101032438848449153150817731490952247155795700258790884122967255653482327293580724925943764967496553210723378858574989607264 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c208 : Closed 5 [⟨3,12,false⟩,⟨7,6,false⟩,⟨19,4,false⟩] 23 :=
  certifyBlock [ev c206,ev c207] 276 1823582615882621291103192304224394977723664788431927733020940118992768562448544371902073130391115398918961199329785825047079999480934606390889562434288286141544502971970841265808396332464478452038820268696262138906902599616341224895374791992343557712594416953019532472054855150257462197141797508997882237245462142690033731866910378505737006280406720362884019758929064080850266422134490003355329314636470904028932554856624758973988394912154187048062340594354735705161062985675219850171760219546334350841506197242327815786885561809959900199052813567473510347503134301310813175 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c209 : Closed 5 [⟨3,12,false⟩,⟨7,8,false⟩] 23 :=
  certifyBlock [] 272 1554737712053953364667038345384877712690616817974086370893079666403460170430189233223775253410989897754963860567507380580476116607880859471821548179965458956910532334651233822370168787904000501179450074981615498658923665545149426174118270550469293431390853642183857036244159820033197463369200354737282007987548381288412357976403303102003558570492557689803857578716957427350250041378261049484583675820282574673090141551853210922393124088597203763606403437098674584936026906354122483464439199218673382030905266002433837236800372129472048317312 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c210 : Closed 5 [⟨3,12,false⟩,⟨7,6,false⟩,⟨17,1,false⟩] 19 :=
  certifyBlock [ev c194,ev c197,ev c205] 279 229574324052573729121391496002796774040389714491814329079462550229110949165512678524968556898431773567030217739818072129226966828909365339963133552759390938391728667354085785805939763650098816343230969689499558284074827374601022218727566596054810026589003271934844003820225510472860447420812600353832895566680278606189951721698169555033369120374793699237461285474159878179898781809696189232649448898506735822083180080156670315438087988721768662603552421211652417856870004159513207585632944668654509780245107561550049940163989237176468360286772106277590200604192530128883333938509907447 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c211 : Closed 5 [⟨3,10,false⟩,⟨7,6,false⟩] 17 :=
  certifyBlock [ev c210,ev c208,ev c209] 215 262386865933877203437238518716479300289298018908501935388564027628355697909133570645553102825139756674022737657431747669940723098514879214175984792162866626126194028255419506927704720406500983969087391172242976870057456621416008506678082906356969284791418364413759163447516349980141739581828532473769332677220122640623833945174835670340842975158205694393393297778358984259018689914668265260708358721509061126873865891521158226453546796535 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c212 : Closed 5 [⟨3,10,false⟩,⟨7,6,false⟩,⟨11,2,false⟩] 13 :=
  certifyBlock [ev c164,ev c137,ev c163] 249 6616505086837136308907911763451729804432507078903061454756621673610723753235074674174174398443046575436777637328231822428377730709546338472323767255765853639265009899921393808385811068748589066233144974946322723590574282372930082372516808192204492590700320865247679539743371116684830625517873671477531995193010115460007869907877749121961780270750262769096658014385421085841611480761656245948536096540271643343938232077660369440188959966348324914642465293387174083930333216056268033590877881709723365844149601067339813425324685245770558528066206083646786299383 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c213 : Closed 5 [⟨3,10,false⟩,⟨7,6,false⟩] 11 :=
  certifyBlock [ev c212,ev c177,ev c176,ev c193,ev c192,ev c211] 215 4112331592346490918229666567234580187862468733797600547200781612975877334718448053568196531696178887109828887343166797980492485078894035230128272380368036449780547600222686727994140042285721232486219338357750861743576679816729824667304869399375133141859435575473490474711350702101055212813057193721649613710152069048023618755879264593121336918655872599868139323468573832441695045846018637646527360169704034546935127675404998672005728367050054504029811460623349583235702478269431 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c214 : Closed 5 [⟨3,10,false⟩,⟨7,4,false⟩] 11 :=
  certifyBlock [ev c127,ev c128,ev c129,ev c213] 182 7384651157081136656689208029648259827514105781957030939723817255347788813145685571357672097675783946644302285661077231875367905933591094105911628639806429233679823864139413821772258038684131879170209758637373917115254106629123999846561101169309613973853717870918863152271643917358124476512833335950460923101170840405682955455257048914941590508593988523129517736957039454499472150853723720322574327 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c215 : Closed 5 [⟨3,8,false⟩,⟨7,2,true⟩] 11 :=
  certifyBlock [ev c125] 266 17171562550129443311555820003212698921567623046461375968778332409218175026089771382190159323204549356874824117149408536584387844910613676105787711664781603113707540790432251273661736890697058387234505410865150286390522525756857431240773962823620138067224163246812835010119245838314866393263830305721101997330817323320190864925918013995723363132475595910460677915489211616353284114015610068457494279494073819403436180520941648367575218544965942360151433516194992470807144561672480744950546773883425957852238779074303345582798017461406813115593977438057995921245927006650761419793072631 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c216 : Closed 5 [⟨3,12,false⟩,⟨11,6,false⟩,⟨13,4,false⟩,⟨17,1,true⟩] 19 :=
  certifyBlock [] 222 105771899142295018582383674811835391822073883659313379920122426307897855338635816873248953410936556897257589436450039123791837854193484763395948927595416529845458815512013252258265833704602894823314621738936652974196032865998226602526176504861196265849322351731608481563627701138596883987419056439741511033199485500324364780541057325153332736576202788961650410975082906457066912720062233778986643030140419523642629374356189607135955506777010491132783381291124150506123830127746365105734256 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c217 : Closed 5 [⟨3,12,false⟩,⟨11,6,false⟩,⟨13,4,false⟩] 19 :=
  certifyBlock [] 295 485175417903809620985514348202863687423253282468811981885232320237491365327874269419038559932859581446459043814104996366682452070937021206243899572214972135388849212208516256611117434946475998189281677832185429733472378606088785205233141076582264207440746193974378470869237898438594221420135419075203590597946303744831803076030312021995612072553761455640775309053226054782985730109947563410712907050712627220646656591647805618897406251665796575777974653368585755757869232487027254127972152461705024701723007484796408927073124365504254936037607079487069992143261241320099357242583974459360903520 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c218 : Closed 5 [⟨3,10,false⟩,⟨11,4,false⟩,⟨13,3,false⟩] 17 :=
  certifyBlock [ev c216,ev c217] 253 5358491186945853704400386159370319615351813860052027427549106093884124009606390594401157815113404033530533273047953394840706053732952898872555824086658533957206830306263253980208104325183269658259958900103940115547729734330723905318344322594919081457410931446818225180545125665021902851448332520121627846117248109357135555300728673035026015721376840921343145357802147181527877848971368809803254145216983745678687620457975275504779808745628620982888852486386316373576465589717583312162313562020159678053261529374744885133427546415443803487732727 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c219 : Closed 5 [⟨3,10,false⟩,⟨11,4,false⟩] 17 :=
  certifyBlock [] 229 140867876010635899308514250704870114406407695220604282715398314248434740872065573850223884969850874373165862813308132553963527716787561529236120553503037690096450469759756318600398846122275407408484694791580967893528038170109666962282630351469444708142784018628514575637373372987619767134744097834739263619347039488644264307356409503145413778504514901585194296624960607583181953431780914316592828219641532162489441915217568945053097361466621173504 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c220 : Closed 5 [⟨3,10,false⟩] 11 :=
  certifyBlock [ev c218,ev c219] 282 2394962697870482692293304802753805321561115930194033179901904219574952663888751487551429058563326632177707784088542756255356502268248185755624841531281603702562123291085179070553650632425609764517424267112283870529758273750657665823734452508085582344831775945582775519833485701072086164503212714187011831365757090770558058783978470496087242558480306879430064239628479777998757498781492108134858497380568202834770439298372344355109398184407901109307063485299462401897785508517924738375503769713152091306373755553882175224274153543264855828294697167732723251692816139045613762086376960 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c221 : Closed 5 [⟨3,8,false⟩] 11 :=
  certifyBlock [ev c220] 176 1787481924497392715171116335580581531784191969369688786432133155586229190834933525424561529107871028204975891364198634841231797922623808068636155667008890510631583894440086959007947787591813733613540982606808930631739589039585791773245950273558046226212083307685411810463709433645508805528445412540874988347762828168479042433108642103799 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c222 : Closed 5 [⟨3,6,false⟩] 7 :=
  certifyBlock [ev c96,ev c215,ev c126,ev c214,ev c221] 269 738063962945705278762029708928799746971773620745146254204938271435457759910195541337023659797869726388087215449018250566506939190105654416348494824610569209455431630576973069745159337436967008334092183585065331057142905998781678804168756177922648870040440499582768997446264221945820082448598919912765463968029527973515703654449708107709390200928366807797600689848037445200169470917053415749577391279651914033537627835652871903053835737164332894932104565064418889651132323340766131477974406544806029056903109827314845073891851974023294218708217832183831257385022473038327 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c223 : Closed 5 [⟨3,2,true⟩] 7 :=
  certifyBlock [ev c40,ev c41,ev c58] 248 253999532615403830748550792347393713378218165204116774715279473941349595282532505417426875588267316297600272729201103118406715299758474213134695095292190237511914773042466648938593103921636436735037260211895249515810803282245339538685919460608975797789444243695570601070092902181770418759020654051410904197076930045131994477679523402588957069303031632337494104788463171990829277285933193604158529110739455000433605566209690969927928327314355936082057218290808379618319050225613692059072357191167265502938099387094804297868791 (by decide +kernel)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : Closed 5 [⟨3,2,false⟩] 7 :=
  certifyBlock [ev c223,ev c91,ev c90,ev c89,ev c222] 166 483755977049141781739914782673039792321794053993974402315858211848312763308688132174536897911884593870423299921449100115749737596749066737717639767093552439106366117509747187429854585303674777253687285715638499205991023224801448632991755533975254834943741583555944361563770612433466438712190426099352354866142748480644172739552150646950391 (by decide +kernel)

theorem no_perfect {n : ℕ} (odd : Odd n) (nine : 9 ∣ n) (noFive : ¬ 5 ∣ n)
    (card : n.primeFactors.card = 7) (perf : Nat.Perfect n) : False := by
  have three : 3 ∣ n := (by decide +kernel : 3 ∣ 9).trans nine
  have member : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, three, perf.2.ne'⟩
  have exp : 2 ≤ n.factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three perf.2.ne').mp
      (show 3 ^ 2 ∣ n from nine)
  apply upper_model (skip := 5) (lo := 7) (rs := [⟨3,2,false⟩]) perf odd card
  · simp
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact member
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨by decide +kernel, exp, by simp, even_prime_exp perf odd⟩
  · intro p hp _ eq
    exact noFive (eq ▸ Nat.dvd_of_mem_primeFactors hp)
  · intro p hp fresh
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have ne2 : p ≠ 2 := fun eq =>
      (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ pd))
    have ne5 : p ≠ 5 := fun eq => noFive (eq ▸ pd)
    have ne3 : p ≠ 3 := by simpa [Row.prime] using fresh
    have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two ne2)
    have hmin := pp.two_le
    omega
  · exact checked

end OMA.P_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1.H2 := by
  intro n odd nine noFive card perf
  exact OMA.P_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H2.no_perfect odd nine noFive card perf
