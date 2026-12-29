import OMAReductions.R_oeis_a053695_R2_H1_R1

-- Reduction oeis-a053695.R2.H1.R1.H2.R1 of step oeis-a053695.R2.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a053695_R2_H1_R1_H2_R1

open Finset

/-!
For each window we count the survivors of a small divisor sieve and the
simultaneous quotient hits. A surviving composite has two prime factors.
Only one partner q can occur for each smaller factor p, and both factors
are below the 10/19 power of their product (including the diagonal p = q).
Thus S - T counts primes exactly.

The two open estimates are over the whole block. One controls the total
weight, and one controls the binomial moments of hits relative to that
weight. The weight is 16^(K-S), with natural subtraction and K = 8m.
For a prime-free window multiplying by 16^min(K,T) gives exactly 16^K,
even if S exceeds K. Expanding (1+15)^min(K,T) means that only orders
through K are needed. Orders zero and one are handled below. The factor
90m is 15 times 6m, the denominator in the binomial majorant.

These are conjectural estimates. For a scale check, in an independent
model with expected survivor and hit counts 0.951m and 0.101m the
uncapped geometric factor per selected hit is
90m (0.101m/w) / (16 - 15 (0.951m/w)), below 0.86 for m > 321.
This estimate motivates the parameters only. The deduction uses no
independence assumption or density approximation.
-/

/-- Exponential sieve moment over a whole dyadic block. S counts survivors
of the least factor test at exponent 9/19, including possible products. -/
def H1 : Prop :=
  ∀ m : ℕ, 321 < m →
    let w := 2 * ((m^2+2)/3)
    let F := Finset.Ico (2^(m+3)) (2^(m+4))
    let S := fun x : ℕ => ((Finset.Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).card
    m * 2^(m/20) * (6*m+1)^w * (∑ x ∈ F, (16:ℕ)^(8*m-S x)) <
      (6*m)^w * 16^(8*m)

/-- Weighted factorial moments for simultaneous hits of distinct smaller
primes p. The candidate partner is determined by the quotient of x by p. -/
def H2 : Prop :=
  ∀ m : ℕ, 321 < m →
    let w := 2 * ((m^2+2)/3)
    let F := Finset.Ico (2^(m+3)) (2^(m+4))
    let S := fun x : ℕ => ((Finset.Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).card
    let T := fun x : ℕ => ((Finset.Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime)).card
    ∀ j : ℕ, 2 ≤ j → j ≤ 8*m →
      (90*m)^j * (∑ x ∈ F, (16:ℕ)^(8*m-S x) * (T x).choose j) ≤
        m * 2^(m/20) * w.choose j * (∑ x ∈ F, (16:ℕ)^(8*m-S x))

theorem width_le {m : ℕ} (hm : 321 < m) :
    2 * ((m ^ 2 + 2) / 3) ≤ m ^ 2 := by
  have h : 4 ≤ m ^ 2 := by nlinarith
  omega

theorem sixth_power_lt {m : ℕ} (hm : 321 < m) : m ^ 6 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    apply lt_of_lt_of_le (b := (2:ℕ)^64)
    · decide
    · apply Nat.pow_le_pow_right (by decide : 0 < 2)
      omega
  | succ n h ih =>
    rw [pow_succ 2]
    have hm : 16 ≤ n := by omega
    have ha : 16 * (n+1) ≤ 17*n := by omega
    have hb := Nat.pow_le_pow_left ha 6
    rw [mul_pow, mul_pow] at hb
    norm_num at hb
    omega

theorem width_cube {m x : ℕ} (hm : 321 < m) (hx : 2 ^ (m+3) ≤ x) :
    (2 * ((m ^ 2 + 2) / 3)) ^ 3 < x := by
  calc
    _ ≤ (m^2)^3 := Nat.pow_le_pow_left (width_le hm) 3
    _ = m^6 := by ring
    _ < 2^m := sixth_power_lt hm
    _ ≤ 2^(m+3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ x := hx

/-- A survivor above the cube root has at most two prime factors with multiplicity. -/
theorem factors {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) (hs : n < n.minFac^3) :
    ∃ q, q.Prime ∧ n.minFac ≤ q
    ∧ n = n.minFac*q := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd n
  have hle : n.minFac ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← sq, ← hq]
    exact Nat.minFac_sq_le_self (by omega) hc
  have hq2 := hp.two_le.trans hle
  refine ⟨q, ?_, hle,hq⟩
  by_contra h
  have hsmall := Nat.minFac_sq_le_self (show 0 < q by omega) h
  have hmin : n.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd q) (by rw [hq]; exact dvd_mul_left _ _))
  apply not_le_of_gt hs
  calc
    n.minFac^3 = n.minFac * n.minFac ^ 2 := by ring
    _ ≤ n.minFac*q := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmin 2).trans hsmall)
    _ = n := hq.symm

/-- The sieve weight only needs divisibility through the smaller exponent. -/
theorem sieve_test {n : ℕ} (hn : 2 ≤ n) :
    n^9 < n.minFac^19 ↔ ∀ d : ℕ, 2 ≤ d → d^19 ≤ n^9 → ¬ d ∣ n := by
  constructor
  · intro h d hd hd9 hdn
    exact not_le_of_gt h ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hd hdn) 19).trans hd9)
  · intro h
    exact lt_of_not_ge fun hle =>
      h _ (Nat.minFac_prime (show n ≠ 1 by omega)).two_le hle (Nat.minFac_dvd n)

/-- Both prime tests in a hit lie at scale at most the 10/19 power of the product. -/
theorem quotient_scale {p q : ℕ} (hq : q.Prime) (hpq : q^9 < p^10) :
    q^19 < (p*q)^10 := by
  rw [mul_pow, show 19 = 9+10 by decide, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hpq (pow_pos hq.pos _)

/-- For p > w the next multiple is unique. The weak residue bound keeps the right endpoint. -/
theorem quotient_iff {x p q w : ℕ} (hp : w < p) :
    p*q ∈ Ioc x (x+w) ↔ q = x/p + 1 ∧ p ≤ x%p + w := by
  have hmod := Nat.mod_add_div x p
  have hp0 := Nat.zero_lt_of_lt hp
  have ht := Nat.mod_lt x hp0
  rw [mem_Ioc]
  constructor
  · rintro ⟨ha,hb⟩
    have hlo : x/p < q := (Nat.mul_lt_mul_left hp0).mp (by omega)
    have hhi : q < x/p+2 := by
      apply (Nat.mul_lt_mul_left hp0).mp
      rw [mul_add, mul_two]
      omega
    have hq : q = x/p+1 := by omega
    rw [hq, mul_add, mul_one] at hb
    exact ⟨hq,by omega⟩
  · rintro ⟨rfl, hw⟩
    rw [mul_add, mul_one]
    omega

theorem min_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p*q).minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
  have hmin := Nat.minFac_prime (show p*q ≠ 1 by nlinarith [hp.two_le, hq.two_le])
  rcases hmin.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq hmin hp).mp h).symm.le
  · exact hle.trans_eq ((Nat.prime_dvd_prime_iff_eq hmin hq).mp h).symm

theorem forward {x w n : ℕ} (hx : w^3 < x)
    (hn : n ∈ ((Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).filter (fun a => ¬ a.Prime)) :
    n.minFac ∈ ((Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime)) ∧ n = n.minFac*(x/n.minFac+1) := by
  simp only [mem_filter, mem_Ioc] at hn
  obtain ⟨⟨⟨h1,h2⟩,hs⟩,hc⟩ := hn
  have hcub : n < n.minFac^3 := by
    by_contra! hbad
    have := Nat.pow_le_pow_left hbad 9
    rw [← pow_mul] at this
    have hpow : n.minFac^19 ≤ n.minFac^(3*9) :=
      Nat.pow_le_pow_right (Nat.minFac_pos n) (by decide)
    exact not_le_of_gt hs (hpow.trans this)
  have hwp : w < n.minFac := by
    by_contra! h
    have hq := Nat.pow_le_pow_left h 3
    exact (not_le_of_gt hcub) (hq.trans (hx.trans h1).le)
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨q,hq,hle,he⟩ := factors (by omega : 2 ≤ n) hc hcub
  have hint : n.minFac*q ∈ Ioc x (x+w) := by rw [← he]; exact mem_Ioc.mpr ⟨h1,h2⟩
  obtain ⟨rfl,hm⟩ := (quotient_iff hwp).mp hint
  refine ⟨?_, he⟩
  have hl : n.minFac ≤ (x+w).sqrt := Nat.le_sqrt.mpr
    ((Nat.mul_le_mul_left _ hle).trans (mem_Ioc.mp hint).2)
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hwp,hl⟩, hp,hm,hle,?_,hq⟩
  apply (Nat.mul_lt_mul_left (pow_pos hp.pos 9)).mp
  rw [← mul_pow, ← he, ← pow_add]
  exact hs

theorem backward {x w p : ℕ} (hp : p ∈ ((Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime))) :
    p*(x/p+1) ∈ ((Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).filter (fun a => ¬ a.Prime) ∧
    (p*(x/p+1)).minFac = p := by
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hw,_⟩,hp,hr,hle,hq2,hq⟩ := hp
  have he := min_pair hp hq hle
  refine ⟨?_, he⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(quotient_iff hw).mpr ⟨rfl,hr⟩, ?_⟩, ?_⟩
  · rw [he, show 19 = 9+10 by decide, pow_add, mul_pow]
    exact (Nat.mul_lt_mul_left (pow_pos hp.pos 9)).mpr hq2
  · exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right _ _) hp.one_lt
      (by nlinarith [hp.two_le,hq.two_le])

/-- The inverse maps above count a prime square once and never count the larger
factor separately. -/
theorem rough_count {x w : ℕ} (hx : w^3 < x) :
    ((Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).card =
      ((Ioc x (x+w)).filter Nat.Prime).card +
      ((Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime)).card := by
  have hfilter : ((Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).filter Nat.Prime =
      (Ioc x (x+w)).filter Nat.Prime := by
    ext n
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, ?_⟩
    rintro ⟨hm,hp⟩
    refine ⟨⟨hm,?_⟩,hp⟩
    rw [hp.minFac_eq]
    exact pow_lt_pow_right₀ hp.one_lt (by decide)
  rw [← card_filter_add_card_filter_not (s:=((Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19))) Nat.Prime, hfilter]
  congr 1
  apply card_bij' (fun n _ => n.minFac) (fun p _ => p*(x/p+1))
  · exact fun n h => (forward hx h).1
  · exact fun p h => (backward h).1
  · exact fun n h => (forward hx h).2.symm
  · exact fun p h => (backward h).2

theorem row_sum {t w : ℕ} (h : t ≤ w) :
    ∑ j ∈ range (w+1), (15:ℕ)^j * t.choose j = 16^t := by
  calc
    _ = ∑ j ∈ range (t+1), (15:ℕ)^j * t.choose j := by
      symm
      apply sum_subset (range_mono (by omega : t+1 ≤ w+1))
      intro j _ hj
      rw [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (show t < j by omega),mul_zero]
    _ = _ := by simpa using (add_pow (15:ℕ) 1 t).symm

theorem expansion (F : Finset ℕ) (u t : ℕ → ℕ) {w : ℕ} (hw : ∀ x ∈ F, t x ≤ w) :
    ∑ j ∈ range (w+1), (15:ℕ)^j * (∑ x ∈ F, u x * (t x).choose j) =
    ∑ x ∈ F, u x * 16^(t x) := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← row_sum (hw x hx), mul_sum]
  exact sum_congr rfl fun i hi => mul_left_comm _ _ _

/-- Compare coefficients, then sum the binomial majorant without dividing by b. -/
theorem sum_estimate (F : Finset ℕ) (u t : ℕ → ℕ) {w b C : ℕ}
    (hw : ∀ x ∈ F, t x ≤ w)
    (hb : ∀ j ≤ w, (15*b)^j * (∑ x ∈ F, u x * (t x).choose j) ≤
      C * w.choose j * (∑ x ∈ F, u x)) :
    b^w * (∑ x ∈ F, u x * 16^(t x)) ≤ C * (b+1)^w * (∑ x ∈ F, u x) := by
  rw [← expansion F u t hw, add_comm b 1, add_pow, mul_sum, mul_sum _ _ C, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have h : j ≤ w := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [one_pow, one_mul, Nat.cast_id]
  calc
    _ = b^(w-j)*((15*b)^j * (∑ x ∈ F, u x * (t x).choose j)) := by
      rw [mul_pow, show b^w = b^(w-j) * b^j by rw [← pow_add,Nat.sub_add_cancel h]]
      ring
    _ ≤ b^(w-j) * (C * w.choose j * (∑ x ∈ F, u x)) := Nat.mul_le_mul_left _ (hb _ h)
    _ = _ := by ring

/-- Truncating the variable first removes every moment beyond K. The two lowest
orders follow from the size of C and the fact that the population fits in w. -/
theorem capped_estimate (F : Finset ℕ) (u t : ℕ → ℕ) {w b C K : ℕ}
    (hC : 15*b ≤ C) (hpos : 1 ≤ C) (hk : K ≤ w)
    (h : ∀ j, 2 ≤ j → j ≤ K → (15*b)^j * (∑ x ∈ F, u x * (t x).choose j)
      ≤ C * w.choose j * (∑ x ∈ F, u x)) :
    b^w * (∑ x ∈ F, u x * 16^(min K (t x))) ≤ C * (b+1)^w * (∑ x ∈ F, u x) := by
  apply sum_estimate F u (fun x => min K (t x)) (fun _ _ => (min_le_left _ _).trans hk)
  intro j _
  by_cases hj : j ≤ K
  · by_cases h2 : 2 ≤ j
    · apply le_trans _ (h j h2 hj)
      exact Nat.mul_le_mul_left _ (sum_le_sum fun x _ =>
        Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (min_le_right _ _)))
    · have hc : (15*b)^j ≤ C := by
        interval_cases j <;> simp [hpos,hC]
      rw [mul_assoc C, mul_sum (a := w.choose j)]
      apply Nat.mul_le_mul hc
      refine sum_le_sum fun x _ => ?_
      rw [mul_comm (u x)]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ ((min_le_left _ _).trans hk))
  · have hz : ∀ x : ℕ, (min K (t x)).choose j = 0 :=
      fun _ => Nat.choose_eq_zero_of_lt ((min_le_left _ _).trans_lt (lt_of_not_ge hj))
    simp [hz]

/-- Even if both counts exceed the cap, equality would contribute the full
forbidden mass to this one term of the sum. -/
theorem detect (F : Finset ℕ) (s t : ℕ → ℕ) {w b C K : ℕ}
    (hC : 15*b ≤ C) (hpos : 1 ≤ C) (hk : K ≤ w)
    (ha : C * (b+1)^w * (∑ x ∈ F, (16:ℕ)^(K-s x)) < b^w * 16^K)
    (hb : ∀ j, 2 ≤ j → j ≤ K → (15*b)^j * (∑ x ∈ F, (16:ℕ)^(K-s x) * (t x).choose j)
      ≤ C * w.choose j * (∑ x ∈ F, (16:ℕ)^(K-s x))) :
    ∀ x ∈ F, t x ≠ s x := by
  have hu := lt_of_le_of_lt
    (capped_estimate F (fun y => 16^(K-s y)) t hC hpos hk hb) ha
  intro x hx he
  have hl := single_le_sum (f := fun y => 16^(K-s y) * 16^(min K (t y))) (fun i _ => Nat.zero_le _) hx
  rw [he, ← pow_add, Nat.sub_add_min_cancel] at hl
  exact not_le_of_gt hu (Nat.mul_le_mul_left _ hl)

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2_H1_R1.H2 := by
  intro ha hb m hm x hlo hhi
  let w := 2 * ((m^2+2)/3)
  let F := Ico (2^(m+3)) (2^(m+4))
  let S := fun y : ℕ => ((Ioc y (y+w)).filter (fun n => n^9 < n.minFac^19)).card
  let T := fun y : ℕ => ((Ioc w (Nat.sqrt (y+w))).filter (fun p =>
      p.Prime ∧ p ≤ y % p + w ∧ p ≤ y/p+1 ∧ (y/p+1)^9 < p^10 ∧ (y/p+1).Prime)).card
  have hw : 8*m ≤ w := by
    have : 12*m ≤ m^2 := by nlinarith
    unfold w
    omega
  have hpow : 90 ≤ (2:ℕ)^(m/20) := by
    exact (show 90 ≤ 2^7 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 7 ≤ m/20 by omega))
  have hC : 15*(6*m) ≤ m*2^(m/20) := by nlinarith
  have hpos : 1 ≤ m*2^(m/20) := by omega
  have hb' : ∀ j, 2 ≤ j → j ≤ 8*m →
      (15*(6*m))^j * (∑ y ∈ F, (16:ℕ)^(8*m-S y) * (T y).choose j) ≤
        m*2^(m/20) * w.choose j * (∑ y ∈ F, (16:ℕ)^(8*m-S y)) := by
    rw [show 15*(6*m) = 90*m by ring]
    exact hb m hm
  have hne := detect F S T hC hpos hw (ha m hm) hb' x (mem_Ico.mpr ⟨hlo,hhi⟩)
  have he : S x = ((Ioc x (x+w)).filter Nat.Prime).card + T x := rough_count (width_cube hm hlo)
  have hsome : 0 < ((Ioc x (x+w)).filter Nat.Prime).card := by omega
  obtain ⟨q,hq⟩ := card_pos.mp hsome
  obtain ⟨hr,hp⟩ := mem_filter.mp hq
  exact ⟨q,hp,mem_Ioc.mp hr⟩

end OMA.R_oeis_a053695_R2_H1_R1_H2_R1
