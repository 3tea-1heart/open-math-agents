import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1

-- Step mo-44865.R1.H2.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

/-!
# The exact cutoff for a divisor-product comparison with a relaxed exponent

In MathOverflow 44865 take the last index a attaining the largest divisor
count before n. For a deficit of at least two it is tempting to replace
the unknown exponent d(n) by d(a) - 2. We prove that this works for every
2 ≤ a < 5040, even if nothing is assumed about d(n). We also certify
the first a where this relaxation can fail. This is only an obstruction
to a proposed upper bound, and leaves the original conjecture open.
-/

namespace OMA.P_mo_44865_R1_H2_R1_H2_R1_H1

open OMA.S_mo_44865 Finset

private def weight (n i : ℕ) : ℕ :=
  (if i*i ≤ n then 1 else 0) + (if i*i < n then 1 else 0)

private def count (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => count n i + (if n % (i+1) = 0 then weight n (i+1) else 0)

private theorem count_eq (n L : ℕ) (hn : 0 < n) (hL : n < (L+1)^2) :
    count n L = d n := by
  have sum (t : ℕ) :
      count n t = ∑ i ∈ range (t+1), if i ∣ n then weight n i else 0 := by
    induction t with
    | zero => simp [count, hn.ne']
    | succ i ih => rw [sum_range_succ, count, ih]
                   simp only [Nat.dvd_iff_mod_eq_zero]
  have sub : (range (L+1)).filter (· ∣ n) ⊆ n.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2, hn.ne'⟩
  rw [sum, ← sum_filter, sum_subset sub]
  · unfold weight
    rw [sum_add_distrib, ← Nat.sum_div_divisors n (fun i => if i*i < n then 1 else 0),
      ← Finset.sum_add_distrib]
    change _ = n.divisors.card
    rw [show n.divisors.card = ∑ _i ∈ n.divisors, (1:ℕ) by simp]
    apply sum_congr rfl
    intro i hi
    have hp := Nat.pos_of_mem_divisors hi
    have hd := Nat.dvd_of_mem_divisors hi
    let q := n / i
    have he : i*q = n := Nat.mul_div_cancel' hd
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hd) hp
    change (if i*i ≤ n then 1 else 0) + (if q*q < n then 1 else 0) = 1
    by_cases h : i ≤ q
    · have h1 : i*i ≤ n := he ▸ Nat.mul_le_mul_left i h
      have h2 : n ≤ q*q := he ▸ Nat.mul_le_mul_right q h
      simp [h1, not_lt.mpr h2]
    · have h1 : n < i*i := he ▸ Nat.mul_lt_mul_of_pos_left (lt_of_not_ge h) hp
      have h2 : q*q < n := he ▸ Nat.mul_lt_mul_of_pos_right (lt_of_not_ge h) hq
      simp [not_le.mpr h1, h2]
  · intro i hi ho
    have hil : L+1 ≤ i := by
      by_contra! h
      exact ho (mem_filter.mpr ⟨mem_range.mpr h, Nat.dvd_of_mem_divisors hi⟩)
    have h : n < i*i := hL.trans_le (by rw [sq]; exact Nat.mul_le_mul hil hil)
    simp [weight, not_le.mpr h, not_lt.mpr h.le]

private def bounded (L D : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k+1 => decide (count a L ≤ D) && bounded L D (a+1) k

private theorem bounded_ok {L D a k : ℕ} (h : bounded L D a k = true)
    {t : ℕ} (hp : 0 < t) (hL : t < (L+1)^2) (h1 : a ≤ t) (h2 : t < a+k) :
    d t ≤ D := by
  rw [← count_eq t L hp hL]
  clear hp hL
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [bounded, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : t = a
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega) (by omega)

private def cover (u v : ℕ) : Prop :=
  ∀ a, u ≤ a → a < v → d a ≤ 60 ∧
    ∃ b : ℕ, a < b ∧ d a ≤ d b ∧ b^(d b-2) < a^d b

private theorem link {u v w : ℕ} (hl : cover u v) (hr : cover v w) : cover u w := by
  intro a hu hw
  rcases lt_or_ge a v with h|h
  · exact hl a hu h
  · exact hr a h hw

private theorem slab (u v L D : ℕ)
    (ha : 0 < u ∧ u < v ∧ v < (L+1)^2 ∧ D ≤ 60 ∧ v^(D-2) < u^D)
    (hb : count v L = D)
    (hc : bounded L D u (v-u) = true) : cover u v := by
  intro a hu hv
  obtain ⟨hp, huv, hL, hD, hpow⟩ := ha
  have h : d a ≤ D := bounded_ok hc (by omega) (by omega) hu (by omega)
  have hd : d v = D := (count_eq v L (by omega) hL).symm.trans hb
  refine ⟨h.trans hD, v, hv, ?_⟩
  rw [hd]
  exact ⟨h, hpow.trans_le (Nat.pow_le_pow_left hu D)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part0 : cover 2 3 :=
  slab 2 3 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part1 : cover 3 4 :=
  slab 3 4 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part2 : cover 4 6 :=
  slab 4 6 2 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part3 : cover 6 8 :=
  slab 6 8 2 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part4 : cover 8 10 :=
  slab 8 10 3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part5 : cover 10 12 :=
  slab 10 12 3 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part6 : cover 12 18 :=
  slab 12 18 4 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part7 : cover 18 20 :=
  slab 18 20 4 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part8 : cover 20 24 :=
  slab 20 24 4 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part9 : cover 24 30 :=
  slab 24 30 5 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part10 : cover 30 36 :=
  slab 30 36 6 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part11 : cover 36 48 :=
  slab 36 48 6 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part12 : cover 48 60 :=
  slab 48 60 7 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part13 : cover 60 72 :=
  slab 60 72 8 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part14 : cover 72 84 :=
  slab 72 84 9 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part15 : cover 84 90 :=
  slab 84 90 9 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part16 : cover 90 96 :=
  slab 90 96 9 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part17 : cover 96 108 :=
  slab 96 108 10 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part18 : cover 108 120 :=
  slab 108 120 10 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part19 : cover 120 168 :=
  slab 120 168 12 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part20 : cover 168 180 :=
  slab 168 180 13 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part21 : cover 180 240 :=
  slab 180 240 15 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part22 : cover 240 336 :=
  slab 240 336 18 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part23 : cover 336 360 :=
  slab 336 360 18 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part24 : cover 360 420 :=
  slab 360 420 20 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part25 : cover 420 480 :=
  slab 420 480 21 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part26 : cover 480 504 :=
  slab 480 504 22 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part27 : cover 504 540 :=
  slab 504 540 23 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part28 : cover 540 600 :=
  slab 540 600 24 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part29 : cover 600 630 :=
  slab 600 630 25 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part30 : cover 630 660 :=
  slab 630 660 25 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part31 : cover 660 672 :=
  slab 660 672 25 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part32 : cover 672 720 :=
  slab 672 720 26 30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part33 : cover 720 840 :=
  slab 720 840 28 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part34 : cover 840 1080 :=
  slab 840 1080 32 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part35 : cover 1080 1260 :=
  slab 1080 1260 35 36 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part36 : cover 1260 1440 :=
  slab 1260 1440 37 36 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part37 : cover 1440 1680 :=
  slab 1440 1680 40 40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part38 : cover 1680 2160 :=
  slab 1680 2160 46 40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part39 : cover 2160 2520 :=
  slab 2160 2520 50 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part40 : cover 2520 3360 :=
  slab 2520 3360 57 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part41 : cover 3360 3780 :=
  slab 3360 3780 61 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part42 : cover 3780 3960 :=
  slab 3780 3960 62 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part43 : cover 3960 4200 :=
  slab 3960 4200 64 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part44 : cover 4200 4320 :=
  slab 4200 4320 65 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part45 : cover 4320 4620 :=
  slab 4320 4620 67 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part46 : cover 4620 4680 :=
  slab 4620 4680 68 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem part47 : cover 4680 5040 :=
  slab 4680 5040 70 60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem complete : cover 2 5040 :=
  (link
    (link
    (link
    (link
    (link part0
    (link part1 part2))
    (link part3
    (link part4 part5)))
    (link
    (link part6
    (link part7 part8))
    (link part9
    (link part10 part11))))
    (link
    (link
    (link part12
    (link part13 part14))
    (link part15
    (link part16 part17)))
    (link
    (link part18
    (link part19 part20))
    (link part21
    (link part22 part23)))))
    (link
    (link
    (link
    (link part24
    (link part25 part26))
    (link part27
    (link part28 part29)))
    (link
    (link part30
    (link part31 part32))
    (link part33
    (link part34 part35))))
    (link
    (link
    (link part36
    (link part37 part38))
    (link part39
    (link part40 part41)))
    (link
    (link part42
    (link part43 part44))
    (link part45
    (link part46 part47))))))

/-- The index of the last maximum before n, with ties allowed. -/
def LastMax (a n : ℕ) : Prop :=
  0 < a ∧ a < n ∧
  (∀ j, 0 < j → j < n → d j ≤ d a) ∧
  (∀ j, 0 < j → j < n → d j = d a → j ≤ a)

private lemma blocker {a b n : ℕ} (h : LastMax a n) (hab : a < b) (hb : d a ≤ d b) :
    n ≤ b := by
  by_contra! hn
  have hp := h.1.trans hab
  exact (not_le.mpr hab) (h.2.2.2 b hp hn ((h.2.2.1 b hp hn).antisymm hb))

/-- The comparison propagates to smaller exponents, provided the base
of the numerator is at least as large as that of the denominator. -/
private lemma lower {a n D E t : ℕ} (han : a ≤ n) (ht : t+2 ≤ D) (hD : D ≤ E)
    (h : n^(E-2) < a^E) : n^t < a^D := by
  by_contra! he
  have hn : 0 < n := by
    have : 0 < a := by
      by_contra! hh
      rw [show a = 0 by omega, zero_pow (by omega : E ≠ 0)] at h
      omega
    omega
  apply (not_le.mpr h)
  calc
    a^E = a^D * a^(E-D) := by rw [← pow_add, Nat.add_sub_of_le hD]
    _ ≤ n^t * n^(E-D) := Nat.mul_le_mul he (Nat.pow_le_pow_left han _)
    _ ≤ n^(E-2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hn (by omega)

private theorem one : d 1 = 1 := by simp [d]

/-- The bound holds for arbitrary n, with no condition on d(n). -/
theorem relaxed {a n t : ℕ} (h : LastMax a n) (ha : a < 5040) (ht : t+2 ≤ d a) :
    n^t < a^d a := by
  have hp := h.1
  have h2 : 2 ≤ a := by
    by_contra! hlt
    rw [show a = 1 by omega, one] at ht
    omega
  obtain ⟨_, b, hab, hd, hpw⟩ := complete a h2 ha
  exact lower h.2.1.le ht hd ((Nat.pow_le_pow_left (blocker h hab hd) _).trans_lt hpw)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma atMax : d 5040 = 60 := by
  rw [← count_eq 5040 70 (by decide) (by decide)]
  decide +kernel

private lemma nextMax : d 7560 = 64 := by
  rw [← count_eq 7560 86 (by decide) (by decide)]
  decide +kernel

private lemma atBreak : d 6763 = 2 := by
  rw [← count_eq 6763 82 (by decide) (by decide)]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma between {j : ℕ} (lo : 5040 < j) (hi : j < 7560) : d j ≤ 56 := by
  have h : bounded 86 56 5041 2519 = true := by decide +kernel
  exact bounded_ok h (by omega) (by norm_num; omega) (by omega) (by omega)

/-- The relaxed inequality first breaks at a = 5040, n = 6763.
Here the actual exponent is just two. -/
theorem first_break :
    LastMax 5040 6763 ∧ d 5040 = 60 ∧ d 6763 = 2 ∧
    5040^d 5040 < 6763^(d 5040-2) ∧
    (∀ n : ℕ, n < 6763 → n^(d 5040-2) < 5040^d 5040) := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, atMax, atBreak, ?_, ?_⟩
  · intro j hj h
    rw [atMax]
    rcases lt_trichotomy j 5040 with h1|rfl|h1
    · by_cases e : j = 1
      · rw [e, one]; decide
      exact (complete j (by omega) h1).1
    · exact atMax.le
    · exact (between h1 (by omega)).trans (by decide)
  · intro j _ h e
    by_contra! ht
    have := between ht (by omega)
    rw [atMax] at e
    omega
  · rw [atMax]
    decide +kernel
  · intro n hn
    rw [atMax]
    exact (Nat.pow_le_pow_left (show n ≤ 6762 by omega) _).trans_lt (by decide +kernel)

/-- Deficits of two or more are settled through a divisor record of 63. -/
theorem small_record {a n : ℕ} (h : LastMax a n) (hc : d a ≤ 63)
    (ht : d n + 2 ≤ d a) : n^d n < a^d a := by
  by_cases ha : a < 5040
  · exact relaxed h ha ht
  have hn := h.2.1
  have hn' : n < 7560 := by
    rcases lt_trichotomy n 7560 with e | e | e
    · exact e
    · rw [e, nextMax] at ht
      omega
    · have := h.2.2.1 7560 (by decide) e
      rw [nextMax] at this
      omega
  have hd : 60 ≤ d a := atMax.symm.le.trans (h.2.2.1 5040 (by decide) (by omega))
  have he := between (j:=n) (by omega) hn'
  calc
    n^d n ≤ 7560^56 := (Nat.pow_le_pow_left hn'.le _).trans
      (Nat.pow_le_pow_right (by decide) he)
    _ < 5040^60 := by decide +kernel
    _ ≤ a^d a := (Nat.pow_le_pow_left (le_of_not_gt ha) _).trans
      (Nat.pow_le_pow_right h.1 hd)

/-- At any scale, a sufficiently large fractional deficit suffices. -/
theorem large_deficit {a n : ℕ} (h : LastMax a n) (ht : d n + 2 ≤ d a)
    (hd : 13*d n ≤ 12*d a) : n^d n < a^d a := by
  by_cases ha : a < 5040
  · exact relaxed h ha ht
  have hn : n ≤ 2*a := by
    apply blocker h (by omega)
    exact Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left a 2))
  have hp := h.1
  have e : 2^(d n) < a^(d a-d n) := by
    calc
      2^(d n) ≤ 2^(12*(d a-d n)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^12)^(d a-d n) := pow_mul _ _ _
      _ < a^(d a-d n) := Nat.pow_lt_pow_left (by norm_num; omega) (by omega)
  calc
    n^d n ≤ (2*a)^d n := Nat.pow_le_pow_left hn _
    _ = 2^d n * a^d n := mul_pow _ _ _
    _ < a^(d a-d n) * a^d n := Nat.mul_lt_mul_of_pos_right e (by positivity)
    _ = a^d a := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

end OMA.P_mo_44865_R1_H2_R1_H2_R1_H1

open OMA.P_mo_44865_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_44865_R1_H2_R1_H2_R1.H1 := by
  intro a n ha hp han hmax hlast hd
  exact relaxed (a:=a) (n:=n) ⟨hp, han, hmax, hlast⟩ (by omega) hd
