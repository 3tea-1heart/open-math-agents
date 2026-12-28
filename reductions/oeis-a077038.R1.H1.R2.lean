import OMAReductions.R_oeis_a077038_R1

-- Reduction oeis-a077038.R1.H1.R2 of step oeis-a077038.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a077038_R1_H1_R2

/-!
# A logarithmic sieve and a bound for the higher powers

We work on n ≡ 9 mod 12. Both n^3 - 2 and n^3 + 2 are 3 mod 4,
and their residues mod 9 are 7 and 2. In particular neither value
can be a square or a cube.

For m ≥ 2 and m^8 ≤ n < 2m^8, each sign gives at most 2m^5 proper
prime powers on this progression. Indeed the exponent must be odd
and at least five, so the base is less than 2m^5. A fixed prime base
can occur at most once per sign. Two different odd exponents would
give a ratio of at least 9, too large for this block.

Consequently if no prime pair occurs, the sum of the products of
the two von Mangoldt weights is at most 9216 m^7. This bound and
the periodic summation below are unconditional.

Now take m = z! and X = m^8. Split the divisor formula for each
weight at z. All summands use -μ(d) log d. The short part depends
only on the residue modulo m, and so does the progression condition
once z ≥ 12. The block contains exactly m^7 full periods.

H1 concerns just one period of the two short sums. H2 bounds the
signed contribution with one large divisor and H3 the contribution
with two. These are open estimates. Together they would give at
least X/200 in arbitrarily large blocks, exceeding the contribution
possible from higher powers. The earlier mod-30 reduction asks
directly for prime values in a progression. Here the three bounds
are formulated entirely in terms of divisibility and Möbius sums.
-/
open Finset ArithmeticFunction
open scoped Classical

theorem modThree (n : ℕ) (h : 3 ∣ n) (hn : 3 ≤ n) :
    (n^3 - 2) % 3 = 1 ∧ (n^3 + 2) % 3 = 2 := by
  have hl := Nat.pow_le_pow_left hn 3
  have hdiv : 3 ∣ n^3 := dvd_pow h (by decide)
  have := Nat.dvd_iff_mod_eq_zero.mp hdiv
  omega

theorem proper_pow {p e y : ℕ} (hp : p.Prime) (he : 0 < e) (h : p^e = y)
    (hy : ¬ y.Prime) (hm : y%4 = 3) (h9 : y%9 = 2 ∨ y%9 = 7) :
    3 ≤ p ∧ Odd e ∧ 5 ≤ e := by
  have hodd : Odd e := by
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | ho
    · have hs : (p^k)^2 % 4 = 3 := by
        rw [← pow_mul, Nat.mul_two, ← hk, h, hm]
      rw [Nat.pow_mod] at hs
      have ha : (p^k)%4 < 4 := Nat.mod_lt _ (by decide)
      generalize (p^k)%4 = j at *
      interval_cases j <;> norm_num at hs
    · exact ho
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    by_contra! hh
    have heq : p = 2 := by omega
    have hd : 2 ∣ y := h ▸ dvd_pow (show 2 ∣ p by omega) he.ne'
    omega
  have hn1 : e ≠ 1 := by rintro rfl; rw [pow_one] at h; exact hy (h ▸ hp)
  have hn3 : e ≠ 3 := by
    rintro rfl
    rw [← h, Nat.pow_mod] at h9
    have ha : p%9 < 9 := Nat.mod_lt _ (by decide)
    generalize p%9 = j at *
    interval_cases j <;> norm_num at h9
  obtain ⟨k, hk⟩ := hodd
  exact ⟨hp3, ⟨k, hk⟩, by omega⟩

theorem block_residues {n : ℕ} (hn : n%12 = 9) :
    (n^3 - 2)%4 = 3 ∧ (n^3 + 2)%4 = 3 ∧
    (n^3 - 2)%9 = 7 ∧ (n^3 + 2)%9 = 2 := by
  have hn4 : n%4 = 1 := by omega
  have h4 : n^3%4 = 1 := by rw [Nat.pow_mod, hn4]
  have hd : 3 ∣ n := by omega
  have h9 : 9 ∣ n^3 := dvd_trans (by decide : 9 ∣ 3^3) (pow_dvd_pow_of_dvd hd 3)
  have he := Nat.dvd_iff_mod_eq_zero.mp h9
  have hl : 9 ≤ n^3 := (by omega : 9 ≤ n).trans (Nat.le_self_pow (by decide) _)
  omega

theorem pow_separation {p i j : ℕ} (hp : 3 ≤ p) (hi : Odd i) (hj : Odd j) (h : i < j) :
    9 * p^i ≤ p^j := by
  have hij : 2 + i ≤ j := by
    obtain ⟨u, hu⟩ := hi
    obtain ⟨v, hv⟩ := hj
    omega
  have h9 : 9 ≤ p^2 := Nat.pow_le_pow_left hp 2
  exact (Nat.mul_le_mul_right _ h9).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hij)

theorem small_base {m p : ℕ} (hm : 2 ≤ m) (h : p^5 ≤ 8*m^24+2) : p < 2*m^5 := by
  have h₁ : 2^24 ≤ m^24 := Nat.pow_le_pow_left hm _
  have h₂ : m^24 ≤ m^25 := Nat.pow_le_pow_right (by omega) (by decide)
  apply (Nat.pow_lt_pow_iff_left (n := 5) (by decide)).mp
  rw [mul_pow, ← pow_mul]
  norm_num
  omega

theorem few_powers (S : Finset ℕ) (y : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hb : ∀ i ∈ S, m^24 ≤ y i + 2 ∧ y i ≤ 8*m^24 + 2)
    (hr : ∀ i ∈ S, y i%4 = 3 ∧ (y i%9 = 2 ∨ y i%9 = 7))
    (hinj : Set.InjOn y S) :
    (S.filter fun i => IsPrimePow (y i) ∧ ¬ (y i).Prime).card ≤ 2*m^5 := by
  let E := S.filter fun i => IsPrimePow (y i) ∧ ¬ (y i).Prime
  have hw : ∀ i ∈ E, ∃ p e : ℕ, p < 2*m^5 ∧ 3 ≤ p ∧ Odd e ∧ p^e = y i := by
    intro i hi
    obtain ⟨hs, hpw, hn⟩ := mem_filter.mp hi
    obtain ⟨p, e, hp, he, hy⟩ := (isPrimePow_nat_iff _).mp hpw
    obtain ⟨hp₁, he₁, he₂⟩ := proper_pow hp he hy hn (hr i hs).1 (hr i hs).2
    have hh : p^5 ≤ 8*m^24+2 := (Nat.pow_le_pow_right hp.pos he₂).trans
      (hy.le.trans (hb i hs).2)
    exact ⟨p, e, small_base hm hh, hp₁, he₁, hy⟩
  choose! p e h using hw
  have hsep : ∀ i ∈ E, ∀ j ∈ E, p i = p j → e j ≤ e i := by
    intro i hi j hj hp
    obtain ⟨_, hpi, hei, hyi⟩ := h i hi
    obtain ⟨_, _, hej, hyj⟩ := h j hj
    by_contra! hlt
    have hpow := pow_separation hpi hei hej hlt
    rw [hyi, hp, hyj] at hpow
    have li := (hb i (mem_filter.mp hi).1).1
    have uj := (hb j (mem_filter.mp hj).1).2
    have h₁ : 2^24 ≤ m^24 := Nat.pow_le_pow_left hm _
    omega
  change E.card ≤ _
  rw [← card_range (2*m^5)]
  refine card_le_card_of_injOn p (fun i hi => mem_range.mpr (h i hi).1) ?_
  intro i hi j hj hp
  have he := Nat.le_antisymm (hsep j hj i hi hp.symm) (hsep i hi j hj hp)
  apply hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
  rw [← (h i hi).2.2.2, ← (h j hj).2.2.2, hp, he]

theorem weight_le {m y : ℕ} (hm : 2 ≤ m) (hy : 0 < y) (hu : y ≤ 8*m^24+2) :
    vonMangoldt y ≤ 48 * (m : ℝ) := by
  have hu' : y ≤ (2*m)^24 := by
    rw [mul_pow]
    have := Nat.pow_le_pow_left hm 24
    omega
  have hm' : (0 : ℝ) < m := by positivity
  calc
    vonMangoldt y ≤ Real.log (y : ℝ) := vonMangoldt_le_log
    _ ≤ Real.log ((2*(m : ℝ))^24) := Real.log_le_log (by positivity) (by exact_mod_cast hu')
    _ ≤ 48 * (m : ℝ) := by
      rw [Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) * m by positivity)]

theorem no_hits_bound (S : Finset ℕ) (u v : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hu : ∀ n ∈ S, 0 < u n ∧ u n ≤ 8*m^24+2)
    (hv : ∀ n ∈ S, 0 < v n ∧ v n ≤ 8*m^24+2)
    (eu : (S.filter fun n => IsPrimePow (u n) ∧ ¬ (u n).Prime).card ≤ 2*m^5)
    (ev : (S.filter fun n => IsPrimePow (v n) ∧ ¬ (v n).Prime).card ≤ 2*m^5)
    (hn : ∀ n ∈ S, ¬ ((u n).Prime ∧ (v n).Prime)) :
    (∑ n ∈ S, vonMangoldt (u n) * vonMangoldt (v n)) ≤ 9216 * (m : ℝ)^7 := by
  let A := S.filter fun n => IsPrimePow (u n) ∧ ¬ (u n).Prime
  let B := S.filter fun n => IsPrimePow (v n) ∧ ¬ (v n).Prime
  have hc : (A ∪ B).card ≤ 4*m^5 := by
    have hc₁ := card_union_le A B
    change A.card ≤ _ at eu
    change B.card ≤ _ at ev
    omega
  have hs : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  calc
    _ = ∑ n ∈ A ∪ B, vonMangoldt (u n) * vonMangoldt (v n) := by
      symm
      refine sum_subset hs ?_
      intro n hns hnab
      by_contra h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
      have hpu := vonMangoldt_ne_zero_iff.mp h₁
      have hpv := vonMangoldt_ne_zero_iff.mp h₂
      exact hn n hns ⟨by
        by_contra hc'
        exact hnab (mem_union_left B (mem_filter.mpr ⟨hns, hpu, hc'⟩)), by
        by_contra hc'
        exact hnab (mem_union_right A (mem_filter.mpr ⟨hns, hpv, hc'⟩))⟩
    _ ≤ ∑ _n ∈ A ∪ B, (48 * (m : ℝ)) * (48 * m) := by
      refine sum_le_sum ?_
      intro n hn'
      obtain ⟨a, b⟩ := hu n (hs hn')
      obtain ⟨c, d⟩ := hv n (hs hn')
      exact mul_le_mul (weight_le hm a b) (weight_le hm c d) vonMangoldt_nonneg (by positivity)
    _ ≤ 4 * (m : ℝ)^5 * (48*m * (48*m)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

theorem forced_hit {m : ℕ} (hm : 2 ≤ m)
    (hbig : 9216 * (m : ℝ)^7 <
      ∑ n ∈ (Ico (m^8) (2*m^8)).filter (fun n => n%12 = 9),
        vonMangoldt (n^3 - 2) * vonMangoldt (n^3 + 2)) :
    ∃ n : ℕ, m ≤ n ∧ Odd n ∧ (n^3 - 2).Prime ∧ (n^3 + 2).Prime := by
  let S := (Ico (m^8) (2*m^8)).filter (fun n => n%12 = 9)
  let u := fun n : ℕ => n^3 - 2
  let v := fun n : ℕ => n^3 + 2
  have lower : ∀ i ∈ S, m^24 ≤ i^3 := by
    intro i hi
    have h := Nat.pow_le_pow_left (mem_Ico.mp (mem_filter.mp hi).1).1 3
    rw [← pow_mul] at h
    exact h
  have upper : ∀ i ∈ S, i^3 ≤ 8*m^24 := by
    intro i hi
    have h := Nat.pow_le_pow_left (mem_Ico.mp (mem_filter.mp hi).1).2.le 3
    rw [mul_pow, ← pow_mul] at h
    exact h
  have hu : ∀ i ∈ S, m^24 ≤ u i + 2 ∧ u i ≤ 8*m^24+2 := by
    intro i hi
    have := lower i hi
    have := upper i hi
    unfold u
    omega
  have hv : ∀ i ∈ S, m^24 ≤ v i + 2 ∧ v i ≤ 8*m^24+2 := by
    intro i hi
    have := lower i hi
    have := upper i hi
    unfold v
    omega
  have hpow : 2^24 ≤ m^24 := Nat.pow_le_pow_left hm 24
  have eu := few_powers S u hm hu (by
    intro i hi
    have h := block_residues (mem_filter.mp hi).2
    exact ⟨h.1, Or.inr h.2.2.1⟩) (by
    intro i hi j hj heq
    have := lower i hi
    have := lower j hj
    change i^3 - 2 = j^3 - 2 at heq
    have h₃ : i^3 = j^3 := by omega
    exact (Nat.pow_left_injective (by decide : 3 ≠ 0)) h₃)
  have ev := few_powers S v hm hv (by
    intro i hi
    have h := block_residues (mem_filter.mp hi).2
    exact ⟨h.2.1, Or.inl h.2.2.2⟩) (by
    intro i _ j _ heq
    exact (Nat.pow_left_injective (by decide : 3 ≠ 0)) (Nat.add_right_cancel heq))
  by_contra h
  refine hbig.not_ge (no_hits_bound S u v hm
    (fun n hn => ⟨by have := hu n hn; omega, (hu n hn).2⟩)
    (fun n hn => ⟨by have := hv n hn; omega, (hv n hn).2⟩) eu ev ?_)
  intro n hn hp
  obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
  have hm' : m ≤ n := (Nat.le_self_pow (by decide) _).trans (mem_Ico.mp hn₁).1
  have hod : Odd n := ⟨n/2, by omega⟩
  exact h ⟨n, hm', hod, hp⟩

theorem block_sum (f : ℕ → ℝ) (F : ℕ) (hf : ∀ n : ℕ, f (F+n) = f n) (k : ℕ) :
    (∑ n ∈ range (F*k), f n) = k * ∑ n ∈ range F, f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, add_comm (F*k), sum_range_add]
    simp_rw [hf]
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

theorem period_transfer (f : ℕ → ℝ) (F : ℕ) (hf : ∀ n : ℕ, f (F+n) = f n)
    (hs : (F : ℝ) / 100 ≤ ∑ n ∈ range F, f n) :
    (F : ℝ)^8 / 100 ≤ ∑ n ∈ Ico (F^8) (2*F^8), f n := by
  have hsum : (∑ n ∈ range (2*F^8), f n) =
      (∑ n ∈ range (F^8), f n) + ∑ n ∈ Ico (F^8) (2*F^8), f n :=
    (sum_range_add_sum_Ico f (by omega)).symm
  have h₁ := block_sum f F hf (F^7)
  have h₂ := block_sum f F hf (2*F^7)
  rw [show F*F^7 = F^8 by ring] at h₁
  rw [show F*(2*F^7) = 2*F^8 by ring] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left hs (show 0 ≤ (F : ℝ)^7 by positivity)
  linarith only [hsum, h₁, h₂, h₃]

theorem truncated_period (z : ℕ) (hz : 12 ≤ z) :
    let S := fun y : ℕ => ∑ d ∈ Icc 1 z, if d ∣ y then -(moebius d : ℝ) * Real.log d else 0
    let f := fun n : ℕ => if n%12 = 9 then S (n^3 - 2) * S (n^3 + 2) else 0
    ∀ n : ℕ, f (z.factorial+n) = f n := by
  intro S f n
  have h : z.factorial + n ≡ n [MOD z.factorial] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
      (dvd_refl z.factorial)).add_right n
  have h₁ : (z.factorial+n)%12 = n%12 := h.of_dvd (Nat.dvd_factorial (by decide) hz)
  simp only [f, h₁]
  split
  next hr =>
    have hn : 2 ≤ n^3 := (by omega : 2 ≤ n).trans (Nat.le_self_pow (by decide) _)
    have ha : 2 ≤ (z.factorial+n)^3 := hn.trans
      (Nat.pow_le_pow_left (Nat.le_add_left n _) _)
    have hS : ∀ a b : ℕ, a ≡ b [MOD z.factorial] → S a = S b := by
      intro a b hab
      refine sum_congr rfl ?_
      intro d hd
      obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
      simp only [hab.dvd_iff (Nat.dvd_factorial hd₁ hd₂)]
    rw [hS _ _ ((h.pow 3).sub ha hn (Nat.ModEq.refl 2)), hS _ _ ((h.pow 3).add_right 2)]
  next => rfl

theorem split_weight (z y : ℕ) (hy : 0 < y) :
    vonMangoldt y =
      (∑ d ∈ Icc 1 z, if d ∣ y then -(moebius d : ℝ) * Real.log d else 0) +
      ∑ d ∈ y.divisors with z < d, -(moebius d : ℝ) * Real.log d := by
  have hs : (Icc 1 z).filter (fun d => d ∣ y) =
      y.divisors.filter (fun d => d ≤ z) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨⟨_, hz⟩, h⟩ => ⟨⟨h, hy.ne'⟩, hz⟩,
      fun ⟨⟨h, _⟩, hz⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hy, hz⟩, h⟩⟩
  rw [← Finset.sum_filter, hs]
  have he : (∑ d ∈ y.divisors, (moebius d : ℝ) * Real.log d) = -vonMangoldt y :=
    sum_moebius_mul_log_eq
  have ha := sum_filter_add_sum_filter_not y.divisors (fun d => d ≤ z)
    (fun d => -(moebius d : ℝ) * Real.log d)
  simp only [not_le] at ha
  rw [ha]
  simp_rw [neg_mul]
  rw [sum_neg_distrib, he, neg_neg]

theorem combine_blocks (S : Finset ℕ) (u v : ℕ → ℕ) (a b : ℕ → ℝ) (X : ℝ)
    (hu : ∀ n ∈ S, vonMangoldt (u n) = a (u n) + b (u n))
    (hv : ∀ n ∈ S, vonMangoldt (v n) = a (v n) + b (v n))
    (h₁ : X / 100 ≤ ∑ n ∈ S, a (u n) * a (v n))
    (h₂ : -X / 400 ≤ ∑ n ∈ S, (a (u n) * b (v n) + b (u n) * a (v n)))
    (h₃ : -X / 400 ≤ ∑ n ∈ S, b (u n) * b (v n)) :
    X / 200 ≤ ∑ n ∈ S, vonMangoldt (u n) * vonMangoldt (v n) := by
  have he : (∑ n ∈ S, vonMangoldt (u n) * vonMangoldt (v n)) =
      (∑ n ∈ S, a (u n) * a (v n)) +
      (∑ n ∈ S, (a (u n) * b (v n) + b (u n) * a (v n))) +
      (∑ n ∈ S, b (u n) * b (v n)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro n hn
    rw [hu n hn, hv n hn]
    ring
  linarith only [he, h₁, h₂, h₃]

/-- A local lower bound involving only divisibility by d ≤ z, over a complete period. -/
def H1 : Prop :=
  ∀ Z : ℕ, ∃ z : ℕ, Z ≤ z ∧
    let F := z.factorial
    let a := fun y : ℕ => ∑ d ∈ Icc 1 z, if d ∣ y then -(moebius d : ℝ) * Real.log d else 0
    (F : ℝ) / 100 ≤ ∑ n ∈ range F with n%12 = 9, a (n^3 - 2) * a (n^3 + 2)

/-- A lower bound on the two sums with one divisor above the cutoff. -/
def H2 : Prop :=
  ∃ Z : ℕ, ∀ z : ℕ, Z ≤ z →
    let F := z.factorial
    let S := (Ico (F^8) (2*F^8)).filter fun n => n%12 = 9
    let a := fun y : ℕ => ∑ d ∈ Icc 1 z, if d ∣ y then -(moebius d : ℝ) * Real.log d else 0
    let b := fun y : ℕ => ∑ d ∈ y.divisors with z < d, -(moebius d : ℝ) * Real.log d
    (-(F : ℝ)^8) / 400 ≤ ∑ n ∈ S,
      (a (n^3 - 2) * b (n^3 + 2) + b (n^3 - 2) * a (n^3 + 2))

/-- A lower bound for the range where both divisors exceed z. -/
def H3 : Prop :=
  ∃ Z : ℕ, ∀ z : ℕ, Z ≤ z →
    let F := z.factorial
    let S := (Ico (F^8) (2*F^8)).filter fun n => n%12 = 9
    let b := fun y : ℕ => ∑ d ∈ y.divisors with z < d, -(moebius d : ℝ) * Real.log d
    (-(F : ℝ)^8) / 400 ≤ ∑ n ∈ S, b (n^3 - 2) * b (n^3 + 2)


theorem main : H1 → H2 → H3 → OMA.R_oeis_a077038_R1.H1 := by
  intro h₁ h₂ h₃
  obtain ⟨N, h₂⟩ := h₂
  obtain ⟨M, h₃⟩ := h₃
  apply Set.infinite_of_forall_exists_gt
  intro D
  obtain ⟨z, hz, hlocal⟩ := h₁ (N + M + D + 2000000)
  let F := z.factorial
  let S := (Ico (F^8) (2*F^8)).filter fun n => n%12 = 9
  let u := fun n : ℕ => n^3 - 2
  let v := fun n : ℕ => n^3 + 2
  let a := fun y : ℕ => ∑ d ∈ Icc 1 z, if d ∣ y then -(moebius d : ℝ) * Real.log d else 0
  let b := fun y : ℕ => ∑ d ∈ y.divisors with z < d, -(moebius d : ℝ) * Real.log d
  have hz₀ : 12 ≤ z := by omega
  have hzF : z ≤ F := Nat.le_of_dvd (Nat.factorial_pos z) (Nat.dvd_factorial (by omega) le_rfl)
  have hsmall : (F : ℝ)^8 / 100 ≤ ∑ n ∈ S, a (u n) * a (v n) := by
    have h₀ : (F : ℝ) / 100 ≤ ∑ n ∈ range F with n%12 = 9, a (u n) * a (v n) := hlocal
    unfold S
    rw [sum_filter] at h₀ ⊢
    exact period_transfer (fun n => if n%12 = 9 then a (u n) * a (v n) else 0)
      F (truncated_period z hz₀) h₀
  have hmain : (F : ℝ)^8 / 200 ≤ ∑ n ∈ S, vonMangoldt (u n) * vonMangoldt (v n) := by
    refine combine_blocks S u v a b ((F : ℝ)^8) ?_ ?_ hsmall (h₂ z (by omega)) (h₃ z (by omega))
    · intro n hn
      have hr := (mem_filter.mp hn).2
      have hp : n ≤ n^3 := Nat.le_self_pow (by decide) _
      exact split_weight z (u n) (by unfold u; omega)
    · intro n _
      exact split_weight z (v n) (by unfold v; omega)
  have hF : (2000000 : ℝ) ≤ F := by exact_mod_cast (show 2000000 ≤ F by omega)
  have hp : 0 < (F : ℝ)^7 := pow_pos (by linarith) _
  have hbig : 9216 * (F : ℝ)^7 < (F : ℝ)^8 / 200 := by
    have h := mul_le_mul_of_nonneg_right hF hp.le
    linarith only [h, hp]
  obtain ⟨n, hn, hpair⟩ := forced_hit (by omega : 2 ≤ F) (hbig.trans_le hmain)
  exact ⟨n, hpair, by omega⟩

end OMA.R_oeis_a077038_R1_H1_R2
