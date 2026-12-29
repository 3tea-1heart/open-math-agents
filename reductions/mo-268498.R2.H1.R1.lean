import OMAReductions.R_mo_268498_R2

/-!
# MathOverflow 268498, from the Hardy–Littlewood prime-pair conjecture

The two hypotheses are the usual fixed-distance asymptotics with the
smaller prime strictly below x. Neither hypothesis demands consecutiveness.
At distance four we remove the pair (3,7) and prove that it is the only
exception. The full limit follows before the even subsequence is taken.
-/

-- Reduction mo-268498.R2.H1.R1 of step mo-268498.R2.H1
-- Credit: @GTXFerrari

namespace OMA.R_mo_268498_R2_H1_R1

open Filter Topology OMA.S_mo_268498

/-- Hardy–Littlewood for twins. The product is indexed by the candidate odd prime n+3. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    (((Finset.range x).filter fun p => p.Prime ∧ (p + 2).Prime).card : ℝ) *
      (Real.log x ^ 2 / x)) atTop
    (𝓝 (2 * ∏' n : ℕ, (1 + if (n + 3).Prime then -(1 / ((n : ℝ) + 2) ^ 2) else 0 : ℝ)))

/-- Hardy–Littlewood for cousins. The product is indexed by the candidate odd prime n+3. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    (((Finset.range x).filter fun p => p.Prime ∧ (p + 4).Prime).card : ℝ) *
      (Real.log x ^ 2 / x)) atTop
    (𝓝 (2 * ∏' n : ℕ, (1 + if (n + 3).Prime then -(1 / ((n : ℝ) + 2) ^ 2) else 0 : ℝ)))

/-- The correction terms of the odd-prime Euler factors are absolutely summable. -/
lemma corrections :
    Summable (fun n : ℕ => if (n + 3).Prime then -(1 / ((n : ℝ) + 2) ^ 2) else 0) := by
  have s := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < (2 : ℕ) by decide))
  refine s.of_norm_bounded (fun n => ?_)
  push_cast
  split
  · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
  · rw [norm_zero]
    positivity

lemma constant_pos : 0 < 2 * ∏' n : ℕ, (1 + if (n + 3).Prime then -(1 / ((n : ℝ) + 2) ^ 2) else 0 : ℝ) := by
  have pos (n : ℕ) :
      0 < (1 + if (n + 3).Prime then -(1 / ((n : ℝ) + 2) ^ 2) else 0 : ℝ) := by
    split
    · have h : 1 / ((n : ℝ) + 2) ^ 2 < 1 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    · norm_num
  have logs := Real.summable_log_one_add_of_summable corrections
  rw [← Real.rexp_tsum_eq_tprod pos logs]
  positivity

lemma scale_zero :
    Tendsto (fun x : ℕ => Real.log x ^ 2 / (x : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < (1 : ℝ) by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def, Real.rpow_two, Real.rpow_one] using
    h.comp (tendsto_natCast_atTop_atTop (R := ℝ))

lemma strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma next_le {k p : ℕ} (hp : p.Prime) (h : Nat.nth Nat.Prime k < p) :
    Nat.nth Nat.Prime (k+1) ≤ p := by
  have h₁ : k < Nat.count Nat.Prime p := strict.lt_iff_lt.mp (by rwa [Nat.nth_count hp])
  exact (strict.monotone (show k+1 ≤ Nat.count Nat.Prime p from h₁)).trans
    (Nat.nth_count hp).le

/-- Every prime pair at distance two is consecutive. For distance four
the only possible intervening prime is a+2, forcing a=3 by reduction modulo 3. -/
lemma adjacent {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hd : d = 2 ∨ d = 4) (hc : (a+d).Prime) (h : b ≤ a+d)
    (good : d = 2 ∨ a ≠ 3) : b = a+d := by
  have ha₂ := ha.two_le
  have h₁ := ha.eq_two_or_odd
  have h₂ := hb.eq_two_or_odd
  have h₃ := hc.eq_two_or_odd
  by_contra ne
  have ha₃ : 3 < a := by omega
  have avoid (p : ℕ) (hp : p.Prime) (hl : 3 < p) : p % 3 ≠ 0 := by
    intro hz
    exact hl.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero hz))
  have x := avoid a ha ha₃
  have y := avoid b hb (by omega)
  have z := avoid (a+d) hc (by omega)
  rw [show b = a + 2 by omega, Nat.add_mod] at y
  rw [show d = 4 by omega, Nat.add_mod] at z
  have := Nat.mod_lt a (by decide : 0 < 3)
  clear * - x y z this
  omega

/-- The gap indices 1,...,N correspond to smaller primes strictly below
the prime of zero-based index N. -/
lemma count_pairs (N d : ℕ) (hd : d = 2 ∨ d = 4) :
    count d N = ((Finset.range (Nat.nth Nat.Prime N)).filter fun p =>
      p.Prime ∧ (p+d).Prime ∧ (d = 2 ∨ p ≠ 3)).card := by
  unfold count
  refine Finset.card_bij (fun k _ => Nat.nth Nat.Prime (k-1)) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkg,gap⟩ := Finset.mem_filter.mp hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hkg
    have h := strict (show k-1 < k by omega)
    have he : Nat.nth Nat.Prime (k-1) + d = Nat.nth Nat.Prime k := by omega
    have pr : (Nat.nth Nat.Prime (k-1) + d).Prime := he ▸ Nat.prime_nth_prime _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (strict (by omega)),
      Nat.prime_nth_prime _, pr, ?_⟩
    rcases hd with rfl | rfl
    · exact Or.inl rfl
    right
    intro eq
    have hle := next_le (by decide : Nat.Prime 5)
      (show Nat.nth Nat.Prime (k-1) < 5 by omega)
    rw [Nat.sub_add_cancel lo] at hle
    omega
  · intro k hk j hj he
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have same := strict.injective he
    omega
  · intro p hp
    obtain ⟨h,ha,hc,good⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp h
    let i := Nat.count Nat.Prime p
    have he : Nat.nth Nat.Prime i = p := Nat.nth_count ha
    have hi : i < N := strict.lt_iff_lt.mp (by rwa [he])
    have h₁ : p < Nat.nth Nat.Prime (i+1) := he ▸ strict (show i < i+1 by omega)
    have h₂ : Nat.nth Nat.Prime (i+1) ≤ p+d := next_le hc (by rw [he]; omega)
    have eq := adjacent ha (Nat.prime_nth_prime _) h₁ hd hc h₂ good
    refine ⟨i+1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi⟩, ?_⟩, ?_⟩
    · rw [Nat.add_sub_cancel, he, eq, Nat.add_sub_cancel_left]
    · rw [Nat.add_sub_cancel, he]

lemma two_exact (N : ℕ) :
    count 2 N = ((Finset.range (Nat.nth Nat.Prime N)).filter fun p =>
      p.Prime ∧ (p+2).Prime).card := by
  simpa using count_pairs N 2 (Or.inl rfl)

lemma four_exact (N : ℕ) (hN : 2 ≤ N) :
    count 4 N + 1 = ((Finset.range (Nat.nth Nat.Prime N)).filter fun p =>
      p.Prime ∧ (p+4).Prime).card := by
  let s := (Finset.range (Nat.nth Nat.Prime N)).filter fun p => p.Prime ∧ (p+4).Prime
  have h : 3 ∈ s := by
    have hl := strict (show 1 < N from hN)
    rw [Nat.nth_prime_one_eq_three] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, by decide⟩
  have eq : count 4 N = (s.erase 3).card := by
    rw [count_pairs _ _ (Or.inr rfl)]
    apply congrArg Finset.card
    ext p
    simp only [s, Finset.mem_erase, Finset.mem_filter]
    simp only [show (4 : ℕ) ≠ 2 by decide, false_or]
    tauto
  exact eq ▸ Finset.card_erase_add_one h

lemma count_mono (d : ℕ) : Monotone (fun n => (count d n : ℝ)) := by
  intro m n h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1,hi.1.2.trans h⟩,hi.2⟩

lemma count_step (d n : ℕ) : (count d (n+1) : ℝ) ≤ count d n + (1 : ℝ) := by
  suffices count d (n+1) ≤ count d n + 1 by exact_mod_cast this
  unfold count
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le (n+1) _)
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact or_iff_not_imp_left.mpr fun ne => ⟨⟨hi.1.1, by omega⟩,hi.2⟩

lemma four_pos (n : ℕ) (hn : 4 ≤ n) : 0 < (count 4 n : ℝ) := by
  apply Nat.cast_pos.mpr
  apply Finset.card_pos.mpr
  refine ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hn⟩,?_⟩⟩
  rw [Nat.nth_prime_four_eq_eleven, show 4 - 1 = (3 : ℕ) by decide,
    Nat.nth_prime_three_eq_seven]

/-- The first gap of four is from 7 to 11, at the fourth index. -/
lemma four_zero_iff (n : ℕ) : count 4 n = 0 ↔ n < 4 := by
  constructor
  · intro h
    by_contra! hn
    have pos := four_pos n hn
    simp [h] at pos
  · intro hn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro k h
    obtain ⟨b,hk⟩ := Finset.mem_filter.mp h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp b
    have hi' : k ≤ 3 := by omega
    interval_cases k <;> norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven] at hk

/-- A positive nondecreasing count with bounded increments changes by
a ratio tending to one in two steps. This includes a bounded count. -/
lemma ratio_two_steps {g : ℕ → ℝ} (hm : Monotone g)
    (hp : ∀ n, 4 ≤ n → 0 < g n) (hs : ∀ n, g (n+1) ≤ g n + 1) :
    Tendsto (fun k : ℕ => g (2*(k+1)) / g (2*k)) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun _ => by omega)).tendsto_atTop
  rcases tendsto_atTop_of_monotone hm with h | ⟨l,h⟩
  · have hi := (tendsto_const_nhds (x := (1 : ℝ))).add ((h.comp ht).const_div_atTop 2)
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      exact (one_le_div (hp _ (by omega))).mpr (hm (by omega))
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hpos := hp (2*k) (by omega)
      change g (2*(k+1)) / g (2*k) ≤ 1 + 2 / g (2*k)
      have add : g (2*(k+1)) ≤ g (2*k) + 2 := by
        rw [show 2*(k+1) = 2*k+1+1 by omega]
        linarith [hs (2*k+1), hs (2*k)]
      apply le_trans (div_le_div_of_nonneg_right add hpos.le)
      rw [add_div, div_self hpos.ne']
  · have hpos : 0 < l := (hp 4 le_rfl).trans_le
      (ge_of_tendsto h ((eventually_ge_atTop 4).mono fun _ hn => hm hn))
    have r := ((h.comp ht).comp (tendsto_add_atTop_nat 1)).div (h.comp ht) hpos.ne'
    rw [div_self hpos.ne'] at r
    exact r

/-- The even-index assertion alone already implies the full assertion.
No infinitude of either kind of prime pair is assumed. -/
theorem even_suffices
    (h : Tendsto (fun k : ℕ => (count 2 (2*k) : ℝ) / count 4 (2*k)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (count 2 n : ℝ) / count 4 n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have r := ratio_two_steps (count_mono 4) four_pos (count_step 4)
  have low := (h.div r one_ne_zero).comp ht
  have high := ((h.comp (tendsto_add_atTop_nat 1)).mul r).comp ht
  rw [div_one] at low
  rw [one_mul] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    simp only [Function.comp_apply, Pi.div_apply]
    rw [div_div_div_cancel_right₀ (four_pos (2*(n/2)) (by omega)).ne']
    exact div_le_div₀ (by positivity) (count_mono 2 (by omega)) (four_pos n hn)
      (count_mono 4 (by omega))
  · filter_upwards [eventually_ge_atTop 4] with n hn
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (four_pos (2*(n/2+1)) (by omega)).ne']
    exact div_le_div₀ (by positivity) (count_mono 2 (by omega))
      (four_pos _ (by omega)) (count_mono 4 (by omega))

/-- The same hypotheses actually give the limit along all indices. -/
theorem full_limit (h₂ : H1) (h₄ : H2) :
    Tendsto (fun N : ℕ => (count 2 N : ℝ) / count 4 N) atTop (𝓝 1) := by
  let p := Nat.nth Nat.Prime
  let w (N : ℕ) := Real.log (p N) ^ 2 / (p N : ℝ)
  let C : ℝ := 2 * ∏' n : ℕ, (1 + if (n + 3).Prime then -(1 / ((n : ℝ) + 2) ^ 2) else 0 : ℝ)
  have hc : 0 < C := constant_pos
  have ht : Tendsto p atTop atTop := strict.tendsto_atTop
  have hw : Tendsto w atTop (𝓝 0) := scale_zero.comp ht
  have h₁ : Tendsto (fun N => (count 2 N : ℝ) * w N) atTop (𝓝 C) := by
    unfold H1 at h₂
    refine (h₂.comp ht).congr' (Eventually.of_forall fun N => ?_)
    change _ = (count 2 N : ℝ) * w N
    rw [two_exact]
    rfl
  have h₂' : Tendsto (fun N => (count 4 N : ℝ) * w N) atTop (𝓝 C) := by
    unfold H2 at h₄
    have h := (h₄.comp ht).sub hw
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    change ((((Finset.range (Nat.nth Nat.Prime N)).filter fun a =>
      a.Prime ∧ (a+4).Prime).card : ℝ) * w N - w N) = _
    rw [← four_exact N hN, Nat.cast_add, Nat.cast_one]
    ring
  have htend := h₁.div h₂' hc.ne'
  rw [div_self hc.ne'] at htend
  refine htend.congr' (Eventually.of_forall fun N => ?_)
  have hprime : 1 < (p N : ℝ) := by exact_mod_cast (Nat.prime_nth_prime N).one_lt
  have hw' : 0 < w N := div_pos (pow_pos (Real.log_pos hprime) _) (by linarith)
  exact mul_div_mul_right _ _ hw'.ne'

theorem main : H1 → H2 → OMA.R_mo_268498_R2.H1 := by
  intro h₁ h₂
  have h : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun _ => by omega)).tendsto_atTop
  exact (full_limit h₁ h₂).comp h

end OMA.R_mo_268498_R2_H1_R1
