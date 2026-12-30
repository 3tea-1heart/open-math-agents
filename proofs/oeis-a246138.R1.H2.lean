import OMAReductions.R_oeis_a246138_R1
import Mathlib

/-!
# Ratio and root-ratio monotonicity for A246138

The binomial telescoper for A246065 is the negated second difference of the
weighted residual of a three-term recurrence for A246138. The recurrence
traps the successive ratios between rational bounds, giving their strict
increase and strict log-concavity. The latter propagates strict concavity
of the logarithms of the roots.
-/

namespace OMA.A246138

open OMA.S_oeis_a246138 Filter Topology

/- The binomial telescoping certificate for `u` is from
   proofs/oeis-a246065.lean. -/

private def summand (n k : ℕ) : ℚ :=
  (n.choose k : ℚ) ^ 2 * k.centralBinom / (2 * k - 1)

private def certificate (n k : ℕ) : ℚ :=
  ((n + 3).choose k : ℚ) ^ 2 * k.centralBinom / (2 * k - 1) * k ^ 3 *
    (4 * (n + 3) + (2 * n + 3) * (4 * n + 13) * k - 2 * (5 * n + 11) * k ^ 2 + 3 * k ^ 3) /
    ((n + 2) ^ 2 * (n + 3) ^ 2)

private lemma choose_prev (n k : ℕ) :
    (n.choose k : ℚ) = (n + 1).choose k * (n + 1 - k) / (n + 1) := by
  by_cases hk : k ≤ n + 1
  · have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq n k)
    push_cast [hk] at h
    rw [eq_div_iff (by positivity)]
    exact h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]

private lemma certificate_identity (n k : ℕ) (hk : k ≤ n + 3) :
    9 * (n + 1) ^ 2 * summand n k
      - (19 * n ^ 2 + 58 * n + 63) * summand (n + 1) k
      + (11 * n ^ 2 + 46 * n + 47) * summand (n + 2) k
      - (n + 3) ^ 2 * summand (n + 3) k
    = certificate n (k + 1) - certificate n k := by
  have h1 : ((n + 3).choose (k + 1) : ℚ) = (n + 3).choose k * ((n : ℚ) + 3 - k) / (k + 1) := by
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (n + 3) k)
    push_cast [hk] at h
    rw [eq_div_iff (by positivity)]
    exact h
  have h2 : ((k + 1).centralBinom : ℚ) = k.centralBinom * (2 * (2 * k + 1)) / (k + 1) := by
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at h
    rw [eq_div_iff (by positivity)]
    linear_combination h
  have h3 : 2 * (k : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : 2 * k ≠ 1))
  have h4 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  unfold summand certificate
  rw [h1, h2, choose_prev n, choose_prev (n + 1), choose_prev (n + 2)]
  push_cast
  rw [show 2 * ((k : ℚ) + 1) - 1 = 2 * k + 1 by ring]
  field_simp
  ring

private lemma sum_to_range (m N : ℕ) (hm : m ≤ N) :
    u m = ∑ k ∈ Finset.range (N + 1), summand m k :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hk => by
    simp [Nat.choose_eq_zero_of_lt (show m < k by simpa using hk)]

private def S (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, u k

/-- The recurrence for the sums `S`: the telescoper for `u` is the negated second difference
of its weighted residual. -/
private lemma S_rec (n : ℕ) :
    (n + 1) ^ 2 * (S (n + 2) + 9 * S n) = (10 * n ^ 2 + 4 * n) * S (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [S, u, Finset.sum_range_succ, Nat.choose]
  | one => norm_num [S, u, Finset.sum_range_succ, Nat.choose]
  | more n ih ih' =>
    simp only [S, Finset.sum_range_succ] at ih ih' ⊢
    push_cast at ih' ⊢
    have h := Finset.sum_range_sub (certificate n) (n + 4)
    rw [← Finset.sum_congr rfl fun k hk => certificate_identity n k (Finset.mem_range_succ_iff.1 hk)] at h
    simp (disch := omega) only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← sum_to_range] at h
    simp [certificate] at h
    linear_combination 2 * ih' - ih - h

private lemma S_eq (n : ℕ) : (S n : ℝ) = n ^ 2 * a n := by
  cases n with
  | zero => simp [S]
  | succ n =>
    unfold a S
    push_cast
    field_simp

private lemma a_rec (n : ℕ) : a (n + 2) =
    ((10 * n^2 + 4 * n) * a (n + 1) - 9 * n^2 * a n) / (n + 2)^2 := by
  have h := congrArg (Rat.cast (K := ℝ)) (S_rec n)
  push_cast [S_eq] at h
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (a := ((n : ℝ) + 1)^2) (by positivity)
  linear_combination h

private lemma a_one : a 1 = -1 := by
  norm_num [a, u]

private lemma positive_pair (n : ℕ) (hn : 3 ≤ n) : 0 < a n ∧ 3 * a n ≤ a (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [a_rec, a_one]
  | succ n hn ih =>
    have ha : 0 < a (n + 1) := by linarith [ih.1, ih.2]
    have hx : (3 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨ha, ?_⟩
    rw [a_rec n, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ih.2 (sq_nonneg (n : ℝ)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (by positivity : (0:ℝ) ≤ n + 1)) ha.le]

private lemma apos {n : ℕ} (hn : 3 ≤ n) : 0 < a n := (positive_pair n hn).1

private noncomputable def ratio (n : ℕ) : ℝ := a (n + 1) / a n

private lemma ratio_pos {n : ℕ} (hn : 3 ≤ n) : 0 < ratio n :=
  div_pos (apos (by omega)) (apos hn)

private noncomputable def step (x z : ℝ) : ℝ :=
  (10 * x^2 + 4 * x - 9 * x^2 / z) / (x + 2)^2

private lemma ratio_step (n : ℕ) (hn : 3 ≤ n) : ratio (n + 1) = step n (ratio n) := by
  have := (apos hn).ne'
  have := (apos (show 3 ≤ n + 1 by omega)).ne'
  unfold ratio step
  rw [a_rec n]
  field_simp

private lemma step_lt {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hyz : y < z) :
    step x y < step x z := by
  unfold step
  gcongr

/- For n = t + 7 the ratio lies between 9(4n−9)/(4n+7) − 208/n⁴ and
   9(4n−9)/(4n+7). The two bounds agree through order n⁻³. -/
private def N (t : ℝ) : ℝ := 9 * (4 * t + 19) * (t + 7) ^ 4 - 208 * (4 * t + 35)
private noncomputable def upper (t : ℝ) : ℝ := 9 * (4 * t + 19) / (4 * t + 35)
private noncomputable def lower (t : ℝ) : ℝ := N t / ((4 * t + 35) * (t + 7) ^ 4)

private lemma N_pos {t : ℝ} (ht : 0 ≤ t) : 0 < N t := by
  unfold N
  ring_nf
  positivity

private lemma step_fraction {x p q : ℝ} (hx : 0 < x) (hp : 0 < p) :
    step x (p / q) = ((10 * x^2 + 4 * x) * p - 9 * x^2 * q) / ((x + 2)^2 * p) := by
  unfold step
  field_simp

private lemma step_upper {t : ℝ} (ht : 0 ≤ t) : step (t + 7) (upper t) < upper (t + 1) := by
  unfold upper
  rw [step_fraction (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  ring_nf
  positivity

private lemma step_lower {t : ℝ} (ht : 0 ≤ t) : lower (t + 1) < step (t + 7) (lower t) := by
  have := N_pos ht
  unfold lower
  rw [step_fraction (by positivity) this,
    div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  unfold N
  ring_nf
  positivity

private lemma envelope_rise {t : ℝ} (ht : 0 ≤ t) : upper t < lower (t + 1) := by
  unfold upper lower
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  unfold N
  ring_nf
  positivity

private lemma envelope_concave {t : ℝ} (ht : 0 ≤ t) :
    upper t * upper (t + 2) < lower (t + 1) ^ 2 := by
  unfold upper lower
  rw [div_mul_div_comm, div_pow,
    div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  unfold N
  ring_nf
  positivity

private lemma envelope (m : ℕ) : lower m < ratio (m + 7) ∧ ratio (m + 7) < upper m := by
  induction m with
  | zero => norm_num [ratio, a_rec, a_one, lower, upper, N]
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [Nat.add_right_comm, ratio_step _ (by omega)]
    push_cast
    exact ⟨(step_lower hm).trans (step_lt (by positivity) (div_pos (N_pos hm) (by positivity)) ih.1),
      (step_lt (by positivity) (ratio_pos (by omega)) ih.2).trans (step_upper hm)⟩

private lemma ratio_rises (n : ℕ) (hn : 4 ≤ n) : ratio n < ratio (n + 1) := by
  by_cases h : 7 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hl := (envelope (m + 1)).1
    push_cast at hl
    exact (envelope m).2.trans ((envelope_rise m.cast_nonneg).trans hl)
  · interval_cases n <;> norm_num [ratio, a_rec, a_one]

private lemma ratio_log_concave (n : ℕ) (hn : 5 ≤ n) :
    ratio n * ratio (n + 2) < ratio (n + 1)^2 := by
  by_cases h : 7 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hu := (envelope (m + 2)).2
    have hl := (envelope (m + 1)).1
    push_cast at hu hl
    refine (mul_lt_mul'' (envelope m).2 hu (ratio_pos (by omega)).le (ratio_pos (by omega)).le).trans
      ((envelope_concave hm).trans (pow_lt_pow_left₀ hl ?_ two_ne_zero))
    exact (div_pos (N_pos (by positivity)) (by positivity)).le
  · interval_cases n <;> norm_num [ratio, a_rec, a_one]

private lemma ratio_limit : Tendsto ratio atTop (𝓝 9) := by
  rw [← tendsto_add_atTop_iff_nat 7]
  have h := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) 27 7 9 one_ne_zero
  rw [div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun m => (?_ : _ ≤ lower m).trans (envelope m).1.le) fun m => (envelope m).2.le.trans ?_
  · have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [lower, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
    unfold N
    ring_nf
    positivity
  · rw [upper, div_le_iff₀ (by positivity)]
    linarith

/- As in proofs/oeis-a245769.lean, log-concavity of the successive ratios
   propagates concavity of the logarithms of the roots via curvature. -/

private lemma log_ratio (n : ℕ) (hn : 3 ≤ n) :
    Real.log (ratio n) = Real.log (a (n + 1)) - Real.log (a n) :=
  Real.log_div (apos (by omega)).ne' (apos hn).ne'

/-- The negated second difference of the log roots, multiplied by n(n+1)(n+2), is positive. -/
private lemma curvature_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < 2 * n * (n + 2) * Real.log (a (n + 1)) - (n + 1) * (n + 2) * Real.log (a n) -
      n * (n + 1) * Real.log (a (n + 2)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 5
    · have key : a n ^ ((n + 1) * (n + 2)) * a (n + 2) ^ (n * (n + 1)) <
          a (n + 1) ^ (2 * n * (n + 2)) := by
        interval_cases n <;> norm_num [a_rec, a_one]
      have h0 := pow_pos (apos hn) ((n + 1) * (n + 2))
      have h2 := pow_pos (apos (show 3 ≤ n + 2 by omega)) (n * (n + 1))
      have := Real.log_lt_log (mul_pos h0 h2) key
      rw [Real.log_mul h0.ne' h2.ne', Real.log_pow, Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith only [this]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h0 := ratio_pos (show 3 ≤ m by omega)
      have h2 := ratio_pos (show 3 ≤ m + 2 by omega)
      have h1 := Real.log_lt_log (mul_pos h0 h2) (ratio_log_concave m (by omega))
      rw [Real.log_mul h0.ne' h2.ne', Real.log_pow, log_ratio m (by omega),
        log_ratio (m + 1) (by omega), log_ratio (m + 2) (by omega)] at h1
      have := ih m (by omega) (by omega)
      push_cast at h1 this ⊢
      linarith [mul_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) * (m + 2)) (sub_pos.2 h1)]

private lemma result : OMA.R_oeis_a246138_R1.H2 := by
  refine ⟨?_, ratio_limit, ?_, (eventually_ge_atTop 3).mono fun _ => apos⟩
  · exact strictMonoOn_of_lt_add_one (Set.ordConnected_Ici (a := 4))
      fun n _ hn _ => ratio_rises n hn
  · refine strictAntiOn_of_add_one_lt (Set.ordConnected_Ici (a := 3)) fun n _ hn _ => ?_
    change 3 ≤ n at hn
    simp only [Real.rpow_def_of_pos (apos hn), Real.rpow_def_of_pos (apos (show 3 ≤ n + 1 by omega)),
      Real.rpow_def_of_pos (apos (show 3 ≤ n + 1 + 1 by omega)), ← Real.exp_sub, Real.exp_lt_exp,
      mul_one_div]
    push_cast
    have := curvature_pos n hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    field_simp
    linarith

end OMA.A246138

theorem OMA.solution : OMA.R_oeis_a246138_R1.H2 := OMA.A246138.result
