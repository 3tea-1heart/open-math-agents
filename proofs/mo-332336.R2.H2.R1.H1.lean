import OMAReductions.R_mo_332336_R2_H2_R1

/-!
A periodic tail would give a rational continuation of the binary series.
Splitting off the first block of the tail gives the denominator one minus
the period power. A root of minus one lies on the unit circle and avoids
all zeros of this denominator.
-/

open OMA.S_mo_332336

private def blockSum (c : ℕ → Bool) (t b : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range t, coefficient c (k + b) * z ^ (k + b)

private lemma block_analytic (c : ℕ → Bool) (t b : ℕ) (z : ℂ) :
    AnalyticAt ℂ (blockSum c t b) z := by
  unfold blockSum
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.mul (analyticAt_id.pow _)

private lemma sum_formula (c : ℕ → Bool) (t : ℕ)
    (h : ∀ i, c (t + i) = c (2 * t + i)) (z : ℂ) (hz : ‖z‖ < 1)
    (hd : 1 - z ^ t ≠ 0) :
    blockSum c t 0 z + blockSum c t t z / (1 - z ^ t) =
      ∑' k : ℕ, coefficient c k * z ^ k := by
  let f := fun k => coefficient c k * z ^ k
  have hf : Summable f := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
    intro k
    by_cases hk : c k = true
    · simp [f, coefficient, hk, norm_pow]
    · simp [f, coefficient, hk, pow_nonneg (norm_nonneg z)]
  have ht : Summable (fun k => f (k + t)) :=
    hf.comp_injective (i := fun k => k + t) (fun _ _ he => Nat.add_right_cancel he)
  have shift (k : ℕ) : f (k + t + t) = f (k + t) * z ^ t := by
    have hc : c (k + t + t) = c (k + t) := by
      rw [show k + t + t = 2 * t + k by omega, ← h k, Nat.add_comm]
    unfold f coefficient
    rw [hc, pow_add z (k + t), mul_assoc]
  have tail := ht.sum_add_tsum_nat_add t
  simp only [shift, tsum_mul_right] at tail
  change (∑ k ∈ Finset.range t, f k) + (∑ k ∈ Finset.range t, f (k + t)) / (1 - z ^ t) =
    ∑' k, f k
  rw [← hf.sum_add_tsum_nat_add t]
  congr 1
  apply (div_eq_iff hd).mpr
  rw [mul_sub, mul_one]
  exact eq_sub_of_add_eq tail

theorem OMA.solution : OMA.R_mo_332336_R2_H2_R1.H1 := by
  intro c hc t ht
  by_contra! h
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) ht
  have hnorm : ‖ξ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg ξ) zero_le_one ht.ne').mp
    rw [← norm_pow, hξ, norm_neg, norm_one, one_pow]
  let D := fun z : ℂ => 1 - z ^ t
  have hd : D ξ ≠ 0 := by norm_num [D, hξ]
  have hcont : ContinuousAt D ξ := by unfold D; fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hd)
  apply hc ξ hnorm
  refine ⟨r, fun z => blockSum c t 0 z + blockSum c t t z / D z, hr, ?_, ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ D z := analyticAt_const.sub (analyticAt_id.pow t)
    exact (block_analytic c t 0 z).add ((block_analytic c t t z).div ha (hball hz))
  · intro z hz hz'
    exact sum_formula c t h z hz' (hball hz)
