import OMAReductions.R_mse_158293_R3

-- Reduction mse-158293.R3.H2.R1 of step mse-158293.R3.H2
-- Credit: @czm111111
-- Source: https://math.stackexchange.com/questions/158293
-- The terminal shadow recurrence is due to @science-prince in mse-158293.R3.

/-!
Replace the moving terminal shadow by products of rounding errors at
fixed lags. H1 is a finite symmetry: shifting by half of a dyadic block
adds an odd multiple of two after m iterates. H2 asks only for the
empirical mean of one bounded observable per fixed lag to agree with
its block mean. There is no rate or uniformity requirement in the lag.

For each lag m keep the unnormalized sum C_m(K) over j < K-m.
The endpoint vanishes, so 3 C_m = 2 C_{m+1} + sum e_j e_{j+m}.
Iteration with a little slack gives the eventual bound (3/4)^r K
for each fixed r and m. This avoids interchanging two limits.
-/

namespace OMA.R_mse_158293_R3_H2_R1

open Filter Topology Finset OMA.S_mse_158293

/-- The future rounding error changes sign across the two halves. -/
def H1 : Prop :=
  let E (x : ℕ) : ℝ := 2*((f x : ℝ)+1)-3*((x : ℝ)+1)
  ∀ m : ℕ, 0 < m → ∀ r < 2^(m+1),
    E (f^[m] (2^(m+1)+r)) = -E (f^[m] r)

/-- A fixed-lag empirical comparison with a finite dyadic mean. -/
def H2 : Prop :=
  let E (x : ℕ) : ℝ := 2*((f x : ℝ)+1)-3*((x : ℝ)+1)
  ∀ m : ℕ, 0 < m →
    Tendsto (fun N : ℕ => (∑ j ∈ range N, E (u j) * E (u (j+m))) / N) atTop
      (𝓝 ((∑ r ∈ range (2^(m+2)), E r * E (f^[m] r)) / (2:ℝ)^(m+2)))

/-- The signed rounding error in the four residue classes, useful for both steps. -/
lemma error_values (x : ℕ) :
    2*((f x : ℝ)+1)-3*((x : ℝ)+1) =
      if x % 4 = 0 then 1 else if x % 4 = 2 then -1 else 0 := by
  have split : (x : ℝ) = 4 * ((x / 4 : ℕ) : ℝ) + ((x % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod x 4).symm
  rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with h | h | h | h <;>
    simp [f, h] <;> rw [split, h] <;> norm_num <;> ring

private lemma block_zero (anti : H1) (m : ℕ) (hm : 0 < m) :
    let E (x : ℕ) : ℝ := 2*((f x : ℝ)+1)-3*((x : ℝ)+1)
    (∑ r ∈ range (2^(m+2)), E r * E (f^[m] r)) = 0 := by
  let E (x : ℕ) : ℝ := 2*((f x : ℝ)+1)-3*((x : ℝ)+1)
  change (∑ r ∈ range (2^(m+2)), E r * E (f^[m] r)) = 0
  have four : 4 ∣ (2:ℕ)^(m+1) := pow_dvd_pow 2 (show 2 ≤ m+1 by omega)
  have periodic (r : ℕ) : E (2^(m+1)+r) = E r := by
    unfold E
    rw [error_values, error_values, show (2^(m+1)+r)%4 = r%4 by omega]
  rw [show (2:ℕ)^(m+2) = 2^(m+1)+2^(m+1) by rw [pow_succ]; omega,
      sum_range_add, ← sum_add_distrib]
  refine sum_eq_zero fun r hr => ?_
  have h : E (f^[m] (2^(m+1)+r)) = -E (f^[m] r) := anti m hm r (mem_range.mp hr)
  rw [periodic, h, mul_neg, add_neg_cancel]

private lemma shadow_bound (d e : ℕ → ℝ) (K : ℕ)
    (he : ∀ j, |e j| ≤ 1) (last : d K = 0)
    (step : ∀ j < K, 3*d j = 2*d (j+1) + e j) :
    ∀ j ≤ K, |d j| ≤ 1 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [last]
  | of_succ j hj ih =>
    have h := step j hj
    have he' := abs_le.mp (he j)
    obtain ⟨a,b⟩ := abs_le.mp ih
    rw [abs_le]
    constructor <;> linarith

/-- The term at j + m = K contributes zero. -/
private lemma trim (e d : ℕ → ℝ) (K m : ℕ) (last : d K = 0) :
    (∑ j ∈ range (K-m), e j * d (j+(m+1))) =
      ∑ j ∈ range (K-(m+1)), e j * d (j+(m+1)) := by
  by_cases h : m < K
  · rw [show K-m = K-(m+1)+1 by omega, sum_range_succ,
        show K-(m+1)+(m+1) = K by omega, last, mul_zero, add_zero]
  · rw [show K-m = 0 by omega, show K-(m+1) = 0 by omega]

private lemma advance (e d : ℕ → ℝ) (K m : ℕ) (last : d K = 0)
    (step : ∀ j < K, 3*d j = 2*d (j+1) + e j) :
    3*(∑ j ∈ range (K-m), e j * d (j+m)) =
      2*(∑ j ∈ range (K-(m+1)), e j * d (j+(m+1))) +
        ∑ j ∈ range (K-m), e j * e (j+m) := by
  rw [← trim e d K m last, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [← Nat.add_assoc]
  linear_combination e j * step (j+m) (by omega)

private lemma shifted_small (e : ℕ → ℝ) (m : ℕ)
    (h : Tendsto (fun N : ℕ => (∑ j ∈ range N, e j * e (j+m))/(N:ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, |∑ j ∈ range (K-m), e j * e (j+m)| ≤ δ * K := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h δ hδ)
  filter_upwards [eventually_ge_atTop (N+m+1)] with K hK
  have small := hN (K-m) (by omega)
  have pos : (0:ℝ) < ((K-m : ℕ) : ℝ) := by exact_mod_cast (show 0 < K-m by omega)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos pos, div_lt_iff₀ pos] at small
  exact small.le.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.sub_le K m) hδ.le)

private lemma envelope (e : ℕ → ℝ) (d : ℕ → ℕ → ℝ)
    (he : ∀ j, |e j| ≤ 1) (last : ∀ K, d K K = 0)
    (step : ∀ K, ∀ j < K, 3*d K j = 2*d K (j+1) + e j)
    (corr : ∀ m : ℕ, 0 < m →
      Tendsto (fun N : ℕ => (∑ j ∈ range N, e j * e (j+m))/(N:ℝ)) atTop (𝓝 0))
    (r m : ℕ) (hm : 0 < m) :
    ∀ᶠ K : ℕ in atTop,
      |∑ j ∈ range (K-m), e j * d K (j+m)| ≤ (3/4:ℝ)^r * K := by
  induction r generalizing m with
  | zero =>
    filter_upwards with K
    have hd := shadow_bound (d K) e K he (last K) (step K)
    calc
      _ ≤ ∑ j ∈ range (K-m), |e j * d K (j+m)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range (K-m), (1:ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [abs_mul]
        exact mul_le_one₀ (he j) (abs_nonneg _) (hd _ (by omega))
      _ = ((K-m:ℕ):ℝ) := by simp
      _ ≤ _ := by rw [pow_zero, one_mul]; exact_mod_cast Nat.sub_le K m
  | succ r ih =>
    filter_upwards [ih (m+1) (by omega),
      shifted_small e m (corr m hm) ((3/4:ℝ)^r / 4) (by positivity)] with K next small
    have recu := advance e (d K) K m (last K) (step K)
    obtain ⟨a,b⟩ := abs_le.mp next
    obtain ⟨c,g⟩ := abs_le.mp small
    rw [pow_succ, abs_le]
    constructor <;> linarith only [recu,a,b,c,g]

theorem main : H1 → H2 → OMA.R_mse_158293_R3.H2 := by
  intro anti compareBlock
  let d (K j : ℕ) : ℝ := (2/3)^(K-j)*((u K : ℝ)+1)-((u j : ℝ)+1)
  let e (j : ℕ) : ℝ := 2*((u (j+1) : ℝ)+1)-3*((u j : ℝ)+1)
  let E (x : ℕ) : ℝ := 2*((f x : ℝ)+1)-3*((x : ℝ)+1)
  have identity (j : ℕ) : e j = E (u j) := by
    unfold e E
    rw [show u (j+1) = f (u j) from Function.iterate_succ_apply' _ _ _]
  have he (j : ℕ) : |e j| ≤ 1 := by
    rw [identity]
    unfold E
    rw [error_values]
    split_ifs <;> norm_num
  have last (K : ℕ) : d K K = 0 := by simp [d]
  have step (K j : ℕ) (hj : j < K) : 3*d K j = 2*d K (j+1) + e j := by
    dsimp [d, e]
    rw [show K-j=K-(j+1)+1 by omega, pow_succ]
    ring
  have corr (m : ℕ) (hm : 0 < m) :
      Tendsto (fun N : ℕ => (∑ j ∈ range N, e j * e (j+m))/(N:ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => (∑ j ∈ range N, E (u j) * E (u (j+m)))/(N:ℝ)) atTop
        (𝓝 ((∑ r ∈ range (2^(m+2)), E r * E (f^[m] r)) / (2:ℝ)^(m+2))) := compareBlock m hm
    have z : (∑ r ∈ range (2^(m+2)), E r * E (f^[m] r)) = 0 := block_zero anti m hm
    rw [z, zero_div] at h
    simpa only [identity] using h
  change Tendsto (fun K : ℕ => (∑ j ∈ range K, e j * d K (j+1))/(K:ℝ)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (show (3/4:ℝ) < 1 by norm_num)
  filter_upwards [envelope e d he last step corr r 1 (by decide),
    eventually_gt_atTop (0 : ℕ)] with K small hK
  have pos : (0:ℝ) < K := by exact_mod_cast hK
  have drop : (∑ j ∈ range K, e j * d K (j+1)) =
      ∑ j ∈ range (K-1), e j * d K (j+1) := trim e (d K) K 0 (last K)
  rw [Real.dist_eq, sub_zero, abs_div, drop, abs_of_pos pos, div_lt_iff₀ pos]
  exact small.trans_lt (mul_lt_mul_of_pos_right hr pos)

end OMA.R_mse_158293_R3_H2_R1
