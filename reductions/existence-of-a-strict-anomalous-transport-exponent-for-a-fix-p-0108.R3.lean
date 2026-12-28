import OMAStatements.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
import Mathlib

-- Reduction existence-of-a-strict-anomalous-transport-exponent-for-a-fix-p-0108.R3
-- Credit: @minimumnz
-- Source: https://lefttosolve.com/physics/p/existence-of-a-strict-anomalous-transport-exponent-for-a-fix-p-0108
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dd15fae39e8642dfda33fde6cff8d68498583d6/reductions/existence-of-a-strict-anomalous-transport-exponent-for-a-fix-p-0108.R2.lean#L4-L7
-- The preceding reduction introduced the logarithmic sampling approach.
-- Here cumulative monotonicity replaces its separate scale-transfer hypothesis.
-- Each stride estimate may start at a different time and have a sublinear excess.

namespace OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R3

open Filter Topology Finset

/-- An upper bound on increments over a fixed positive stride, valid on a tail,
gives a global affine upper bound. The threshold may depend on the stride. -/
lemma affine_of_eventually_stride (f : ℕ → ℝ) (k : ℕ) (hk : 0 < k) (r : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, f (n + k) ≤ f n + r * k) :
    ∃ C : ℝ, ∀ n : ℕ, f n ≤ r * n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let C := ∑ i ∈ range (N + k), |f i - r * i|
  refine ⟨C, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < N + k
    · have hle : |f n - r * n| ≤ C :=
        single_le_sum (f := fun i : ℕ => |f i - r * i|) (fun _ _ => abs_nonneg _)
          (mem_range.mpr hsmall)
      linarith [(le_abs_self (f n - r * n)).trans hle]
    · have hk' : k ≤ n := by omega
      have hstep := hN (n-k) (by omega)
      rw [Nat.sub_add_cancel hk'] at hstep
      have hprev := ih (n-k) (by omega)
      rw [Nat.cast_sub hk'] at hprev
      linarith

/-- A version of Fekete's lemma with eventual increments. The bound w k need
only apply for large n depending on k. Its excess over f k may grow sublinearly.
The limiting slope is the infimum of the positive-stride bounds w k / k. -/
theorem tendsto_of_tail_increments (f w : ℕ → ℝ) (a : ℝ)
    (hlower : ∀ᶠ n : ℕ in atTop, a * n ≤ f n)
    (hstep : ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, f (n+k) ≤ f n + w k)
    (hcost : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, w k ≤ f k + ε * k) :
    ∃ L : ℝ, a ≤ L ∧ (∀ k : ℕ, 0 < k → L * k ≤ w k) ∧
      Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L) := by
  let S := (fun k : ℕ => w k / (k : ℝ)) '' Set.Ioi (0 : ℕ)
  have ne : S.Nonempty := ⟨w 1 / (1 : ℕ), 1, by simp, rfl⟩
  have upper (s : ℝ) (hs : s ∈ S) (b : ℝ) (hsb : s < b) :
      ∀ᶠ n : ℕ in atTop, f n / n < b := by
    obtain ⟨k, hk, rfl⟩ := hs
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
    have hinc : ∀ᶠ n : ℕ in atTop, f (n+k) ≤ f n + w k / k * k := by
      simpa only [div_mul_cancel₀ _ hk'.ne'] using hstep k hk
    obtain ⟨C,hC⟩ := affine_of_eventually_stride f k hk _ hinc
    have hz : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hz.eventually (gt_mem_nhds (sub_pos.mpr hsb)),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn'] at hn ⊢
    linarith [hC n]
  have low : ∀ s ∈ S, a ≤ s := by
    intro s hs
    by_contra! hsa
    obtain ⟨n, hn, hn', hn0⟩ :=
      ((upper s hs a hsa).and (hlower.and (eventually_gt_atTop (0 : ℕ)))).exists
    exact (not_lt_of_ge hn') ((div_lt_iff₀ (by exact_mod_cast hn0 : 0 < (n : ℝ))).1 hn)
  let L := sInf S
  have hL (k : ℕ) (hk : 0 < k) : L * k ≤ w k :=
    (le_div_iff₀ (by exact_mod_cast hk : 0 < (k : ℝ))).1
      (csInf_le (show BddBelow S from ⟨a,low⟩) ⟨k,hk,rfl⟩)
  refine ⟨L, le_csInf ne low, hL, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    filter_upwards [hcost ((L-b)/2) (by linarith), eventually_gt_atTop (0 : ℕ)]
      with n hn hn0
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    rw [lt_div_iff₀ hn']
    linarith [hL n hn0, mul_pos (sub_pos.mpr hb) hn']
  · intro b hb
    have hex : ∃ s ∈ S, s < b := by
      by_contra! hall
      exact (not_le_of_gt hb) (le_csInf ne hall)
    obtain ⟨s, hs, hsb⟩ := hex
    exact upper s hs b hsb

/-- Consecutive logarithmic samples bracket the true logarithmic moment.
The additive constants cover rounding and the replacement of M by 1 + M. -/
lemma logMoment_sandwich (M : ℕ → ℝ)
    (hm : Monotone (fun T : ℕ => (T : ℝ) * M T))
    (T k : ℕ) (hT : 0 < (T : ℝ))
    (hl : (k : ℝ) ≤ Real.log T) (hu : Real.log T ≤ (k : ℝ) + 1)
    (hA : 1 ≤ M ⌈Real.exp (k : ℝ)⌉₊) :
    Real.log (1 + M ⌈Real.exp (k : ℝ)⌉₊) - (1 + Real.log 2) ≤ Real.log (M T) ∧
      Real.log (M T) ≤ Real.log (1 + M ⌈Real.exp ((k+1 : ℕ) : ℝ)⌉₊) + (1 + Real.log 2) := by
  let A := ⌈Real.exp (k : ℝ)⌉₊
  let B := ⌈Real.exp ((k+1 : ℕ) : ℝ)⌉₊
  change 1 ≤ M A at hA
  change Real.log (1 + M A) - _ ≤ _ ∧ _ ≤ Real.log (1 + M B) + _
  have hAT : A ≤ T := Nat.ceil_le.2 ((Real.le_log_iff_exp_le hT).1 hl)
  have hTB : T ≤ B := by
    have h : (T : ℝ) ≤ Real.exp ((k+1 : ℕ) : ℝ) :=
      (Real.log_le_iff_le_exp hT).1 (by push_cast; exact hu)
    exact_mod_cast (h.trans (Nat.le_ceil _))
  have hAexp : Real.exp (k : ℝ) ≤ A := Nat.le_ceil _
  have hAp : (0 : ℝ) < A := lt_of_lt_of_le (Real.exp_pos _) hAexp
  have hBp : (0 : ℝ) < B := hT.trans_le (by exact_mod_cast hTB)
  have mA : 0 < M A := zero_lt_one.trans_le hA
  have tlo : (A : ℝ) * M A ≤ (T : ℝ) * M T := hm hAT
  have thi : (T : ℝ) * M T ≤ (B : ℝ) * M B := hm hTB
  have mp := (mul_pos hAp mA).trans_le tlo
  have mT : 0 < M T := pos_of_mul_pos_right mp hT.le
  have mB : 0 < M B := pos_of_mul_pos_right (mp.trans_le thi) hBp.le
  have la : (k : ℝ) ≤ Real.log A := (Real.le_log_iff_exp_le hAp).2 hAexp
  have lb : Real.log B ≤ Real.log 2 + ((k : ℝ) + 1) := by
    apply (Real.log_le_iff_le_exp hBp).2
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hu' : (B : ℝ) < Real.exp ((k+1 : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    push_cast at hu'
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
  have lo := Real.log_le_log (mul_pos hAp mA) tlo
  have hi := Real.log_le_log mp thi
  rw [Real.log_mul hAp.ne' mA.ne', Real.log_mul hT.ne' mT.ne'] at lo
  rw [Real.log_mul hT.ne' mT.ne', Real.log_mul hBp.ne' mB.ne'] at hi
  constructor
  · have hal := Real.log_le_log (by linarith : 0 < 1 + M A)
      (show 1 + M A ≤ 2 * M A by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) mA.ne'] at hal
    linarith
  · linarith [Real.log_le_log mB (show M B ≤ 1 + M B by linarith)]

/-- Positive logarithmic growth along the exponential samples of a nonnegative
Cesàro mean transfers to all integer times. Only its cumulative total must be
monotone. No uniform upper bound on local changes of the mean is needed. -/
theorem tendsto_log_moment_of_samples (M : ℕ → ℝ)
    (hm : Monotone (fun T : ℕ => (T : ℝ) * M T)) (hM : ∀ T, 0 ≤ M T)
    (L : ℝ) (hL : 0 < L)
    (hs : Tendsto (fun k : ℕ => Real.log (1 + M ⌈Real.exp (k : ℝ)⌉₊) / k)
      atTop (𝓝 L)) :
    Tendsto (fun T : ℕ => Real.log (M T) / Real.log (T : ℝ)) atTop (𝓝 L) := by
  let g (n : ℕ) := Real.log (1 + M ⌈Real.exp (n : ℝ)⌉₊)
  let d (T : ℕ) := Real.log (T : ℝ)
  let k (T : ℕ) := ⌊d T⌋₊
  change Tendsto (fun n : ℕ => g n / n) atTop (𝓝 L) at hs
  have hd : Tendsto d atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp hd
  have hr : Tendsto (fun T => (k T : ℝ) / d T) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hd
  have hbig : Tendsto g atTop atTop := by
    refine (hs.pos_mul_atTop hL tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)
  have small (C : ℝ) : Tendsto (fun T => C / d T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have shifted (j : ℕ) :
      Tendsto (fun T => g (k T + j) / d T) atTop (𝓝 L) := by
    have hj : Tendsto (fun T => k T + j) atTop atTop := (tendsto_add_atTop_nat j).comp hk
    have hrj : Tendsto (fun T => ((k T + j : ℕ) : ℝ) / d T) atTop (𝓝 1) := by
      simpa only [Nat.cast_add, add_div, add_zero] using hr.add (small j)
    have h := (hs.comp hj).mul hrj
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hj.eventually (eventually_gt_atTop (0 : ℕ))] with T hT
    change g (k T + j) / ((k T + j : ℕ) : ℝ) * (((k T + j : ℕ) : ℝ) / d T) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast hT.ne' : ((k T+j : ℕ) : ℝ) ≠ 0)]
  let C := 1 + Real.log 2
  have low : Tendsto (fun T => (g (k T) - C) / d T) atTop (𝓝 L) := by
    simpa only [Nat.add_zero, sub_div, sub_zero] using (shifted 0).sub (small C)
  have high : Tendsto (fun T => (g (k T+1) + C) / d T) atTop (𝓝 L) := by
    simpa only [add_div, add_zero] using (shifted 1).add (small C)
  have sandwich : ∀ᶠ T : ℕ in atTop,
      g (k T) - C ≤ Real.log (M T) ∧ Real.log (M T) ≤ g (k T+1) + C := by
    filter_upwards [(hbig.comp hk).eventually (eventually_ge_atTop (Real.log 2)),
      hd.eventually (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℕ)]
      with T hlarge hdT hT
    have hA : 1 ≤ M ⌈Real.exp (k T : ℝ)⌉₊ := by
      have hpos : 0 < 1 + M ⌈Real.exp (k T : ℝ)⌉₊ := by
        linarith [hM ⌈Real.exp (k T : ℝ)⌉₊]
      have htwo := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) hpos).1 hlarge
      linarith
    exact logMoment_sandwich M hm T (k T) (by exact_mod_cast hT)
      (Nat.floor_le hdT.le) (Nat.lt_floor_add_one _).le hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [sandwich, hd.eventually (eventually_gt_atTop (0 : ℝ))] with T h hT
    exact div_le_div_of_nonneg_right h.1 hT.le
  · filter_upwards [sandwich, hd.eventually (eventually_gt_atTop (0 : ℝ))] with T h hT
    exact div_le_div_of_nonneg_right h.2 hT.le

/-- The fixed additive defect used in R2 is one possible choice of cost. -/
lemma costs_of_subadditive_offset (g : ℕ → ℝ) (C : ℝ)
    (h : Subadditive (fun n => g n + C)) :
    (∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, g (n+k) ≤ g n + (g k + C)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, g k + C ≤ g k + ε * k) := by
  constructor
  · intro k _
    filter_upwards with n
    have hc : g (n+k) + C ≤ g n + C + (g k + C) := h n k
    linarith
  · intro ε hε
    have hz : Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hz.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)] with k h hk
    linarith [(div_lt_iff₀ (by exact_mod_cast hk : 0 < (k : ℝ))).1 h]

/-- Cumulative masses of nonnegative Cesàro averages are monotone, including
at the zero index where both the initial interval and the average vanish. -/
lemma monotone_cesaro_total (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Monotone (fun T : ℕ => (T : ℝ) * (1 / (T : ℝ) * ∑ i ∈ Icc 1 T, u i)) := by
  have cancel (T : ℕ) :
      (T : ℝ) * (1 / (T : ℝ) * ∑ i ∈ Icc 1 T, u i) = ∑ i ∈ Icc 1 T, u i := by
    by_cases hT : T = 0
    · simp [hT]
    field_simp
  intro i j hij
  dsimp only
  rw [cancel, cancel]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hij) (fun a _ _ => hu a)

open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108

/-- For each stride k the increment bound need only hold past some N(k).
The excess of the bound over the sampled log moment can grow sublinearly.
One strictly subballistic stride suffices. -/
def H1 : Prop :=
  let g := fun n : ℕ => Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)
  ∃ w : ℕ → ℝ,
    (∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, g (n+k) ≤ g n + w k) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, w k ≤ g k + ε * k) ∧
    ∃ k : ℕ, 0 < k ∧ w k < 2 * (k : ℝ)

/-- Positive lower growth only on the sample sequence and only on a tail. -/
def H2 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
    a * n ≤ Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)

/-- The first two estimates in R2 imply both hypotheses of this reduction. -/
theorem of_constant_defect
    (hu : let g := fun n : ℕ => Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)
          ∃ C : ℝ, 0 ≤ C ∧ Subadditive (fun n => g n + C) ∧
            ∃ k : ℕ, 0 < k ∧ g k + C < 2 * (k : ℝ))
    (hl : ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, a * n ≤ Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)) :
    H1 ∧ H2 := by
  obtain ⟨C, _, hs, hw⟩ := hu
  obtain ⟨a, ha, hlow⟩ := hl
  let g := fun n : ℕ => Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)
  obtain ⟨hstep, hcost⟩ := costs_of_subadditive_offset g C hs
  exact ⟨⟨fun k => g k + C, hstep, hcost, hw⟩, ⟨a, ha, Eventually.of_forall hlow⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108.main := by
  intro hu hl
  obtain ⟨w, hstep, hcost, k, hk, hw⟩ := hu
  obtain ⟨a, ha, hlow⟩ := hl
  let g := fun n : ℕ => Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)
  obtain ⟨L, haL, hupper, hlim⟩ := tendsto_of_tail_increments g w a hlow hstep hcost
  have hL : 0 < L := ha.trans_le haL
  have h2 : L < 2 :=
    lt_of_mul_lt_mul_right ((hupper k hk).trans_lt hw) (Nat.cast_nonneg k)
  let u (t : ℕ) := ∑' x : ℤ, (x : ℝ) ^ 2 * probAt t x
  have hpos (t : ℕ) : 0 ≤ u t := by
    apply tsum_nonneg
    intro x
    exact mul_nonneg (sq_nonneg _) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have hM (T : ℕ) : 0 ≤ moment2 T :=
    mul_nonneg (by positivity) (sum_nonneg fun t _ => hpos t)
  have h := tendsto_log_moment_of_samples moment2 (monotone_cesaro_total u hpos) hM L hL hlim
  refine ⟨L / 2, by linarith, by linarith, ?_⟩
  have hconst : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  refine (h.div hconst (by norm_num : (2 : ℝ) ≠ 0)).congr' ?_
  filter_upwards with T
  change Real.log (moment2 T) / Real.log (T : ℝ) / 2 = _
  ring

end OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R3

