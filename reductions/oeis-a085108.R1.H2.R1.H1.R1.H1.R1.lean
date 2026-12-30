import OMAReductions.R_oeis_a085108_R1_H2_R1_H1_R1
import Mathlib

/-!
# A sparse integral test for binary digit balance
Credit: @Zihanbubu, following the Walsh reduction in PR #388813.
Source: https://oeis.org/A085108 (Bailey and Crandall).

The square samples in H2 involve only integrated absolute deviations
of the doubling orbit, without floors of digits or shifted counts.
The first step is a universal finite identity.
-/

namespace OMA.R_oeis_a085108_R1_H2_R1_H1_R1_H1_R1
open Filter Topology Finset OMA.S_oeis_a085108

def H1 : Prop :=
  ∀ y : ℝ, ∀ i : ℕ,
    let f := fun j : ℕ => 1 - 2 * Int.fract (2^j * y)
    (if fracDigit 2 y i = 0 then (1 : ℝ) else -1) = 2 * f i - f (i+1)

def H2 : Prop :=
  let f := fun j : ℕ => 1 - 2 * Int.fract (2^j * artinConstant)
  Tendsto (fun m : ℕ =>
    (∑ j ∈ range (m^2), |∑ i ∈ range j, f i|) / (m : ℝ)^4) atTop (𝓝 0)

theorem doubling : H1 := by
  intro y i
  dsimp only [fracDigit, Int.fract]
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat]
  let a := (2:ℝ)^i * y
  have ha : (2:ℝ)^(i+1) * y = 2*a := by unfold a; ring
  rw [ha]
  change (if (⌊2*a⌋ % 2).toNat = 0 then (1:ℝ) else -1) =
    2 * (1 - 2 * (a - ⌊a⌋)) - (1 - 2 * (2*a - ⌊2*a⌋))
  have lo : 2*⌊a⌋ ≤ ⌊2*a⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le a]
  have hi : ⌊2*a⌋ < 2*⌊a⌋+2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one a]
  split
  · have h : ⌊2*a⌋ = 2*⌊a⌋ := by omega
    rw [h]
    push_cast
    ring
  · have h : ⌊2*a⌋ = 2*⌊a⌋+1 := by omega
    rw [h]
    push_cast
    ring

private lemma energy (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, f i)^2 ≤
      2 * (∑ j ∈ range n, |∑ i ∈ range j, f i|) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    push_cast
    have hx := abs_le.mp (hf n)
    have ht := mul_le_mul_of_nonneg_left (hf n) (abs_nonneg (∑ i ∈ range n, f i))
    rw [← abs_mul, mul_one] at ht
    nlinarith [le_trans (le_abs_self _) ht]

private lemma shift (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (n r : ℕ) :
    |(∑ i ∈ range n, f (i+r)) - ∑ i ∈ range n, f i| ≤ 2*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (∑ i ∈ range n, f (i+(r+1))) + f r =
        (∑ i ∈ range n, f (i+r)) + f (n+r) := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 r, zero_add] using
        (sum_range_succ' (fun i => f (i+r)) n).symm.trans (sum_range_succ _ _)
    push_cast
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp ih, abs_le.mp (hf (n+r)), abs_le.mp (hf r)])

private lemma sparse (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1)
    (h : Tendsto (fun m : ℕ =>
      (∑ j ∈ range (m^2), |∑ i ∈ range j, f i|) / (m : ℝ)^4) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp h (ε^2 / 64) (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (2 / ε^2)
  refine ⟨M^2 + L + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by positivity
  let m := n.sqrt + 1
  have hlow : n ≤ m^2 := by
    simpa only [m, sq, Nat.succ_eq_add_one] using (Nat.lt_succ_sqrt n).le
  have hm : M ≤ m := by nlinarith
  have hcoarse : m^2 ≤ 4*n := by
    have hsq := Nat.sqrt_le n
    have hs : 1 ≤ n.sqrt := by
      by_contra! hh
      have h0 : n.sqrt = 0 := by omega
      have ht := Nat.lt_succ_sqrt n
      rw [h0] at ht
      omega
    dsimp [m]
    nlinarith
  have hr : (m:ℝ)^2 ≤ 4*(n:ℝ) := by exact_mod_cast hcoarse
  have hr4 : (m:ℝ)^4 ≤ 16*(n:ℝ)^2 := by nlinarith [pow_le_pow_left₀ (by positivity) hr 2]
  have hm0 : (0:ℝ) < m := by dsimp [m]; positivity
  have hsum := hM m hm
  rw [Real.dist_eq, sub_zero] at hsum
  have ha := (div_lt_iff₀ (by positivity : 0 < (m:ℝ)^4)).mp
    (lt_of_le_of_lt (le_abs_self _) hsum)
  have hb := sum_le_sum_of_subset_of_nonneg (range_mono hlow)
    (fun j _ _ => abs_nonneg (∑ i ∈ range j, f i))
  have hc : 2 < (n:ℝ) * ε^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hε)).mp
      (lt_of_lt_of_le hL (by exact_mod_cast (show L ≤ n by omega)))
  have hed : (∑ i ∈ range n, f i)^2 < (ε*n)^2 := by
    linarith only [energy f hf n, hb, ha, mul_le_mul_of_nonneg_left hr4 (sq_nonneg ε),
      mul_lt_mul_of_pos_left hc hnR]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
  nlinarith [sq_abs (∑ i ∈ range n, f i), abs_nonneg (∑ i ∈ range n, f i),
    mul_pos hε hnR]

theorem main : H1 → H2 → OMA.R_oeis_a085108_R1_H2_R1_H1_R1.H1 := by
  intro hd h
  unfold OMA.R_oeis_a085108_R1_H2_R1_H1_R1.H1
  intro x r _
  let f := fun j : ℕ => 1 - 2 * Int.fract (2^j * artinConstant)
  have hf (j : ℕ) : |f j| ≤ 1 := by
    unfold f
    have hl := Int.fract_nonneg (2^j * artinConstant)
    have hu := Int.fract_lt_one (2^j * artinConstant)
    exact abs_le.mpr (by constructor <;> linarith)
  have base := sparse f hf h
  have shifted (s : ℕ) :
      Tendsto (fun n : ℕ => (∑ i ∈ range n, f (i+s)) / n) atTop (𝓝 0) := by
    have sm : Tendsto (fun n : ℕ =>
        ((∑ i ∈ range n, f (i+s)) - ∑ i ∈ range n, f i) / n) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n : ℕ => (2 * (s:ℝ)) / n)
      · intro n
        rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
        exact div_le_div_of_nonneg_right (shift f hf n s) (by positivity)
      · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_div, sub_add_cancel, zero_add] using sm.add base
  have he (i : ℕ) :
      (if fracDigit 2 artinConstant (i+r) = 0 then (1:ℝ) else -1) =
        2 * f (i+r) - f (i+(r+1)) := by
    rw [← Nat.add_assoc]
    exact hd _ _
  have hh := ((shifted r).const_mul 2).sub (shifted (r+1))
  simp only [mul_zero, sub_zero] at hh
  simpa only [x, he, sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc] using hh

end OMA.R_oeis_a085108_R1_H2_R1_H1_R1_H1_R1
