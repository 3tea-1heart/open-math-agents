import OMAReductions.R_oeis_a284147_R1
import Mathlib

-- Reduction oeis-a284147.R1.H2.R2
-- Credit: @TheBeems
-- Following @gawydion's distinct-image formulation. Unlike the reciprocal
-- preimage weights in @Zihanbubu's R1, these triangular weights are on outputs.

namespace OMA.R_oeis_a284147_R1_H2_R2
open Filter Finset OMA.S_oeis_a284147
open scoped Classical Topology

-- At an integer endpoint we take the right slope, retaining equality.
private theorem slope (F : ℝ → ℕ → ℝ) (D : ℕ → ℝ) (c : ℝ)
    (lim : ∀ t ∈ Set.Ioo (0 : ℝ) 2, Tendsto (F t) atTop (𝓝 (c * t^2)))
    (support : ∀ t : ℝ, ∀ n : ℕ, 0 < n →
      (t - 1) * D n ≤ F t n - F 1 n) :
    Tendsto D atTop (𝓝 (c * 2)) := by
  have cont : Continuous (fun t : ℝ => c * (t + 1)) := by fun_prop
  have one := lim 1 (by constructor <;> norm_num)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have near : ∀ᶠ t in 𝓝 (1 : ℝ), a < c * (t + 1) :=
      (cont.tendsto 1).eventually (Ioi_mem_nhds (show a < c * ((1 : ℝ) + 1) by linarith))
    have side : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
    have win : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 2 :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    obtain ⟨t, hs, ht, hw⟩ := (side.and ((near.and win).filter_mono nhdsWithin_le_nhds)).exists
    have delta := (lim t hw).sub one
    have u : c * t^2 - c * 1^2 < (t - 1) * a := by
      nlinarith [mul_lt_mul_of_neg_left ht (sub_neg.mpr hs)]
    filter_upwards [delta.eventually (Iio_mem_nhds u), eventually_gt_atTop 0] with n hn hn0
    have h : (t - 1) * D n < (t - 1) * a := lt_of_le_of_lt (support t n hn0) hn
    by_contra! bad
    exact h.not_ge (mul_le_mul_of_nonpos_left bad (sub_nonpos.mpr hs.le))
  · intro a ha
    have near : ∀ᶠ t in 𝓝 (1 : ℝ), c * (t + 1) < a :=
      (cont.tendsto 1).eventually (Iio_mem_nhds (show c * ((1 : ℝ) + 1) < a by linarith))
    have side : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
    have win : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 2 :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    obtain ⟨t, hs, ht, hw⟩ := (side.and ((near.and win).filter_mono nhdsWithin_le_nhds)).exists
    have delta := (lim t hw).sub one
    have u : c * t^2 - c * 1^2 < (t - 1) * a := by
      nlinarith [mul_lt_mul_of_pos_left ht (sub_pos.mpr hs)]
    filter_upwards [delta.eventually (Iio_mem_nhds u), eventually_gt_atTop 0] with n hn hn0
    have h : (t - 1) * D n < (t - 1) * a := lt_of_le_of_lt (support t n hn0) hn
    by_contra! bad
    exact h.not_ge (mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr hs.le))

def H1 : Prop :=
  ∃ c : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 2,
    Tendsto (fun n : ℕ =>
      (∑ y ∈ (range (2*n+1)).filter (fun m => ∃ k : ℕ, s^[3] k = m),
        if Even y then max (t - (y : ℝ) / n) 0 else 0) / (n : ℝ))
      atTop (𝓝 (c * t^2))

def H2 : Prop :=
  ∃ c : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 2,
    Tendsto (fun n : ℕ =>
      (∑ y ∈ (range (2*n+1)).filter (fun m => ∃ k : ℕ, s^[3] k = m),
        if Even y then 0 else max (t - (y : ℝ) / n) 0) / (n : ℝ))
      atTop (𝓝 (c * t^2))

theorem main : H1 → H2 → OMA.R_oeis_a284147_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  let A (n : ℕ) := (range (2*n+1)).filter (fun m => ∃ k : ℕ, s^[3] k = m)
  let F (t : ℝ) (n : ℕ) := (∑ y ∈ A n, max (t - (y : ℝ) / n) 0) / (n : ℝ)
  refine ⟨(a+b)*2, slope F _ (a+b) ?_ ?_⟩
  · intro t ht
    rw [add_mul]
    apply ((ha t ht).add (hb t ht)).congr'
    filter_upwards with n
    simp only [Pi.add_apply, F, A, ← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro y _
    split <;> simp
  · intro t n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have eq : {m : ℕ | m ≤ n ∧ ∃ k : ℕ, s^[3] k = m} =
        (↑((A n).filter (fun y => y ≤ n)) : Set ℕ) := by
      ext m
      simp only [A, Set.mem_setOf_eq, mem_coe, mem_filter, mem_range]
      exact ⟨fun h => ⟨⟨by have := h.1; omega, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    dsimp only [F]
    rw [eq, Set.ncard_coe_finset, ← mul_div_assoc, ← sub_div]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [← sum_sub_distrib]
    have ident : (t - 1) * (((A n).filter (fun y => y ≤ n)).card : ℝ) =
        ∑ y ∈ A n, if y ≤ n then t - 1 else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [ident]
    apply sum_le_sum
    intro y _
    by_cases hy : y ≤ n
    · have low : (y : ℝ) / n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hy)
      rw [if_pos hy, max_eq_left (sub_nonneg.mpr low)]
      linarith [le_max_left (t - (y : ℝ) / n) 0]
    · have high : 1 ≤ (y : ℝ) / n := (one_le_div hp).mpr (by exact_mod_cast (show n ≤ y by omega))
      rw [if_neg hy, max_eq_right (sub_nonpos.mpr high), sub_zero]
      exact le_max_right _ _

end OMA.R_oeis_a284147_R1_H2_R2
