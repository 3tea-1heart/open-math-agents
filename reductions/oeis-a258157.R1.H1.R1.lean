import OMAReductions.R_oeis_a258157_R1
import Mathlib

/-!
# Two one-sided tests for the unordered five-digit marginals
Credit: @Zihanbubu. Source: OEIS A258157, Charles R Greathouse IV.
Uses half_sub from my earlier reduction R1.

The ten-digit problem uses complementary sets. Here look only at
a single five-digit window. Repeated digits discard a window, so the
total mass is not fixed. A lower bound for the probability of a valid
window and an upper bound for two independent indices giving the same
valid set suffice. Both asymptotic estimates are open.
-/

namespace OMA.R_oeis_a258157_R1_H1_R1
open OMA.S_oeis_a258157 Finset Filter
open scoped Topology

def H1 : Prop :=
  let half (i : ℕ) := (range 5).image (fun j => digit (i+j))
  let S := (range 10).powersetCard 5
  let f (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s then (1:ℝ) else 0) / n
  ∀ n, (∑ s ∈ S, f s n) =
    (∑ i ∈ range n, if 1 ≤ i ∧ (half i).card = 5 then (1:ℝ) else 0) / n

def H2 : Prop :=
  let half (i : ℕ) := (range 5).image (fun j => digit (i+j))
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    252*(3/2500) - ε ≤
      (∑ i ∈ range n, if 1 ≤ i ∧ (half i).card = 5 then (1:ℝ) else 0) / n

def H3 : Prop :=
  let half (i : ℕ) := (range 5).image (fun j => digit (i+j))
  let S := (range 10).powersetCard 5
  let f (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s then (1:ℝ) else 0) / n
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∑ s ∈ S, (f s n)^2) ≤ 252*(3/2500)^2 + ε

theorem total_mass : H1 := by
  intro n
  rw [← Finset.sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : 1 ≤ i
  · simp only [h,true_and,sum_ite_eq,mem_powersetCard,OMA.R_oeis_a258157_R1.half_sub]
  · simp [h]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a258157_R1.H1 := by
  intro mass lower upper s hs
  let half (i : ℕ) := (range 5).image (fun j => digit (i+j))
  let S := (range 10).powersetCard 5
  let f (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s then (1:ℝ) else 0) / n
  have hc : S.card = 252 := by
    unfold S
    rw [card_powersetCard,card_range]
    decide
  change Tendsto (f s) atTop (𝓝 (3/2500))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε^2/4 := by positivity
  filter_upwards [lower _ hp,upper _ hp] with n hl hu
  rw [← mass n] at hl
  change 252*(3/2500) - ε^2/4 ≤ ∑ t ∈ S, f t n at hl
  change (∑ t ∈ S, (f t n)^2) ≤ 252*(3/2500)^2 + ε^2/4 at hu
  have bound := single_le_sum (s := S) (f := fun t => (f t n - 3/2500)^2)
    (fun _ _ => sq_nonneg _) (show s ∈ S from hs)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    nsmul_eq_mul,hc] at bound
  norm_num at bound
  rw [Real.dist_eq]
  by_contra! bad
  have ht := pow_le_pow_left₀ he.le bad 2
  rw [sq_abs] at ht
  linarith only [ht,hl,hu,bound,hp]

end OMA.R_oeis_a258157_R1_H1_R1
