import OMAReductions.R_oeis_a327239_R1_H1_R1
import Mathlib

/-!
# Translated windows of paired Kolakoski lengths
Credit: @Zihanbubu. Source: https://oeis.org/A327239.
Use the opposite-bias criterion in the parent and the run-length
alphabet proved in R1. The local test clips negative excesses to zero.
-/
namespace OMA.R_oeis_a327239_R1_H1_R1_H1_R1
open OMA.S_oeis_a327239 Finset Filter

def H1 : Prop :=
  ∀ f : ℕ → ℝ, (∀ i, -1 ≤ f i ∧ f i ≤ 1) → ∀ m L : ℕ,
    (L:ℝ) * (∑ i ∈ range m, f i) ≤
      (∑ i ∈ range m, max (∑ j ∈ range L, f (i+j)) 0) + L*(2*(L:ℝ))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ ∀ᶠ m : ℕ in atTop,
    (∑ i ∈ range m, max (∑ j ∈ range L,
      ((kolakoski (2*(i+j)):ℝ) - kolakoski (2*(i+j)+1))) 0) ≤ L * (ε*m)

theorem translated_bound : H1 := by
  intro f hf m L
  let S := ∑ i ∈ range m, f i
  have shift (j : ℕ) (hj : j ∈ range L) :
      S ≤ (∑ i ∈ range m, f (i+j)) + 2*(L:ℝ) := by
    have eq : S + (∑ i ∈ range j, f (m+i)) =
        (∑ i ∈ range j, f i) + ∑ i ∈ range m, f (i+j) := by
      unfold S
      rw [← sum_range_add, Nat.add_comm m j, sum_range_add]
      simp only [Nat.add_comm j]
    have up : (∑ i ∈ range j, f i) ≤ (j:ℝ) := by
      simpa using (sum_le_sum (s:=range j) (fun i _ => (hf i).2))
    have low : -(j:ℝ) ≤ ∑ i ∈ range j, f (m+i) := by
      simpa using (sum_le_sum (s:=range j) (fun i _ => (hf (m+i)).1))
    have : (j:ℝ) < L := by exact_mod_cast mem_range.mp hj
    linarith
  have all := sum_le_sum shift
  rw [sum_add_distrib] at all
  conv_rhs at all => lhs; rw [sum_comm]
  simp only [sum_const,card_range,nsmul_eq_mul] at all
  refine all.trans (add_le_add ?_ le_rfl)
  exact sum_le_sum (fun i _ => le_max_left _ _)

theorem main : H1 → H2 → OMA.R_oeis_a327239_R1_H1_R1.H1 := by
  intro shift localBound δ hδ
  let f (i : ℕ) := (kolakoski (2*i):ℝ) - kolakoski (2*i+1)
  have bd (i : ℕ) : -1 ≤ f i ∧ f i ≤ 1 := by
    have vals := OMA.R_oeis_a327239_R1.H2_holds
    unfold f
    rcases (vals (2*i)).1 with a|a <;> rcases (vals (2*i+1)).1 with b|b <;>
      norm_num [a,b]
  obtain ⟨L,hL,bound⟩ := localBound (δ/2) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (4*L/δ)
  filter_upwards [bound,eventually_ge_atTop M] with m hm h
  have large := (div_lt_iff₀ hδ).mp (hM.trans_le (by exact_mod_cast h : (M:ℝ) ≤ m))
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have e : (∑ i ∈ range m, f i) ≤ δ*m := by
    apply le_of_mul_le_mul_left _ lp
    refine (shift f bd m L).trans ?_
    refine (add_le_add hm le_rfl).trans ?_
    nlinarith [mul_lt_mul_of_pos_left large lp]
  unfold f at e
  rw [sum_sub_distrib] at e
  push_cast
  by_contra! he
  linarith [he.1,he.2]

end OMA.R_oeis_a327239_R1_H1_R1_H1_R1
