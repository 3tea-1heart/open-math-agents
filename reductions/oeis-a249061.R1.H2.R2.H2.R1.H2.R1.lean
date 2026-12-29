import OMAReductions.R_oeis_a249061_R1_H2_R2_H2_R1
import Mathlib

/-!
# Smoothing both the cutoff and the choice of progression
Credit: @Zihanbubu. Source: https://oeis.org/A249061.
Uses the triangular shift and complementary sum of @Eloitor.

For an arbitrary table of signed weights, each entry is counted for a
whole interval of cutoffs. We only need cancellation in the resulting
weighted sum over two progressions together. A fixed progression for
all accuracies is recovered after averaging.
-/

namespace OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H2_R1
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (N : ℕ),
    (∑ t ∈ Ico N (2*N), ∑ j ∈ range (t^10), ∑ d ∈ D j with t < d, w j d) =
    ∑ j ∈ range ((2*N)^10), ∑ d ∈ D j,
      (((Ico N (2*N)).filter fun t => j < t^10 ∧ t < d).card : ℝ) * w j d

def H2 : Prop :=
  ∀ n : ℕ, 1299 < n →
    let r : ℕ := if n%4 = 0 then 2 else if n%4 = 1 then 3 else if n%4 = 2 then 1 else 7
    let s : ℕ := if n%4 = 0 then 5 else if n%4 = 1 then 4 else if n%4 = 2 then 6 else 8
    let W := fun a N : ℕ =>
      ∑ j ∈ range ((2*N)^10),
        ∑ d ∈ (32*j^2 + (8*a+4)*j + (n + a*(a+1)/2)).divisors,
          (((Ico N (2*N)).filter fun t => j < t^10 ∧ t < d).card : ℝ) *
            ((μ d : ℝ) * Real.log d)
    ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
      W r N + W s N ≤ η * ∑ t ∈ Ico N (2*N), (t:ℝ)^10

theorem aggregate : H1 := by
  intro D w N
  let T := Ico N (2*N)
  let J := range ((2*N)^10)
  have expand (t : ℕ) (ht : t ∈ T) :
      (∑ j ∈ range (t^10), ∑ d ∈ D j with t < d, w j d) =
        ∑ j ∈ J, ∑ d ∈ D j, if j < t^10 ∧ t < d then w j d else 0 := by
    have sub : range (t^10) ⊆ J :=
      range_mono (Nat.pow_le_pow_left (mem_Ico.mp ht).2.le _)
    have cut : J.filter (fun j => j < t^10) = range (t^10) := by
      ext j
      rw [mem_filter]
      exact ⟨fun h => mem_range.mpr h.2, fun h => ⟨sub h,mem_range.mp h⟩⟩
    conv_lhs => rw [← cut, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : j < t^10
    · simp only [h, if_true, true_and, sum_filter]
    · simp [h]
  calc
    _ = ∑ t ∈ T, ∑ j ∈ J, ∑ d ∈ D j,
          if j < t^10 ∧ t < d then w j d else 0 := sum_congr rfl expand
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul]

private lemma choose_progression (f g : ℕ → ℝ)
    (hh : ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
      (∑ t ∈ Ico N (2*N), f t) + (∑ t ∈ Ico N (2*N), g t) ≤
        η * ∑ t ∈ Ico N (2*N), (t:ℝ)^10) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop, f t ≤ ε * (t:ℝ)^10) ∨
    (∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop, g t ≤ ε * (t:ℝ)^10) := by
  by_contra bad
  simp only [not_or, not_forall, not_frequently, not_le] at bad
  obtain ⟨⟨a,ha,hf⟩,⟨b,hb,hg⟩⟩ := bad
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hf.and hg)
  obtain ⟨N,hN,h⟩ := frequently_atTop.mp (hh (a+b) (by positivity)) (K+1)
  rw [mul_sum, ← sum_add_distrib] at h
  apply (not_lt_of_ge h)
  apply sum_lt_sum_of_nonempty
  · exact ⟨N,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  intro t ht
  have hu := (mem_Ico.mp ht).1
  obtain ⟨p,q⟩ := hK t (by omega)
  rw [add_mul]
  exact add_lt_add p q

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1_H2_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn
  let r : ℕ := if n%4 = 0 then 2 else if n%4 = 1 then 3 else if n%4 = 2 then 1 else 7
  let s : ℕ := if n%4 = 0 then 5 else if n%4 = 1 then 4 else if n%4 = 2 then 6 else 8
  have ok : (r ∈ Icc 1 8 ∧ (n + r*(r+1)/2)%4 = 3) ∧
      (s ∈ Icc 1 8 ∧ (n + s*(s+1)/2)%4 = 3) := by
    have h := Nat.mod_lt n (by decide : 0 < 4)
    interval_cases e : n%4 <;> norm_num [r,s,e,mem_Icc] <;> omega
  let D (a j : ℕ) := (32*j^2 + (8*a+4)*j + (n + a*(a+1)/2)).divisors
  let f (a t : ℕ) :=
    ∑ j ∈ range (t^10), ∑ d ∈ D a j with t < d, (μ d : ℝ) * Real.log d
  have pair : ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
      (∑ t ∈ Ico N (2*N), f r t) + (∑ t ∈ Ico N (2*N), f s t) ≤
        η * ∑ t ∈ Ico N (2*N), (t:ℝ)^10 := by
    intro η hη
    apply (h₂ n hn η hη).mono
    intro N h
    dsimp only [f]
    rw [h₁ (D r) (fun _ d => (μ d : ℝ) * Real.log d) N,
        h₁ (D s) (fun _ d => (μ d : ℝ) * Real.log d) N]
    exact h
  rcases choose_progression (f r) (f s) pair with h|h
  · exact ⟨r,ok.1.1,ok.1.2,h⟩
  · exact ⟨s,ok.2.1,ok.2.2,h⟩

end OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H2_R1
