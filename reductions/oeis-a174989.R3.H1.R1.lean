import OMAReductions.R_oeis_a174989_R3
import Mathlib

-- Reduction oeis-a174989.R3.H1.R1
-- Credit: @TheBeems
-- Separate a scalar density model from the sequence-specific discrepancy.
-- The index zero is harmless: its Moebius coefficient vanishes.
namespace OMA.R_oeis_a174989_R3_H1_R1
open Finset Filter ArithmeticFunction OMA.S_oeis_a174989

private theorem collect (k N : ℕ) (w M F : ArithmeticFunction ℝ)
    (cut : ∀ d, M d = if d ≤ k then w d else 0) :
    (∑ n ∈ Icc 1 N, (M * F) (a174989 n)) =
      ∑ d ∈ range (k+1), w d * ∑ n ∈ Icc 1 N,
        ∑ z ∈ (a174989 n).divisorsAntidiagonal, if z.1 = d then F z.2 else 0 := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro n _
  rw [ArithmeticFunction.mul_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro z _
  rw [cut]
  by_cases hz : z.1 ≤ k
  · simp [mul_ite, hz, Nat.lt_succ_iff]
  · simp [mul_ite, hz, Nat.lt_succ_iff]

def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let N := k ^ 32
    let w := (moebius : ArithmeticFunction ℝ)
    let B := fun d : ℕ =>
      ((∑ n ∈ Icc 1 N, Real.log (a174989 n)) -
        (N : ℝ) * (Real.log d + ∑ r ∈ Icc 1 k, vonMangoldt r / (r : ℝ))) / (d : ℝ)
    19 / 20 * (N : ℝ) ≤ ∑ d ∈ range (k+1), w d * B d

def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let N := k ^ 32
    let w := (moebius : ArithmeticFunction ℝ)
    let B := fun d : ℕ =>
      ((∑ n ∈ Icc 1 N, Real.log (a174989 n)) -
        (N : ℝ) * (Real.log d + ∑ r ∈ Icc 1 k, vonMangoldt r / (r : ℝ))) / (d : ℝ)
    let L : ArithmeticFunction ℝ := ⟨fun d => if d ≤ k then vonMangoldt d else 0, by simp⟩
    let F := ArithmeticFunction.log - L * (zeta : ArithmeticFunction ℝ)
    let C := fun d : ℕ => ∑ n ∈ Icc 1 N,
      ∑ z ∈ (a174989 n).divisorsAntidiagonal, if z.1 = d then F z.2 else 0
    (∑ d ∈ range (k+1), |w d * (B d - C d)|) ≤ (N : ℝ) / 20

theorem main : H1 → H2 → OMA.R_oeis_a174989_R3.H1 := by
  intro model err
  unfold H1 at model
  unfold H2 at err
  unfold OMA.R_oeis_a174989_R3.H1
  filter_upwards [model, err] with k hm he
  let N := k ^ 32
  let w := (moebius : ArithmeticFunction ℝ)
  let B := fun d : ℕ =>
    ((∑ n ∈ Icc 1 N, Real.log (a174989 n)) -
      (N : ℝ) * (Real.log d + ∑ r ∈ Icc 1 k, vonMangoldt r / (r : ℝ))) / (d : ℝ)
  let L : ArithmeticFunction ℝ := ⟨fun d => if d ≤ k then vonMangoldt d else 0, by simp⟩
  let F := ArithmeticFunction.log - L * (zeta : ArithmeticFunction ℝ)
  let C := fun d : ℕ => ∑ n ∈ Icc 1 N,
    ∑ z ∈ (a174989 n).divisorsAntidiagonal, if z.1 = d then F z.2 else 0
  let M : ArithmeticFunction ℝ := ⟨fun d => if d ≤ k then w d else 0, by simp⟩
  change 19 / 20 * (N : ℝ) ≤ ∑ d ∈ range (k+1), w d * B d at hm
  change (∑ d ∈ range (k+1), |w d * (B d - C d)|) ≤ (N : ℝ) / 20 at he
  change 9 / 10 * (N : ℝ) ≤ ∑ n ∈ Icc 1 N,
    (M * ArithmeticFunction.log - M * L * (zeta : ArithmeticFunction ℝ)) (a174989 n)
  have fact : M * ArithmeticFunction.log - M * L * (zeta : ArithmeticFunction ℝ) =
      M * F := by unfold F; rw [mul_sub, mul_assoc]
  rw [fact, collect k N w M F (fun _ => rfl)]
  change 9 / 10 * (N : ℝ) ≤ ∑ d ∈ range (k+1), w d * C d
  have loss : (∑ d ∈ range (k+1), w d * B d) - (∑ d ∈ range (k+1), w d * C d)
      ≤ (N : ℝ) / 20 := by
    rw [← sum_sub_distrib]
    refine le_trans (sum_le_sum ?_) he
    intro d _
    rw [← mul_sub]
    exact le_abs_self _
  linarith only [loss, hm]

end OMA.R_oeis_a174989_R3_H1_R1
