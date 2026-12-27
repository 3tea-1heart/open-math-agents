import OMAReductions.R_oeis_a358268_R2
import Mathlib

/-!
# Two fourth-moment tests for the binary weight of powers
Credit: @Zihanbubu. Source: https://oeis.org/A358268.
We continue @pRizz's odd-base reduction. See also @theopavlove's
fixed-base discussion on the R2.H2 board (note 2642746).
Split the little-endian digits of k^m after the first m digits.
The two inputs bound aggregate discrepancies for the low and high
blocks separately. The centering uses real logarithms to avoid rounding.
An exact weight hit forces a spike of order m^4 in their combined cost.
-/

namespace OMA.R_oeis_a358268_R2_H2_R1

open Finset Filter OMA.S_oeis_a358268

def H1 : Prop :=
  ∀ k : ℕ, Odd k → (∀ e : ℕ, k+1 ≠ 2^e) →
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ∑ m ∈ Icc 1 N, (
        (2 * (((Nat.digits 2 (k^m)).take m).sum : ℝ) - m) * Real.log 2)^4 ≤ C * (N:ℝ)^3

def H2 : Prop :=
  ∀ k : ℕ, Odd k → (∀ e : ℕ, k+1 ≠ 2^e) →
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ∑ m ∈ Icc 1 N, (
        (2 * (((Nat.digits 2 (k^m)).drop m).sum : ℝ) + m) * Real.log 2
        - (m:ℝ) * Real.log k)^4 ≤ C * (N:ℝ)^3

private theorem spike (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 6*(x+y)^2+(x-y)^2 by positivity)
  linarith only [h]

theorem main : H1 → H2 → OMA.R_oeis_a358268_R2.H2 := by
  intro ha hb k ho he
  obtain ⟨A,hA⟩ := ha k ho he
  obtain ⟨B,hB⟩ := hb k ho he
  let D : ℝ := 2 * (binWeight k : ℝ) * Real.log 2 - Real.log k
  have hk : 0 < k := by obtain ⟨j,hj⟩ := ho; omega
  have hd : D ≠ 0 := by
    intro h
    have hlog : Real.log ((2:ℝ)^(2*binWeight k)) = Real.log (k:ℝ) := by
      rw [Real.log_pow]
      push_cast
      exact sub_eq_zero.mp h
    have hp := Real.log_injOn_pos (show 0 < (2:ℝ)^(2*binWeight k) by positivity)
      (show 0 < (k:ℝ) by positivity) hlog
    have eq : 2^(2*binWeight k) = k := by exact_mod_cast hp
    cases hz : 2*binWeight k with
    | zero =>
      rw [hz, pow_zero] at eq
      exact he 1 (by omega)
    | succ r =>
      rw [hz, pow_succ] at eq
      obtain ⟨j,hj⟩ := ho
      omega
  have hp : 0 < D^4 := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (8*(A+B) / D^4)
  filter_upwards [eventually_ge_atTop (M+1)] with n hn
  intro hit
  have hn' : 0 < n := by omega
  let X (m : ℕ) := let ds := Nat.digits 2 (k^m); (2 * ((ds.take m).sum : ℝ) - m) * Real.log 2
  let Y (m : ℕ) := let ds := Nat.digits 2 (k^m); (2 * ((ds.drop m).sum : ℝ) + m) * Real.log 2 - (m : ℝ) * Real.log k
  have hmem : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn',le_rfl⟩
  have hx : X n ^ 4 ≤ A * (n:ℝ)^3 :=
    (single_le_sum (f := fun m => X m ^ 4) (fun _ _ => by positivity) hmem).trans (hA n hn')
  have hy : Y n ^ 4 ≤ B * (n:ℝ)^3 :=
    (single_le_sum (f := fun m => Y m ^ 4) (fun _ _ => by positivity) hmem).trans (hB n hn')
  have split : (((Nat.digits 2 (k^n)).take n).sum : ℝ) +
      (((Nat.digits 2 (k^n)).drop n).sum : ℝ) = (n:ℝ) * binWeight k := by
    norm_cast
    rw [← List.sum_append, List.take_append_drop, ← hit]
    rfl
  have sum : X n + Y n = (n:ℝ)*D := by
    dsimp [X,Y,D]
    linear_combination 2 * Real.log 2 * split
  have hlow := mul_lt_mul_of_pos_right
    ((div_lt_iff₀ hp).mp (hM.trans (show (M:ℝ) < n by exact_mod_cast (show M < n by omega))))
    (show 0 < (n:ℝ)^3 by positivity)
  have hu := spike (X n) (Y n)
  rw [sum, mul_pow] at hu
  linarith only [hx,hy,hlow,hu]

end OMA.R_oeis_a358268_R2_H2_R1
