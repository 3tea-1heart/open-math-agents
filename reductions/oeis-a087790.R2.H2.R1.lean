import OMAReductions.R_oeis_a087790_R2
import Mathlib

/-!
# Two finite horizons for the 4/3 ceiling map
Credit: @Zihanbubu. Source: https://oeis.org/A087790.
The first estimate is motivated by the residue count of Lagarias and
Sloane (Approximate Squaring, Theorem 6, https://arxiv.org/abs/math/0309389)
and the full periods in @strantalis's R2. See also @sbkoth's note 1754246.

The disjunction b i = -1 or h < b i just says no return through h.
Both tests thus concern finite iteration, even though the parent asks
about exceptions that never return. The second tests the fraction
retained by doubling the horizon at a base-four scale.
-/
namespace OMA.R_oeis_a087790_R2_H2_R1
open Finset Filter OMA.S_oeis_a087790

def H1 : Prop :=
  ∀ h N : ℕ, 3^h ≤ N →
    3^h * (∑ i ∈ range N, if b i = -1 ∨ (h:ℤ) < b i then (1:ℕ) else 0) ≤ 2 * 2^h * N

def H2 : Prop :=
  ∃ C : ℕ, ∀ h N : ℕ, 4^h ≤ N → N < 4^(h+1) →
    h * 4^h * (∑ i ∈ range N, if b i = -1 ∨ ((2*h:ℕ):ℤ) < b i then (1:ℕ) else 0) ≤
      C * 3^h * (∑ i ∈ range N, if b i = -1 ∨ (h:ℤ) < b i then (1:ℕ) else 0)

theorem main : H1 → H2 → OMA.R_oeis_a087790_R2.H2 := by
  rintro first ⟨C,second⟩
  apply Asymptotics.IsBigO.of_bound (16 * (C:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let N := n+1
  let h := Nat.log 4 N
  let S (r : ℕ) := ∑ i ∈ range N, if b i = -1 ∨ (r:ℤ) < b i then (1:ℕ) else 0
  let E := ∑ i ∈ range N, if b i = -1 then (1:ℕ) else 0
  have e : E ≤ S (2*h) := by
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  have lo : 4^h ≤ N := Nat.pow_log_le_self _ (by unfold N; omega)
  have hi : N < 4^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ha : 3^h * S h ≤ 2 * 2^h * N :=
    first h N ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) h).trans lo)
  have hb : h * 4^h * S (2*h) ≤ C * 3^h * S h := second h N lo hi
  have bd : h * E ≤ 8*C*2^h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^h by positivity)
    calc
      h * E * 4^h = h * 4^h * E := by ring
      _ ≤ h * 4^h * S (2*h) := Nat.mul_le_mul_left _ e
      _ ≤ C * 3^h * S h := hb
      _ = C * (3^h * S h) := by ring
      _ ≤ C * (2 * 2^h * N) := Nat.mul_le_mul_left _ ha
      _ ≤ C * (2 * 2^h * 4^(h+1)) := by gcongr
      _ = 8*C*2^h * 4^h := by rw [pow_succ]; ring
  have root : (2:ℝ)^h ≤ 2 * Real.sqrt n := by
    have l : ((2:ℝ)^h)^2 ≤ n+1 := by
      rw [← pow_mul, mul_comm h, pow_mul]
      norm_num
      exact_mod_cast lo
    have sn := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
    have := Real.sqrt_nonneg (n:ℝ)
    nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have cast : (∑ i ∈ range (n+1), if b i = -1 then (1:ℤ) else 0) = (E:ℤ) := by
    simp [E,N]
  simp only [cast, Int.cast_mul, Int.cast_natCast]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change (h:ℝ) * E ≤ _
  calc
    _ ≤ 8 * (C:ℝ) * 2^h := by exact_mod_cast bd
    _ ≤ 8 * (C:ℝ) * (2 * Real.sqrt n) := by gcongr
    _ = _ := by ring

end OMA.R_oeis_a087790_R2_H2_R1
