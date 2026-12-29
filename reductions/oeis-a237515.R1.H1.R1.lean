import OMAReductions.R_oeis_a237515_R1
import Mathlib

/-!
# A dyadic spacing test for the strict-partition reciprocal sum
Credit: @Zihanbubu. Source: https://oeis.org/A237515, Zhi-Wei Sun's question.
We use the rational enclosures of @sturdy4days from R1.

At scale N keep just the explicitly truncated rational sum, and look
at its first N+1 doublings modulo one. It suffices to separate all
pairs by more than 2^(-N) at arbitrarily large scales. This is a
finite spacing problem at each scale with no candidate denominator
as input. No distribution law or transcendence result is assumed.
-/

namespace OMA.R_oeis_a237515_R1_H1_R1

open Finset OMA.S_oeis_a237515

def H1 : Prop :=
  ∀ r : ℚ, ∃ i j : ℕ, i < j ∧ ∃ z : ℤ, ((2 : ℚ)^j - 2^i)*r = z

def H2 : Prop :=
  ∀ K : ℕ, ∃ N ≥ K,
    let k := 3*N + 8
    let a := ∑ i ∈ range (k*(k+1)/2+k), (1 : ℚ) / (q (i+1) : ℚ)
    ∀ i j : ℕ, i < j → j ≤ N → ∀ z : ℤ,
      1 / (2 : ℚ)^N < |(2^j - 2^i)*a - z|

theorem main : H1 → H2 → OMA.R_oeis_a237515_R1.H1 := by
  intro repeatPair space r
  obtain ⟨i, j, hij, z, hz⟩ := repeatPair r
  obtain ⟨N, hj, hN⟩ := space j
  let k := 3*N + 8
  let a := ∑ i ∈ range (k*(k+1)/2+k), (1 : ℚ) / (q (i+1) : ℚ)
  let d := (2 : ℚ)^j - 2^i
  have hd : 0 ≤ d := sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) hij.le)
  have hD : d ≤ 2^N := le_trans (sub_le_self _ (by positivity))
    (pow_le_pow_right₀ (by norm_num) hj)
  have aux : ∀ n : ℕ, 6*(n : ℚ)+22 ≤ 2^(n+8) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n+1+8 = (n+8)+1 by omega, pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) n]
  have he : 2*(k : ℚ)+6 ≤ 2^(N+8) := by
    unfold k
    push_cast
    linarith [aux N]
  have hrad : d*((2*(k : ℚ)+6)/2^k) ≤ 1/2^N := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (2^N * 2^(N+8) : ℚ)*2^N :=
        mul_le_mul_of_nonneg_right (mul_le_mul hD he (by positivity) (by positivity)) (by positivity)
      _ = 2^k := by rw [← pow_add, ← pow_add, show N+(N+8)+N = k by unfold k; omega]
  refine ⟨k, ?_⟩
  change r < a ∨ a + (2*(k : ℚ)+6)/2^k < r
  by_contra! hh
  have hsep : 1 / (2 : ℚ)^N < |d*a - z| := hN i j hij hj z
  change d*r = z at hz
  rw [← hz, abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hh.1 hd))] at hsep
  linarith only [hsep, hrad, mul_le_mul_of_nonneg_left hh.2 hd]

end OMA.R_oeis_a237515_R1_H1_R1
