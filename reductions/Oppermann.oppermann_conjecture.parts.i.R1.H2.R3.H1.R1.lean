import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3_H1_R1

open Finset ArithmeticFunction

/-- An interval of length x is controlled by the number of large prime-power carries. -/
def H1 : Prop := by
  classical
  exact ∀ x a : ℕ, 1000 ≤ x →
    (∑ d ∈ Icc 1 x, ∑ n ∈ Ioc a (a + x) with d ∣ n, vonMangoldt d) ≤
      (x : ℝ) * (Real.log x - 15 / 16) +
        ((Ioc (x / 128) x).filter fun d => IsPrimePow d ∧ d ≤ a % d + x % d).card * Real.log x

/-- Only count carries for prime powers comparable to x. In this range the quotient x / d is
bounded by 127, and each modulus contributes at most once. The factorial term and the total
contribution of smaller moduli have already been bounded in H1. -/
def H2 : Prop := by
  classical
  exact ∀ x : ℕ, 1000 ≤ x →
    ((Ioc (x / 128) x).filter
      fun d => IsPrimePow d ∧ d ≤ ((x + 1) * x) % d + x % d).card * Real.log x ≤
      (11 / 16) * (x : ℝ)

theorem main : H1 → H2 →
    OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3.H1 := by
  intro h1 h2 x hx
  have hw : Ioo ((x + 1) * x) ((x + 1) ^ 2) =
      Ioc ((x + 1) * x) ((x + 1) * x + x) := by
    have he : (x + 1) ^ 2 = (x + 1) * x + x + 1 := by ring
    ext n
    rw [he, mem_Ioo, mem_Ioc]
    omega
  change (∑ d ∈ Icc 1 x, ∑ n ∈ Ioo ((x + 1) * x) ((x + 1) ^ 2) with d ∣ n,
    vonMangoldt d) ≤ ((Ioo ((x + 1) * x) ((x + 1) ^ 2)).card : ℝ) * (Real.log x - 1 / 4)
  rw [hw, Nat.card_Ioc, Nat.add_sub_cancel_left]
  linarith [h1 x ((x + 1) * x) hx, h2 x hx]

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3_H1_R1
