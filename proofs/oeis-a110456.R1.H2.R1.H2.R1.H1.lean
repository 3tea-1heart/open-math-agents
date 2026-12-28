import OMAReductions.R_oeis_a110456_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Append the final entry x to a shorter list. It occupies at most x decimal
places, and is strictly smaller than the place multiplier, even when x is zero.
-/

open OMA.S_oeis_a110456

theorem OMA.solution : OMA.R_oeis_a110456_R1_H2_R1_H2_R1.H1 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp [concat]
  | append_singleton l x ih =>
    let d := (Nat.digits 10 x).length
    have hx : x < 10 ^ d := Nat.lt_base_pow_length_digits (by decide)
    have hd : d ≤ x := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr
      (x.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))
    rw [List.sum_append, List.sum_singleton, pow_add]
    unfold concat
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    calc
      concat l * 10 ^ d + x < concat l * 10 ^ d + 10 ^ d := Nat.add_lt_add_left hx _
      _ = (concat l + 1) * 10 ^ d := (Nat.succ_mul _ _).symm
      _ ≤ 10 ^ l.sum * 10 ^ x := Nat.mul_le_mul ih (Nat.pow_le_pow_right (by decide) hd)
