import OMAReductions.R_oeis_a308584_R2
import Mathlib

-- Credit: @ordinarybob
/-!
# Sums of two squares of the form `4m + 1` as sums of two triangular numbers

For `x ^ 2 + y ^ 2 = 4 * m + 1`, `x` and `y` have opposite parity, so both `x + y` and `|x - y|`
are odd natural numbers `2 * a + 1` and `2 * b + 1`. Expanding
`(2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 = (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) = 8 * m + 2`
yields `a * (a + 1) / 2 + b * (b + 1) / 2 = m`.
-/

theorem OMA.solution : OMA.R_oeis_a308584_R2.H1 := by
  rintro m ⟨x, y, hxy⟩
  have hx2 : x ^ 2 % 2 = x % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [pow_two, Nat.mul_mod, hx]
  have hy2 : y ^ 2 % 2 = y % 2 := by
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [pow_two, Nat.mul_mod, hy]
  have hodd : (x + y) % 2 = 1 := by
    have hsq : (x ^ 2 + y ^ 2) % 2 = 1 := by omega
    omega
  let d : ℕ := if y ≤ x then x - y else y - x
  have hd_odd : d % 2 = 1 := by
    dsimp only [d]; split_ifs <;> omega
  let a : ℕ := (x + y) / 2
  let b : ℕ := d / 2
  have ha : 2 * a + 1 = x + y := by omega
  have hb : 2 * b + 1 = d := by omega
  have hid : (x + y) ^ 2 + d ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
    dsimp only [d]; split_ifs with h
    · zify [h]; ring
    · have hle : x ≤ y := by omega
      zify [hle]; ring
  have h8 : 4 * (a * (a + 1)) + 4 * (b * (b + 1)) = 8 * m := by
    nlinarith [ha, hb, hid, hxy]
  have ha2 : 2 ∣ a * (a + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
  have hb2 : 2 ∣ b * (b + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self b)
  have ha_div : 2 * (a * (a + 1) / 2) = a * (a + 1) := Nat.mul_div_cancel' ha2
  have hb_div : 2 * (b * (b + 1) / 2) = b * (b + 1) := Nat.mul_div_cancel' hb2
  refine ⟨a, b, ?_⟩
  omega
