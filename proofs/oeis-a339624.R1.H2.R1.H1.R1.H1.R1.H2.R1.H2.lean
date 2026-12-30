import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A339624
-- Credit: @PythonProgrammer77
open OMA.S_oeis_a339624

-- Valid for all positive multiples of ten and positive exponents.
private theorem unit_obstruction {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : 10 ∣ n) : ¬ Pal (n ^ k) := by
  have hnz : n ^ k ≠ 0 := pow_ne_zero _ hn.ne'
  have hd : n ^ k % 10 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow h hk.ne')
  intro hp
  have hz := Nat.getLast_digit_ne_zero 10 hnz
  apply hz
  have he := congrArg List.head? (show (Nat.digits 10 (n ^ k)).reverse = _ from hp)
  rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil
    (Nat.digits_ne_nil_iff_ne_zero.mpr hnz)] at he
  apply Option.some.inj
  rw [he, Nat.digits_eq_cons_digits_div (by decide) hnz, hd]
  rfl

private theorem band_obstruction {n k : ℕ} (lo : 40 < n) (hi : n ≤ 60)
    (h : 10 ∣ n ∨ 300 < n) (hk : 0 < k) : ¬ Pal (n ^ k) :=
  unit_obstruction (by omega) hk (by omega)

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n k h lo hi hk
  exact band_obstruction lo hi (.inr h) (by omega)
