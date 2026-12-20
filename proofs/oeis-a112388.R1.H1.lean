import OMAReductions.R_oeis_a112388_R1
import Mathlib
-- Credit: @LordMike

set_option maxHeartbeats 4000000 in
theorem T : ∀ c < 41, ∀ i < 250, 250 * c + i ≤ 168 ∨ ∀ d < 10,
    d ∈ Nat.digits 10 (2 ^ (250 * c + i) % 10 ^ 120) := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a112388_R1.H1 := fun n h1 h2 d hd => by
  have t := T (n / 250) (by omega) (n % 250) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (t.resolve_left (by omega) d hd)
  have a := (Nat.lt_digits_length_iff (by norm_num) _).1 hi
  have l := (Nat.lt_digits_length_iff (by norm_num) _).2 (a.trans (Nat.mod_le _ _))
  have j := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (a.trans_lt (Nat.mod_lt _ (by norm_num)))
  have e : 10 ^ 120 = 10 ^ i * 10 ^ (120 - i) := by rw [← pow_add, Nat.add_sub_cancel' j.le]
  have := List.getElem_mem l
  rwa [← List.getD_eq_getElem _ 0 l, Nat.getD_digits _ _ (by norm_num),
    ← Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : 120 - i ≠ 0)),
    ← Nat.mod_mul_right_div_self, ← e, ← Nat.getD_digits _ _ (by norm_num),
    List.getD_eq_getElem _ 0 hi] at this
