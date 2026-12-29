import OMAReductions.R_oeis_a371511_R1
import Mathlib

-- Step oeis-a371511.R1.H1: smallest admissible digit sum by cases on n mod 4, and every such prime has digit sum at least B and coprime to n-1
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a371511_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  intro B S
  have hB : 2*B = m*(m+1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have hpar : 2 ∣ m+1 → B % 2 = (m+1)/2 % 2 := fun ⟨k, hk⟩ => by
    have e : B = m*k := Nat.eq_of_mul_eq_mul_left two_pos (by rw [hB, hk, Nat.mul_left_comm])
    rw [e, Nat.mul_mod, show m % 2 = 1 by omega, one_mul, Nat.mod_mod]
    omega
  refine ⟨⟨⟨by split_ifs <;> omega, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩, fun s ⟨hs, hc⟩ => ?_⟩,
    fun p hp hd => ⟨?_, ?_⟩⟩
  · have h5 : p ∣ 2*B := hB ▸ (show p ∣ m+1 from h2).mul_left m
    have h3 := Nat.dvd_sub (h1.mul_left 2) h5
    rw [← Nat.mul_sub] at h3
    have h4 := h3.trans (Nat.mul_dvd_mul_left 2 (show _ ∣ 2 by split_ifs <;> simp))
    obtain rfl : p = 2 := le_antisymm (Nat.le_of_dvd two_pos ((hp.dvd_mul.1 h4).elim id id)) hp.two_le
    have := hpar h2
    split_ifs at h1 <;> omega
  · have h0 : s ≠ B := fun h => by
      have := Nat.le_of_dvd two_pos (hc.symm.dvd_of_dvd_mul_right ⟨m, by rw [h, hB, mul_comm]; rfl⟩)
      omega
    split_ifs with h
    · have : s ≠ B+1 := fun e => Nat.not_coprime_of_dvd_of_dvd one_lt_two
        (show 2 ∣ s by have := hpar (by omega); omega) (by omega) hc
      omega
    · omega
  · have h : Finset.range (m+1) ⊆ (Nat.digits (m+2) p).toFinset := fun d h =>
      List.mem_toFinset.2 (hd d (Finset.mem_range.1 h))
    have := Finset.sum_range_id_mul_two (m+1)
    rw [mul_comm (m+1), Nat.add_sub_cancel, ← hB] at this
    rw [Finset.sum_list_count]
    refine le_trans (by omega) ((Finset.sum_le_sum_of_subset h).trans (Finset.sum_le_sum fun x hx =>
      Nat.le_mul_of_pos_left x (List.count_pos_iff.2 (List.mem_toFinset.1 hx))))
  · refine (Nat.modEq_digits_sum (m+1) (m+2) ((Nat.add_mod_left _ 1).trans
      (Nat.mod_eq_of_lt (by omega))) p).gcd_eq.symm.trans (hp.coprime_iff_not_dvd.2 fun h => ?_)
    have := Nat.le_of_dvd (by omega) h
    have := hd 0 (by omega)
    rw [Nat.digits_of_lt _ p hp.ne_zero (by omega), List.mem_singleton] at this
    exact hp.ne_zero this.symm
