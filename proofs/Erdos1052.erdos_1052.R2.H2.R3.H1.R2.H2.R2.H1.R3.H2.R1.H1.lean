import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3_H2_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R3.H3.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R3.H3.R4
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3_H2_R1.H1 := by
  intro a c S ha hc hS u heq
  have hodd : ∀ s ∈ S, Odd s := fun s hs => (hS s hs).1.odd_of_ne_two
    (by rintro rfl; exact (hS 2 hs).2 ((dvd_pow_self 2 ha.ne').mul_right c))
  have h : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    rw [show 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = u * ∏ s ∈ S, (1 + s) by rw [heq]; ring,
      ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun s hs => by
      obtain ⟨k, hk⟩ := hodd s hs
      exact ⟨k + 1, by omega⟩).mul_left u
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (Nat.Coprime.dvd_of_dvd_mul_right
    ((Nat.coprime_two_left.2 (hc.mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      hodd))).pow_left _) h)
