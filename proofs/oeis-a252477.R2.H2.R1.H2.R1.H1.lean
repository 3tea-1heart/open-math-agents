import OMAReductions.R_oeis_a252477_R2_H2_R1_H2_R1

-- Step oeis-a252477.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a252477.R2.H2.R1.H2.R1
-- Credit: @op200

namespace A252477Window

-- For each m from 301 to 600, search offsets 1 through 49 in the kernel.
-- Coprimality to 600! rules out every possible small divisor at once.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma offsets : ∀ i : Fin 300, ∃ d : Fin 49,
    Nat.Coprime ((301 + i.val) ^ 2 + (d.val + 1)) (Nat.factorial 600) := by
  decide +kernel

lemma earlyPrime (m : ℕ) (hl : 300 < m) (hu : m ≤ 600) :
    ∃ t : ℕ, m ^ 2 < t ∧ t < m * (m + 1) ∧ t.Prime := by
  obtain ⟨d, hd⟩ := offsets ⟨m - 301, by omega⟩
  change Nat.Coprime ((301 + (m - 301)) ^ 2 + (d.val + 1)) (Nat.factorial 600) at hd
  rw [show 301 + (m - 301) = m by omega] at hd
  let t := m ^ 2 + (d.val + 1)
  have hlo : m ^ 2 < t := by unfold t; omega
  have hhi : t < m * (m + 1) := by
    rw [Nat.mul_add, Nat.mul_one, ← pow_two]
    unfold t
    omega
  refine ⟨t, hlo, hhi, ?_⟩
  have ht : 1 < t := by nlinarith
  have hfac : 600 < t.minFac := (Nat.coprime_factorial_iff (ne_of_gt ht)).mp hd
  by_contra h
  have hsq : 601 ^ 2 ≤ t :=
    (Nat.pow_le_pow_left (show 601 ≤ t.minFac from hfac) 2).trans (Nat.minFac_sq_le_self (by omega) h)
  have hbound : m * (m + 1) ≤ 600 * 601 := Nat.mul_le_mul hu (Nat.succ_le_succ hu)
  omega

end A252477Window

theorem OMA.solution : OMA.R_oeis_a252477_R2_H2_R1_H2_R1.H1 := by
  intro m q hl hu _ hq _ _ hfirst
  obtain ⟨t, hlo, hhi, hp⟩ := A252477Window.earlyPrime m hl hu
  exact (hfirst t hlo (hhi.trans hq) hp).elim
