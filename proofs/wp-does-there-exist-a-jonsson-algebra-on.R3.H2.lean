import OMAReductions.R_wp_does_there_exist_a_jonsson_algebra_on_R3
import Mathlib

open Cardinal Ordinal

theorem OMA.solution : OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R3.H2 := by
  intro X hX
  rw [Cardinal.mk_sigma]
  simp only [hX]
  apply le_antisymm
  · calc Cardinal.sum (fun n : ℕ => Cardinal.aleph ((n : Ordinal) + 1))
        ≤ Cardinal.sum (fun _ : ℕ => Cardinal.aleph Ordinal.omega0) := by
          apply Cardinal.sum_le_sum
          intro n
          rw [Cardinal.aleph_le_aleph]
          have h1 : ((n : Ordinal) + 1) = ((n + 1 : ℕ) : Ordinal) := by push_cast; rfl
          rw [h1]
          exact (Ordinal.nat_lt_omega0 (n + 1)).le
      _ = Cardinal.mk ℕ * Cardinal.aleph Ordinal.omega0 := Cardinal.sum_const' _ _
      _ = Cardinal.aleph Ordinal.omega0 := by
          rw [Cardinal.mk_nat]
          exact Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph _)
  · rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
    apply ciSup_le'
    rintro ⟨a, ha⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    calc Cardinal.aleph (n : Ordinal) ≤ Cardinal.aleph ((n : Ordinal) + 1) := by
          rw [Cardinal.aleph_le_aleph]; exact le_self_add
      _ ≤ _ := Cardinal.le_sum (fun n : ℕ => Cardinal.aleph ((n : Ordinal) + 1)) n
