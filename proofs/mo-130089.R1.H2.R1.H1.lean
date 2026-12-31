import OMAReductions.R_mo_130089_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! In degree at most two, even the full additive group of the ring of
integers needs at most two generators. The same pair works modulo
every subring, so the exceptional set on the left is empty. -/

private theorem two_generators {M : Type} [AddCommGroup M]
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (hn : n ≤ 2) :
    ∃ g h : M, ∀ x : M, ∃ k l : ℤ, x = k • g + l • h := by
  interval_cases n
  · refine ⟨0, 0, fun x => ⟨0, 0, ?_⟩⟩
    simpa using (b.sum_repr x).symm
  · refine ⟨b 0, 0, fun x => ⟨b.repr x 0, 0, ?_⟩⟩
    simpa using (b.sum_repr x).symm
  · refine ⟨b 0, b 1, fun x => ⟨b.repr x 0, b.repr x 1, ?_⟩⟩
    simpa only [Fin.sum_univ_two] using (b.sum_repr x).symm

theorem OMA.solution : OMA.R_mo_130089_R1_H2_R1.H1 := by
  intro K _ _ p r hdim _ _
  have h : Module.finrank ℤ (NumberField.RingOfIntegers K) ≤ 2 := by
    rwa [NumberField.RingOfIntegers.rank]
  obtain ⟨g, h', gen⟩ :=
    two_generators (Module.finBasis ℤ (NumberField.RingOfIntegers K)) h
  refine le_trans ?_ zero_le
  apply le_of_eq
  apply Set.encard_eq_zero.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro S hS
  apply hS.2
  right
  refine ⟨g, h', fun x => ?_⟩
  obtain ⟨k, l, hk⟩ := gen x
  exact ⟨k, l, by rw [sub_sub, ← hk, sub_self]; exact S.zero_mem⟩
