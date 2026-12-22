import OMAReductions.R_mo_296279_R1_H2_R1

open MvPolynomial

theorem OMA.solution : OMA.R_mo_296279_R1_H2_R1.H1 := by
  intro k _ f a hcompat
  have hiter : ∀ i : ℕ, (⇑f)^[i] (a i) = a 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply, hcompat i, ih]
  refine ⟨hiter, ?_⟩
  rintro ⟨i, c, hc⟩
  refine ⟨c, ?_⟩
  rw [← hiter i, ← hc]
  have hfix : f (C c) = C c := by
    simpa only [MvPolynomial.algebraMap_eq] using f.commutes c
  exact (Function.iterate_fixed hfix i).symm
