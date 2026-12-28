import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R3_H2_R1.H1 := by
  intro R _ _ _ _ d hfin hdim x _ N
  have : Finite R := hfin
  have hzero : ringKrullDim R = 0 := ringKrullDim_eq_zero_of_isField (Finite.isField_of_domain R)
  have hd : d = 0 := by
    have h0 : (d : WithBot ℕ∞) = 0 := hdim.symm.trans hzero
    exact_mod_cast h0
  subst hd
  refine ⟨N, le_rfl, ?_⟩
  have hrange : Set.range (fun i : Fin 0 => x i ^ (N + 1)) = ∅ := Set.range_eq_empty _
  rw [hrange, Ideal.span_empty, Finset.univ_eq_empty, Finset.prod_empty, one_pow, Submodule.mem_bot]
  exact one_ne_zero
