import OMAStatements.S_mo_490690

noncomputable section

open OMA.S_mo_490690 MvPolynomial

private def D (f) :=
  ∑ i, ∑ j, (piMat i j * pderiv i f) • pderiv (R := ℂ) j

private lemma hD (f g) : heisenbergBracket f g = D f g := by
  simp [D, heisenbergBracket, Fin.sum_univ_four]

private lemma skew (f g) : D f g = -D g f := by
  simp [D, Fin.sum_univ_four, piMat]
  ring

private lemma hX (a g) : D (X a) g = ∑ j, piMat a j * pderiv j g := by
  simp [← hD, heisenbergBracket, Pi.single_apply]

private def J (f g h) := D f (D g h) + D g (D h f) + D h (D f g)

private lemma step (f g h) (H : ∀ n, J (X n) f g = 0) : J f g h = 0 := by
  have key (h) : J f g h = (⁅D f, D g⁆ - D (D f g)) h := by
    simp [J, skew h, Derivation.commutator_apply]
    ring
  rw [key]
  exact derivation_eq_zero_of_forall_mem_vars fun n _ => by
    rw [← key, ← H n]
    unfold J
    ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_490690.main := by
  simp only [hD]
  refine ⟨skew, fun f g h => by simp; ring,
    fun f g h => step _ _ _ fun n => step _ _ _ fun m => step _ _ _ fun k => ?_, ?_⟩
  fin_cases k <;> fin_cases m <;> fin_cases n
  all_goals simp [J, hX, Fin.sum_univ_four, piMat, two_mul] <;> ring

end
