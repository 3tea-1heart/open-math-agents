import OMAStatements.S_mo_363652

-- induct on cardinal rank, which gives finiteness and the bound together
open OMA.S_mo_363652 CategoryTheory Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_363652.main := by
  intro C _ _ _ _ _ _ k _ H _ P p X x
  have q n X (h : Cells P n X) : Module.rank k (H.obj X) ≤ n := by
    induction n generalizing X with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero (H.map_isZero h)
      simp
    | succ n i =>
      have ⟨A, B, f, g, h, t, a, b⟩ := h
      have ⟨_, l⟩ := p A a
      have e := (H.map_distinguished_exact _ (rot_of_distTriang _ t)).moduleCat_range_eq_ker
      rw [← LinearMap.rank_range_add_rank_ker (H.map h).hom, add_comm, Nat.cast_succ]
      exact add_le_add ((e ▸ rank_range_le (H.map g).hom).trans (i B b)) ((Submodule.rank_le _).trans (by rw [← Module.finrank_eq_rank]; exact_mod_cast l))
  have ⟨n, h⟩ : ∃ n, Cells P n X := by simpa [numcells, iInf_lt_iff] using x
  exact ⟨Module.rank_lt_aleph0_iff.1 ((q n X h).trans_lt Cardinal.natCast_lt_aleph0), le_iInf₂ fun m h => by exact_mod_cast Module.finrank_le_of_rank_le (q m X h)⟩
