import OMAStatements.S_mo_481271

open OMA.S_mo_481271

theorem OMA.solution : type_of% @OMA.S_mo_481271.main := by
  intro l p hl hp hne
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩, fun K _ _ => mulLeft_bijective₀ _
    (CharP.cast_ne_zero_of_ne_of_prime K hl.out hne.symm)⟩
  · -- p is a unit in Z_l but not in Z_p
    exact PadicInt.prime_p.not_isUnit (by
      simpa using (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
        ((Nat.coprime_primes hl.out hp.out).2 hne))).map f)
  · -- Q_l has at least continuum many elements, Q is countable
    have := f.injective.countable
    exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[l]).not_gt
      (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)
