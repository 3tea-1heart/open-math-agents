import OMAStatements.S_mo_257848

-- Every step of the restricted graph is an equality, so its generated equivalence is contained in equality.
open OMA.S_mo_257848
theorem OMA.solution : type_of% @OMA.S_mo_257848.main :=
  ⟨fun _ _ _ => ⟨Relation.EqvGen.is_equivalence _, Relation.EqvGen.mono fun _ _ h => h.2.2⟩, ⟨.trans _ 2 _ (.rel _ _ ⟨⟩) (.symm _ _ (.rel _ _ ⟨⟩)), fun h => absurd (eq_equivalence.eqvGen_iff.1 (h.mono fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [relOver, exDomY, exRel])) (by decide)⟩, fun k _ => by
    refine ⟨?_, ?_, MvPolynomial.algHom_ext fun i => ?_, fun i => ?_⟩ <;> (try fin_cases i) <;> simp [chart1, chart2, ZtoX1, ZtoX2] <;> ring⟩
