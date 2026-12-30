import OMAStatements.S_mo_458806_c2

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open OMA.S_mo_458806_c2

private lemma exists_residue (z : ℤ) (p : Nat.Primes) :
    ∃ k : Fin p, z ∈ coset p k := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.mpr p.property.pos
  have hr := Int.emod_nonneg z hp.ne'
  refine ⟨⟨(z % p).toNat, (Int.toNat_lt hr).mpr (Int.emod_lt_of_pos z hp)⟩, z / p, ?_⟩
  rw [Fin.val_mk, Int.toNat_of_nonneg hr, Int.mul_ediv_add_emod]

private lemma ae_hit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : (p : Nat.Primes) → Ω → Fin p} (hm : ∀ p, Measurable (X p))
    (hu : ∀ (p : Nat.Primes) (k : Fin p), μ {ω | X p ω = k} = 1 / (p : ℝ≥0∞))
    (hi : iIndepFun X μ) (k : (p : Nat.Primes) → Fin p) :
    ∀ᵐ ω ∂μ, ∃ p, X p ω = k p := by
  let A := fun p : Nat.Primes => X p ⁻¹' {k p}
  have hA : ∀ p, MeasurableSet (A p) := fun p => hm p (measurableSet_singleton _)
  have hI : iIndepSet A μ := by
    refine (iIndepSet_iff_meas_biInter hA).2 fun s => ?_
    exact hi.measure_inter_preimage_eq_mul s (sets := fun p => {k p})
      (fun _ _ => measurableSet_singleton _)
  have hμ : ∀ p, μ (A p) = 1 / (p : ℝ≥0∞) := fun p => hu p (k p)
  have hsum : ∑' p, μ (A p) = ∞ := by
    by_contra h
    apply Nat.Primes.not_summable_one_div
    simpa only [hμ, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
      using ENNReal.summable_toReal h
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Nat.Primes) := nonempty_equiv_of_countable
  have hm' : ∀ i, MeasurableSet ((A ∘ e) i) := fun i => hA (e i)
  have hfull : limsup (A ∘ e) atTop ∈ ae μ := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm')).2
    exact measure_limsup_eq_one hm' (hI.precomp e.injective)
      ((e.tsum_eq (fun p => μ (A p))).trans hsum)
  filter_upwards [hfull] with ω hω
  obtain ⟨i, hiω⟩ := (mem_limsup_iff_frequently_mem.mp hω).exists
  exact ⟨e i, hiω⟩

theorem OMA.solution : type_of% @OMA.S_mo_458806_c2.main := by
  intro Ω _ μ _ X hm hu hi
  have hcover : ∀ᵐ ω ∂μ, ∀ z : ℤ, z ∈ ⋃ p : Nat.Primes, coset p (X p ω) := by
    refine ae_all_iff.2 fun z => ?_
    choose k hk using exists_residue z
    filter_upwards [ae_hit hm hu hi k] with ω hω
    obtain ⟨p, hp⟩ := hω
    exact Set.mem_iUnion.mpr ⟨p, by rw [hp]; exact hk p⟩
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hcover] with ω hω
  simp [missed, Set.eq_univ_of_forall hω]
