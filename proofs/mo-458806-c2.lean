import OMAStatements.S_mo_458806_c2

namespace OMA.P_mo_458806_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_458806_c2
open scoped ENNReal

lemma exists_residue (p : Nat.Primes) (n : ℤ) : ∃ k : Fin p, n ∈ coset p k := by
  have hp : (0 : ℤ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have h0 := Int.emod_nonneg n hp.ne'
  have h1 := Int.emod_lt_of_pos n hp
  refine ⟨⟨(n % ((p : ℕ) : ℤ)).toNat, by omega⟩, n / ((p : ℕ) : ℤ), ?_⟩
  have h2 := Int.mul_ediv_add_emod n ((p : ℕ) : ℤ)
  simp only [Int.toNat_of_nonneg h0]
  exact h2.symm

lemma exists_small (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset Nat.Primes, ∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ)) < ε := by
  have hns : ¬ Summable (fun p : Nat.Primes => 1 / ((p : ℕ) : ℝ)) :=
    Nat.Primes.not_summable_one_div
  have hex : ∃ s : Finset Nat.Primes, -Real.log ε < ∑ p ∈ s, 1 / ((p : ℕ) : ℝ) := by
    by_contra hcon
    push Not at hcon
    exact hns (summable_of_sum_le (fun p => by positivity) hcon)
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, ?_⟩
  calc ∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ)) ≤ ∏ p ∈ s, Real.exp (-(1 / ((p : ℕ) : ℝ))) := by
        refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
        · have : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_le
          rw [sub_nonneg, div_le_one (by linarith)]
          exact this
        · have := Real.add_one_le_exp (-(1 / ((p : ℕ) : ℝ)))
          linarith
    _ = Real.exp (-∑ p ∈ s, 1 / ((p : ℕ) : ℝ)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < ε := by
        rw [← Real.lt_log_iff_exp_lt hε]
        linarith

lemma missed_null {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (p : Nat.Primes) → Ω → Fin p) (hm : ∀ p, Measurable (X p))
    (hu : ∀ (p : Nat.Primes) (k : Fin p), μ {ω | X p ω = k} = 1 / (p : ℝ≥0∞))
    (hi : iIndepFun X μ) (n : ℤ) :
    μ {ω | ∀ p : Nat.Primes, n ∉ coset p (X p ω)} = 0 := by
  choose k hk using fun p => exists_residue p n
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨s, hs⟩ := exists_small ε (by exact_mod_cast hε)
  have h1 : μ (⋂ p ∈ s, X p ⁻¹' {k p}ᶜ) = ∏ p ∈ s, μ (X p ⁻¹' {k p}ᶜ) :=
    hi.measure_inter_preimage_eq_mul s (fun p _ => (measurableSet_singleton _).compl)
  have h2 : ∀ p : Nat.Primes, μ (X p ⁻¹' {k p}ᶜ) = ENNReal.ofReal (1 - 1 / ((p : ℕ) : ℝ)) := by
    intro p
    have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have h3 : μ (X p ⁻¹' {k p}) = 1 / (p : ℝ≥0∞) := hu p (k p)
    rw [Set.preimage_compl, prob_compl_eq_one_sub (hm p (measurableSet_singleton _)), h3,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_div_of_pos hp]
    simp
  have h4 : {ω | ∀ p : Nat.Primes, n ∉ coset p (X p ω)} ⊆ ⋂ p ∈ s, X p ⁻¹' {k p}ᶜ := by
    intro ω hω
    simp only [Set.mem_iInter]
    intro p _ h
    have h' : X p ω = k p := h
    exact hω p (h' ▸ hk p)
  rw [zero_add]
  refine (measure_mono h4).trans ?_
  rw [h1, Finset.prod_congr rfl (fun p _ => h2 p), ← ENNReal.ofReal_prod_of_nonneg]
  · exact ENNReal.ofReal_le_of_le_toReal (by simpa using hs.le)
  · intro p _
    have : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this

end OMA.P_mo_458806_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_458806_c2 OMA.P_mo_458806_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_458806_c2.main := by
  intro Ω _ μ _ X hm hu hi
  have hae : ∀ᵐ ω ∂μ, ∀ n : ℤ, ¬ ∀ p : Nat.Primes, n ∉ coset p (X p ω) :=
    ae_all_iff.2 fun n => by
      rw [ae_iff]
      simpa only [not_not] using missed_null μ X hm hu hi n
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hae] with ω hω
  have : (⋃ p : Nat.Primes, coset p (X p ω))ᶜ = ∅ := by
    ext n
    have := hω n
    simpa using this
  simp [missed, this]
