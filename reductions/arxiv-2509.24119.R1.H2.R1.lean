import OMAReductions.R_arxiv_2509_24119_R1

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #394853.
-- Kimball Martin, arXiv:2509.24119v2, Conjecture 1(a), odd-degree branch.

namespace OMA.R_arxiv_2509_24119_R1_H2_R1
open OMA.S_arxiv_2509_24119 UpperHalfPlane CongruenceSubgroup

/-- The modular input: a uniform finite set of possible discriminant primes.
The level varies freely, with no CM assumption. -/
def H1 : Prop :=
  ∀ d : ℕ, d % 2 ≠ 0 → 3 ≤ d → ∀ k : ℤ, 0 < k → Even k →
    ∃ S : Finset ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
      Module.finrank ℚ K = d →
      (∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) k,
        IsNewform N k f ∧ K = rationalityField f) →
      (NumberField.discr K).natAbs.primeFactors ⊆ S

/-- The local input: bound the exponent at one fixed prime in fixed
degree. This involves no modular forms, and the bound can depend on p. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 2 ≠ 0 → 3 ≤ d → ∀ p : ℕ, ∃ e : ℕ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Module.finrank ℚ K = d →
      p.Prime → (NumberField.discr K).natAbs.factorization p ≤ e

/-- The extra 1 makes the product monotone even if S includes 0. -/
lemma support_bound {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ} (hs : m.primeFactors ⊆ S)
    (e : ℕ → ℕ) (he : ∀ p : ℕ, p.Prime → m.factorization p ≤ e p) :
    m ≤ ∏ p ∈ S, (p ^ e p + 1) := by
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ e p + 1) := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      exact (Nat.pow_le_pow_right prime.pos (he p prime)).trans (Nat.le_succ _)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hs (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => Nat.succ_pos _)

private lemma weight {N : ℕ} (hn : 0 < N) {k : ℤ} {f : CuspForm (Gamma0 N) k}
    (hf : IsNewform N k f) : 0 < k ∧ Even k := by
  let : NeZero N := ⟨hn.ne'⟩
  have nz : (f : ℍ → ℂ) ≠ 0 := by
    intro eq
    exact hf.2.2 (eq.symm ▸ (oldSpace N k).zero_mem)
  constructor
  · rcases lt_trichotomy k 0 with neg | rfl | pos
    · have h := ModularForm.isZero_of_neg_weight neg (f : ModularForm (Gamma0 N) k)
      exact (nz (congrArg (fun g : ModularForm (Gamma0 N) k => (g : ℍ → ℂ)) h)).elim
    · obtain ⟨c,hc⟩ := ModularForm.eq_const_of_weight_zero (f : ModularForm (Gamma0 N) 0)
      change (f : ℍ → ℂ) = Function.const ℍ c at hc
      have h := CuspFormClass.zero_at_infty f
      change Filter.Tendsto (f : ℍ → ℂ) atImInfty (nhds 0) at h
      rw [hc] at h
      have eq : c = 0 := tendsto_nhds_unique tendsto_const_nhds h
      apply (nz _).elim
      rw [hc, eq]
      rfl
    · exact pos
  · rcases Int.even_or_odd k with even | odd
    · exact even
    have mem : -1 ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
      simp [Gamma0]
      refine ⟨-1, ?_, ?_⟩
      · simp
      · ext i j
        simp [Matrix.one_apply]
    have h := ModularForm.eq_zero_of_neg_one_mem mem odd (f : ModularForm (Gamma0 N) k)
    exact (nz (congrArg (fun g : ModularForm (Gamma0 N) k => (g : ℍ → ℂ)) h)).elim

theorem main : H1 → H2 → OMA.R_arxiv_2509_24119_R1.H2 := by
  intro support localBound d odd hd k
  by_cases one : d = 1
  · refine (Set.finite_singleton (⊥ : IntermediateField ℚ ℂ)).subset ?_
    intro K hK
    exact IntermediateField.finrank_eq_one_iff.mp (hK.1.trans one)
  have large : 3 ≤ d := by omega
  by_cases hw : 0 < k ∧ Even k
  · obtain ⟨S,hS⟩ := support d odd large k hw.1 hw.2
    choose e he using localBound d odd large
    let B := ∏ p ∈ S, (p ^ e p + 1)
    have finite := NumberField.finite_of_discr_bdd ℂ B
    refine (finite.image Subtype.val).subset ?_
    rintro K ⟨degree,forms⟩
    have fd : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (degree.symm ▸ hd)
    let : NumberField K := @NumberField.mk _ _ inferInstance fd
    have hb : (NumberField.discr K).natAbs ≤ B :=
      support_bound (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
        (hS K degree forms) e (fun p hp => he p K degree hp)
    refine ⟨⟨K,fd⟩, ?_, rfl⟩
    change |NumberField.discr K| ≤ (B : ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hb
  · refine Set.finite_empty.subset ?_
    rintro K ⟨_,N,hn,f,hf,_⟩
    exact (hw (weight hn hf)).elim

end OMA.R_arxiv_2509_24119_R1_H2_R1
