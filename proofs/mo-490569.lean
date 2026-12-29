import OMAStatements.S_mo_490569

namespace OMA.S_mo_490569

open MvPolynomial

variable {p r : ℕ}

/-- The generators: the fixed variables and the quadratic monomials in the negated ones. -/
noncomputable def gen (k : Fin p ⊕ Sym (Fin r) 2) : MvPolynomial (Fin p ⊕ Fin r) ℂ :=
  monomial (Multiset.toFinsupp (k.elim (fun i => {.inl i}) fun s => s.1.map .inr)) 1

lemma gen_inl (i : Fin p) : gen (r := r) (.inl i) = X (.inl i) := by simp [gen, X]

lemma gen_inr {a b : Fin r} (s : Sym (Fin r) 2) (h : (s : Multiset (Fin r)) = {a, b}) :
    gen (p := p) (.inr s) = X (.inr a) * X (.inr b) := by
  simp [gen, h, X, monomial_mul, ← Multiset.singleton_add]

/-- Substitution with weight 2 on the fixed block and weight 1 on the negated block. -/
noncomputable def ψ : MvPolynomial (Fin p ⊕ Fin r) ℂ →ₐ[ℂ]
    Polynomial (MvPolynomial (Fin p ⊕ Fin r) ℂ) :=
  aeval fun v => Polynomial.monomial (v.elim (fun _ => 2) fun _ => 1) (X v)

lemma gen_prop (k : Fin p ⊕ Sym (Fin r) 2) :
    invol p r (gen k) = gen k ∧ ψ (gen k) = Polynomial.monomial 2 (gen k) := by
  rcases k with i | s
  · simp [gen_inl, invol, ψ]
  · obtain ⟨a, b, h⟩ := Multiset.card_eq_two.1 s.2
    simp [gen_inr s h, invol, ψ, Polynomial.monomial_mul_monomial]

lemma adjoin_gen : Algebra.adjoin ℂ (Set.range (gen (p := p) (r := r))) = invariants p r := by
  refine le_antisymm (Algebra.adjoin_le (Set.range_subset_iff.2 fun k => (gen_prop k).1))
    fun f hf => ?_
  set S := Algebra.adjoin ℂ (Set.range (gen (p := p) (r := r)))
  have hy (i) : X (.inl i) ∈ S := Algebra.subset_adjoin ⟨_, gen_inl i⟩
  have hz (a b) : X (.inr a) * X (.inr b) ∈ S :=
    Algebra.subset_adjoin ⟨_, gen_inr ⟨{a, b}, rfl⟩ rfl⟩
  have key (g) : g + invol p r g ∈ S ∧ ∀ j, (g - invol p r g) * X (.inr j) ∈ S := by
    induction g using MvPolynomial.induction_on with
    | C a => simpa [invol] using add_mem (S.algebraMap_mem a) (S.algebraMap_mem a)
    | add f g hf hg =>
      rw [map_add, add_add_add_comm, add_sub_add_comm]
      simp only [add_mul]
      exact ⟨add_mem hf.1 hg.1, fun j => add_mem (hf.2 j) (hg.2 j)⟩
    | mul_X f v h =>
      rcases v with i | j
      · rw [map_mul, show invol p r (X (.inl i)) = X (.inl i) by simp [invol], ← add_mul,
          ← sub_mul]
        exact ⟨mul_mem h.1 (hy i),
          fun k => by rw [mul_right_comm]; exact mul_mem (h.2 k) (hy i)⟩
      · rw [map_mul, show invol p r (X (.inr j)) = -X (.inr j) by simp [invol], mul_neg,
          ← sub_eq_add_neg, sub_neg_eq_add, ← sub_mul, ← add_mul]
        exact ⟨h.2 j, fun k => by rw [mul_assoc]; exact mul_mem h.1 (hz j k)⟩
  have h := (key f).1
  rw [show invol p r f = f from hf, ← two_smul ℂ] at h
  exact (S.toSubmodule.smul_mem_iff two_ne_zero).1 h

lemma lower (s : Finset (MvPolynomial (Fin p ⊕ Fin r) ℂ))
    (hs : Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin p ⊕ Fin r) ℂ)) = invariants p r) :
    Fintype.card (Fin p ⊕ Sym (Fin r) 2) ≤ s.card := by
  classical
  have h0 (f : MvPolynomial (Fin p ⊕ Fin r) ℂ) : (ψ f).coeff 0 = C (constantCoeff f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add => simp_all
    | mul_X f v _ => cases v <;> simp [ψ, Polynomial.mul_coeff_zero]
  have h1 (f) (hf : f ∈ invariants p r) : (ψ f).coeff 1 = 0 := by
    rw [← adjoin_gen] at hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      simp [(gen_prop k).2, Polynomial.coeff_monomial]
    | algebraMap c => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, hx, hy]
  let L (f : MvPolynomial (Fin p ⊕ Fin r) ℂ) := (ψ f).coeff 2
  let V := Submodule.span ℂ (s.image L : Set (MvPolynomial (Fin p ⊕ Fin r) ℂ))
  have key : ∀ f ∈ Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin p ⊕ Fin r) ℂ)),
      L f ∈ V := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem L hx)
    | algebraMap c => simp [L]
    | add x y _ _ hx hy => simpa [L] using add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : L (x * y) = constantCoeff x • L y + constantCoeff y • L x := by
        simp [L, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, h0, h1 x (hs.le hx'),
          smul_eq_C_mul, mul_comm]
      rw [this]
      exact add_mem (V.smul_mem _ hy) (V.smul_mem _ hx)
  have li : LinearIndependent ℂ (gen (p := p) (r := r)) :=
    (basisMonomials _ ℂ).linearIndependent.comp _ (Multiset.toFinsupp.injective.comp
      (Function.Injective.sumElim (fun _ _ h => by simpa using h)
        ((Multiset.map_injective Sum.inr_injective).comp Subtype.val_injective)
        fun a b h => by simpa using congrArg Multiset.card h))
  rw [← finrank_span_eq_card li]
  refine (Submodule.finrank_mono (t := V)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))).trans
    ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  have : L (gen k) = gen k := by simp [L, (gen_prop k).2]
  exact this ▸ key _ (hs.ge (gen_prop k).1)

end OMA.S_mo_490569

theorem OMA.solution : type_of% @OMA.S_mo_490569.main := by
  intro p r
  classical
  have hcard : Fintype.card (Fin p ⊕ Sym (Fin r) 2) = p + r * (r + 1) / 2 := by
    simp [Sym.card_sym_eq_choose, Nat.choose_two_right, mul_comm]
  have h : Algebra.adjoin ℂ (Finset.univ.image (OMA.S_mo_490569.gen (p := p) (r := r)) : Set _)
      = OMA.S_mo_490569.invariants p r := by
    simp [OMA.S_mo_490569.adjoin_gen]
  rw [← hcard]
  refine ⟨⟨_, le_antisymm Finset.card_image_le (OMA.S_mo_490569.lower _ h), h⟩, ?_⟩
  rintro N ⟨s, rfl, hs⟩
  exact OMA.S_mo_490569.lower s hs
