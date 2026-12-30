import OMAStatements.S_mo_405292_c2
import Mathlib

open Polynomial

namespace OMA.P_mo_405292_c2

/-- the extracted data -/
structure Act (K A : Type) [Field K] [CommRing A] [Algebra K A] where
  r : K → (A ≃ₐ[K] A)
  add : ∀ s t a, r (s + t) a = r s (r t a)
  δ : A → A[X]
  hδ : ∀ a t, r t a = (δ a).eval (algebraMap K A t)

variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A]

lemma poly_ext {p q : A[X]}
    (h : ∀ t : K, p.eval (algebraMap K A t) = q.eval (algebraMap K A t)) : p = q := by
  have : Infinite K := IsAlgClosed.instInfinite
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap K A).injective)
  rintro _ ⟨t, rfl⟩
  exact h t

namespace Act
variable (D : Act K A)

lemma r_zero (a : A) : D.r 0 a = a := by
  have := D.add 0 0 a
  rw [add_zero] at this
  exact ((D.r 0).injective this).symm

lemma δ_add (a b : A) : D.δ (a + b) = D.δ a + D.δ b :=
  poly_ext (K := K) fun t => by simp [← D.hδ]
lemma δ_mul (a b : A) : D.δ (a * b) = D.δ a * D.δ b :=
  poly_ext (K := K) fun t => by simp [← D.hδ]
lemma δ_smul (c : K) (a : A) : D.δ (c • a) = c • D.δ a :=
  poly_ext (K := K) fun t => by simp [← D.hδ, Polynomial.eval_smul]
lemma δ_alg (c : K) : D.δ (algebraMap K A c) = C (algebraMap K A c) :=
  poly_ext (K := K) fun t => by simp [← D.hδ]

lemma δ_eval_zero (a : A) : (D.δ a).eval 0 = a := by
  have := D.hδ a 0
  rw [r_zero, map_zero] at this
  exact this.symm

/-- the invariant subalgebra -/
def B : Subalgebra K A where
  carrier := {a | ∀ t, D.r t a = a}
  mul_mem' := fun ha hb t => by rw [map_mul, ha t, hb t]
  add_mem' := fun ha hb t => by rw [map_add, ha t, hb t]
  algebraMap_mem' := fun c t => by simp

lemma mem_B {a : A} : a ∈ D.B ↔ ∀ t, D.r t a = a := Iff.rfl

lemma δ_of_mem {a : A} (h : a ∈ D.B) : D.δ a = C a :=
  poly_ext (K := K) fun t => by rw [← D.hδ, h t, eval_C]

lemma map_δ (s : K) (a : A) :
    (D.δ a).map ((D.r s : A ≃ₐ[K] A) : A →+* A) = taylor (algebraMap K A s) (D.δ a) := by
  apply poly_ext (K := K)
  intro t
  rw [taylor_eval, ← map_add, ← D.hδ, add_comm t s, D.add, D.hδ a t]
  rw [← Polynomial.eval₂_eq_eval_map]
  have := Polynomial.hom_eval₂ (D.δ a) (RingHom.id A) ((D.r s : A ≃ₐ[K] A) : A →+* A) (algebraMap K A t)
  simp only [RingHom.comp_id] at this
  simpa [Polynomial.eval₂_id] using this.symm

lemma lead_mem (a : A) : (D.δ a).leadingCoeff ∈ D.B := by
  intro s
  have h := congrArg Polynomial.leadingCoeff (D.map_δ s a)
  rw [leadingCoeff_taylor, Polynomial.leadingCoeff_map_of_injective] at h
  · exact h
  · exact (D.r s).injective

lemma δ_eval {f : A} (hf : f ∈ D.B) (a : A) :
    D.δ ((D.δ a).eval f) = taylor f (D.δ a) := by
  apply poly_ext (K := K)
  intro s
  rw [← D.hδ, taylor_eval, add_comm, ← taylor_eval, ← D.map_δ s a, ← Polynomial.eval₂_eq_eval_map]
  have := Polynomial.hom_eval₂ (D.δ a) (RingHom.id A) ((D.r s : A ≃ₐ[K] A) : A →+* A) f
  simp only [RingHom.comp_id] at this
  have h2 : ((D.r s : A ≃ₐ[K] A) : A →+* A) f = f := hf s
  rw [h2] at this
  simpa [Polynomial.eval₂_id] using this

/-- the endomorphism given by an invariant -/
def σ (f : A) : A →ₐ[K] A where
  toFun a := (D.δ a).eval f
  map_one' := by
    have := D.δ_alg 1
    simp only [map_one] at this
    simp [this]
  map_mul' a b := by simp [δ_mul]
  map_zero' := by
    have := D.δ_alg 0
    simp only [map_zero] at this
    simp [this]
  map_add' a b := by simp [δ_add]
  commutes' c := by simp [δ_alg]

lemma σ_apply (f a : A) : D.σ f a = (D.δ a).eval f := rfl

lemma σ_add {f g : A} (hg : g ∈ D.B) (a : A) : D.σ (f + g) a = D.σ f (D.σ g a) := by
  rw [σ_apply, σ_apply, σ_apply, δ_eval D hg, taylor_eval]

lemma σ_zero (a : A) : D.σ 0 a = a := D.δ_eval_zero a

/-- the automorphism given by an invariant -/
def τ (f : A) (hf : f ∈ D.B) : A ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom (D.σ f) (D.σ (-f))
    (AlgHom.ext fun a => by
      rw [AlgHom.comp_apply, ← σ_add D (neg_mem hf), add_neg_cancel, σ_zero]; rfl)
    (AlgHom.ext fun a => by
      rw [AlgHom.comp_apply, ← σ_add D hf, neg_add_cancel, σ_zero]; rfl)

lemma τ_apply (f : A) (hf : f ∈ D.B) (a : A) : D.τ f hf a = (D.δ a).eval f := rfl

/-- finite kernel -/
lemma ker_finite {a₀ : A} {t₀ : K} (h : D.r t₀ a₀ ≠ a₀) :
    {f : A | (D.δ a₀).eval f = a₀}.Finite := by
  have hne : D.δ a₀ - C a₀ ≠ 0 := by
    intro h0
    apply h
    rw [D.hδ, sub_eq_zero.1 h0, eval_C]
  refine (Polynomial.finite_setOfPred_isRoot hne).subset ?_
  intro f hf
  simp only [Set.mem_ofPred_eq] at hf
  simp [Polynomial.IsRoot, hf]

/-- spanning sets of the filtration when all invariants are constant -/
lemma span_filtration (hB : ∀ b ∈ D.B, ∃ c : K, algebraMap K A c = b) (m : ℕ) :
    ∃ S : Finset A, S.card ≤ m + 1 ∧
      ∀ a : A, (D.δ a).natDegree ≤ m → a ∈ Submodule.span K (S : Set A) := by
  classical
  have const : ∀ a : A, (D.δ a).natDegree = 0 → ∃ c : K, c • (1 : A) = a := by
    intro a ha
    obtain ⟨c, hc⟩ := hB _ (D.lead_mem a)
    refine ⟨c, ?_⟩
    rw [← Algebra.algebraMap_eq_smul_one, hc, Polynomial.leadingCoeff, ha,
      Polynomial.coeff_zero_eq_eval_zero, D.δ_eval_zero a]
  induction m with
  | zero =>
    refine ⟨{1}, by simp, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := const a (by omega)
    rw [← hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | succ m ih =>
    obtain ⟨S, hS, hs⟩ := ih
    by_cases hx : ∃ x : A, (D.δ x).natDegree = m + 1
    · obtain ⟨x, hx⟩ := hx
      refine ⟨insert x S, (Finset.card_insert_le _ _).trans (by omega), fun a ha => ?_⟩
      have mono : ∀ b ∈ Submodule.span K (S : Set A),
          b ∈ Submodule.span K ((insert x S : Finset A) : Set A) := fun b hb =>
        Submodule.span_mono (by simp) hb
      by_cases ham : (D.δ a).natDegree ≤ m
      · exact mono _ (hs a ham)
      · have ham : (D.δ a).natDegree = m + 1 := by omega
        obtain ⟨c, hc⟩ := hB _ (D.lead_mem a)
        obtain ⟨d, hd⟩ := hB _ (D.lead_mem x)
        have hd0 : d ≠ 0 := by
          rintro rfl
          rw [map_zero] at hd
          rw [Polynomial.leadingCoeff_eq_zero.1 hd.symm] at hx
          simp at hx
        have key : (D.δ (a + (-(c / d)) • x)).natDegree ≤ m := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [δ_add, δ_smul, coeff_add, coeff_smul]
          rcases Nat.lt_or_ge (m + 1) N with h | h
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
          · obtain rfl : N = m + 1 := by omega
            rw [Polynomial.leadingCoeff, ham] at hc
            rw [Polynomial.leadingCoeff, hx] at hd
            rw [← hc, ← hd, Algebra.smul_def, ← map_mul, ← map_add]
            rw [show c + -(c / d) * d = 0 by field_simp; ring, map_zero]
        have h1 := mono _ (hs _ key)
        have h2 : x ∈ Submodule.span K ((insert x S : Finset A) : Set A) :=
          Submodule.subset_span (by simp)
        have := Submodule.add_mem _ h1 (Submodule.smul_mem _ (c / d) h2)
        simpa [add_assoc, ← add_smul] using this
    · push Not at hx
      refine ⟨S, by omega, fun a ha => hs a ?_⟩
      have := hx a
      omega

lemma dim_ge {s : ℕ} (hs : 2 ≤ s) (g : MvPolynomial (Fin s) K →ₐ[K] A)
    (hg : Function.Injective g) : ∃ b ∈ D.B, ∀ c : K, algebraMap K A c ≠ b := by
  classical
  by_contra hcon
  push Not at hcon
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let x := g (MvPolynomial.X i0)
  let y := g (MvPolynomial.X i1)
  let e := max (D.δ x).natDegree (D.δ y).natDegree
  let N := 2 * e + 2
  obtain ⟨S, hS, hspan⟩ := D.span_filtration hcon (2 * e * N)
  let u : Fin N × Fin N → (Fin s →₀ ℕ) := fun p =>
    Finsupp.single i0 (p.1 : ℕ) + Finsupp.single i1 (p.2 : ℕ)
  have hu : Function.Injective u := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h0 := DFunLike.congr_fun h i0
    have h1 := DFunLike.congr_fun h i1
    simp [u, h01, h01.symm] at h0 h1
    ext <;> simp_all
  let v : Fin N × Fin N → A := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  have hv : LinearIndependent K v := by
    have h1 : LinearIndependent K (fun p => MvPolynomial.basisMonomials (Fin s) K (u p)) :=
      (MvPolynomial.basisMonomials (Fin s) K).linearIndependent.comp u hu
    have h2 := h1.map' g.toLinearMap (LinearMap.ker_eq_bot.2 hg)
    suffices h3 : v = g.toLinearMap ∘ (fun p => MvPolynomial.basisMonomials (Fin s) K (u p)) by
      rw [h3]; exact h2
    funext p
    simp only [v, x, y, u, Function.comp, MvPolynomial.coe_basisMonomials, AlgHom.toLinearMap_apply,
      ← map_pow, ← map_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  have hpow : ∀ (a : A) (n : ℕ), (D.δ (a ^ n)).natDegree ≤ n * (D.δ a).natDegree := by
    intro a n
    induction n with
    | zero =>
      have := D.δ_alg 1
      simp only [map_one] at this
      simp [this]
    | succ n ih =>
      rw [pow_succ, δ_mul]
      refine natDegree_mul_le.trans ?_
      rw [Nat.succ_mul]
      omega
  have hvS : Set.range v ≤ Submodule.span K (S : Set A) := by
    rintro _ ⟨p, rfl⟩
    apply hspan
    simp only [v]
    rw [δ_mul]
    refine natDegree_mul_le.trans ?_
    have h1 := hpow x p.1
    have h2 := hpow y p.2
    have h3 : (p.1 : ℕ) * (D.δ x).natDegree ≤ N * e :=
      Nat.mul_le_mul p.1.2.le (le_max_left _ _)
    have h4 : (p.2 : ℕ) * (D.δ y).natDegree ≤ N * e :=
      Nat.mul_le_mul p.2.2.le (le_max_right _ _)
    nlinarith
  have := linearIndependent_le_span' v hv (S : Set A) hvS
  simp only [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin, Nat.cast_le,
    Finset.coe_sort_coe, Fintype.card_coe] at this
  have h5 : N * N ≤ 2 * e * N + 1 := this.trans hS
  simp only [N] at h5
  nlinarith

end Act

lemma exists_noether [Algebra.FiniteType K A] (h : 2 ≤ ringKrullDim A) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ g : MvPolynomial (Fin s) K →ₐ[K] A, Function.Injective g := by
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  refine ⟨s, ?_, g, hg⟩
  let _ := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨hint⟩
  have h1 : ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) K) := by
    refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) K) A)) ?_
    intro p q hpq
    obtain ⟨z, hz, hz'⟩ := Set.exists_of_ssubset (show (p.asIdeal : Set A) ⊂ q.asIdeal from hpq)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff (R := MvPolynomial (Fin s) K)
      (I := p.asIdeal) (J := q.asIdeal) hpq.le ⟨hz, hz'⟩ (Algebra.IsIntegral.isIntegral z)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  have h2 := h.trans h1
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h2
  exact_mod_cast h2

lemma transcendental_of (h : A) (hh : ∀ c : K, algebraMap K A c ≠ h) :
    Function.Injective (aeval h : K[X] →ₐ[K] A) := by
  rw [← transcendental_iff_injective]
  intro halg
  have hi : IsIntegral K h := halg.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K h this
  exact hh c hc

theorem final (D : Act K A) [Algebra.FiniteType K A] (hdim : 2 ≤ ringKrullDim A)
    {a₀ : A} {t₀ : K} (hne : D.r t₀ a₀ ≠ a₀) (n : ℕ) :
    ∃ ρ : Multiplicative (Fin n → K) →* (A ≃ₐ[K] A),
      (∀ a : A, ∃ p : MvPolynomial (Fin n) A, ∀ t : Fin n → K,
        ρ (Multiplicative.ofAdd t) a = MvPolynomial.eval (fun i => algebraMap K A (t i)) p) ∧
      Function.Injective ρ := by
  classical
  obtain ⟨s, hs, g, hg⟩ := exists_noether (K := K) hdim
  obtain ⟨h, hB, hh⟩ := D.dim_ge hs g hg
  have hinj := transcendental_of h hh
  have hfin : {q : K[X] | (D.δ a₀).eval (aeval h q) = a₀}.Finite :=
    (D.ker_finite hne).preimage hinj.injOn
  obtain ⟨M, hM⟩ := (hfin.image natDegree).bddAbove
  let L : (Fin n → K) → K[X] := fun t => X ^ (M + 1) * ∑ i : Fin n, C (t i) * X ^ (i : ℕ)
  have hLadd : ∀ t t', L (t + t') = L t + L t' := by
    intro t t'
    simp only [L, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
  have hL0 : L 0 = 0 := by simp [L]
  have hmem : ∀ q : K[X], aeval h q ∈ D.B := fun q => by
    have := (aeval (⟨h, hB⟩ : D.B) q).2
    rwa [← Subalgebra.aeval_coe] at this
  let ρ : Multiplicative (Fin n → K) →* (A ≃ₐ[K] A) :=
    { toFun := fun t => D.τ (aeval h (L t.toAdd)) (hmem _)
      map_one' := by
        ext a
        rw [D.τ_apply, toAdd_one, hL0, map_zero, D.δ_eval_zero]
        rfl
      map_mul' := fun t t' => by
        ext a
        rw [D.τ_apply, toAdd_mul, hLadd, map_add]
        exact D.σ_add (hmem _) a }
  have hρ : ∀ t a, ρ (Multiplicative.ofAdd t) a = (D.δ a).eval (aeval h (L t)) := fun t a => rfl
  refine ⟨ρ, fun a => ?_, ?_⟩
  · refine ⟨(D.δ a).eval₂ MvPolynomial.C
      (MvPolynomial.C h ^ (M + 1) * ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C h ^ (i : ℕ)), ?_⟩
    intro t
    rw [hρ, Polynomial.hom_eval₂]
    have h1 : (MvPolynomial.eval (fun i => algebraMap K A (t i))).comp MvPolynomial.C
        = RingHom.id A := by ext; simp
    rw [h1, Polynomial.eval₂_id]
    congr 1
    simp [L]
  · rw [injective_iff_map_eq_one]
    intro t ht
    have h1 := hρ t.toAdd a₀
    rw [ofAdd_toAdd, ht] at h1
    have h2 : (L t.toAdd).natDegree ≤ M := hM ⟨_, h1.symm, rfl⟩
    have h3 : ∑ i : Fin n, C (t.toAdd i) * X ^ (i : ℕ) = 0 := by
      by_contra h0
      have h4 : (L t.toAdd).natDegree = _ + (M + 1) := natDegree_X_pow_mul _ h0
      omega
    apply Multiplicative.toAdd.injective
    funext j
    have h5 := congrArg (fun p => p.coeff (j : ℕ)) h3
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one, mul_zero,
      Fin.val_inj] at h5
    simpa using h5

theorem main {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (hdim : 2 ≤ ringKrullDim A)
    (hyp : ∃ ρ : Multiplicative (Fin 1 → K) →* (A ≃ₐ[K] A),
      (∀ a : A, ∃ p : MvPolynomial (Fin 1) A, ∀ t : Fin 1 → K,
        ρ (Multiplicative.ofAdd t) a = MvPolynomial.eval (fun i => algebraMap K A (t i)) p) ∧
      ρ ≠ 1) (n : ℕ) :
    ∃ ρ : Multiplicative (Fin n → K) →* (A ≃ₐ[K] A),
      (∀ a : A, ∃ p : MvPolynomial (Fin n) A, ∀ t : Fin n → K,
        ρ (Multiplicative.ofAdd t) a = MvPolynomial.eval (fun i => algebraMap K A (t i)) p) ∧
      Function.Injective ρ := by
  obtain ⟨ρ, halg, hne⟩ := hyp
  choose p hp using halg
  let D : Act K A :=
    { r := fun t => ρ (Multiplicative.ofAdd (fun _ => t))
      add := fun s t a => by
        rw [← AlgEquiv.mul_apply, ← map_mul, ← ofAdd_add]
        rfl
      δ := fun a => MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : A[X])) (p a)
      hδ := fun a t => by
        rw [hp]
        generalize p a = q
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add q r h1 h2 => simp [h1, h2]
        | mul_X q i h1 => simp [h1] }
  have : ∃ (t : K) (a : A), D.r t a ≠ a := by
    by_contra hcon
    push Not at hcon
    apply hne
    refine MonoidHom.ext fun t => AlgEquiv.ext fun a => ?_
    have h1 := hcon (t.toAdd 0) a
    have h2 : (fun _ => t.toAdd 0 : Fin 1 → K) = t.toAdd := by
      funext i; rw [Subsingleton.elim i 0]
    change ρ (Multiplicative.ofAdd (fun _ => t.toAdd 0)) a = a at h1
    rw [h2] at h1
    exact h1
  obtain ⟨t, a, hta⟩ := this
  exact final D hdim hta n

end OMA.P_mo_405292_c2

theorem OMA.solution : type_of% @OMA.S_mo_405292_c2.main := by
  intro K A _ _ _ _ _ _ hdim hyp n
  exact OMA.P_mo_405292_c2.main hdim hyp n
