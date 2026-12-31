import OMAStatements.S_mo_137659_c2

namespace OMA.P_mo_137659_c2

open MvPolynomial

/-- Gauss: elimination of the main variable. -/
lemma elim {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (P Q : Polynomial R) (hP : Irreducible P) (hd : P.natDegree ≠ 0) (hQ : ¬ P ∣ Q) :
    ∃ (r : R) (u w : Polynomial R), r ≠ 0 ∧ u * P + w * Q = Polynomial.C r := by
  classical
  let _ : NormalizedGCDMonoid R := Classical.choice inferInstance
  have hprim : P.IsPrimitive := hP.isPrimitive hd
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)).1 hP
  have hcop : IsCoprime (P.map (algebraMap R (FractionRing R)))
      (Q.map (algebraMap R (FractionRing R))) := by
    rcases hirr.isCoprime_or_dvd (Q.map (algebraMap R (FractionRing R))) with h | h
    · exact h
    · exact absurd (Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hprim h) hQ
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨c, hc, hca⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨d, hd', hdb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨c * d, Polynomial.C d * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    Polynomial.C c * IsLocalization.integerNormalization (nonZeroDivisors R) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd'), ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hca, hdb, map_mul]
  rw [algebra_compatible_smul (FractionRing R) c a, algebra_compatible_smul (FractionRing R) d b,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  linear_combination (Polynomial.C (algebraMap R (FractionRing R) c) *
    Polynomial.C (algebraMap R (FractionRing R) d)) * hab

lemma eval_opt {τ : Type*} (x : Option τ → ℝ) (p : MvPolynomial (Option τ) ℝ) :
    eval x p = ((optionEquivLeft ℝ τ p).map (eval (fun i => x (some i)))).eval (x none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    cases i <;> simp [optionEquivLeft_X_some, optionEquivLeft_X_none]

/-- A sign change along the variable `none` forces divisibility. -/
lemma dvd_opt {τ : Type*} [Finite τ] (p q : MvPolynomial (Option τ) ℝ) (hp : Irreducible p)
    (a b : Option τ → ℝ) (hab : ∀ i, a (some i) = b (some i)) (ha : eval a p < 0)
    (hb : 0 < eval b p) (hq : ∀ x, eval x p = 0 → eval x q = 0) : p ∣ q := by
  by_contra hnd
  have hP : Irreducible (optionEquivLeft ℝ τ p) :=
    (MulEquiv.irreducible_iff (optionEquivLeft ℝ τ)).2 hp
  have hQ : ¬ (optionEquivLeft ℝ τ p) ∣ (optionEquivLeft ℝ τ q) := by
    rwa [map_dvd_iff]
  have hdeg : (optionEquivLeft ℝ τ p).natDegree ≠ 0 := by
    intro h0
    rw [eval_opt] at ha hb
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at ha hb
    simp only [Polynomial.map_C, Polynomial.eval_C] at ha hb
    simp only [hab] at ha
    linarith
  obtain ⟨r, u, w, hr, huw⟩ := elim _ _ hP hdeg hQ
  apply hr
  let F : ℝ → (τ → ℝ) → ℝ := fun t y => eval (fun o : Option τ => o.elim t y) p
  have hF : ∀ t, Continuous (F t) := by
    intro t
    refine (MvPolynomial.continuous_eval p).comp ?_
    refine continuous_pi fun o => ?_
    cases o with
    | none => exact continuous_const
    | some i => exact continuous_apply i
  have hF' : ∀ y, Continuous (fun t => F t y) := by
    intro y
    refine (MvPolynomial.continuous_eval p).comp ?_
    refine continuous_pi fun o => ?_
    cases o with
    | none => exact continuous_id
    | some i => exact continuous_const
  let y0 : τ → ℝ := fun i => a (some i)
  have h1 : F (a none) y0 < 0 := by
    have : (fun o : Option τ => o.elim (a none) y0) = a := by funext o; cases o <;> rfl
    simpa only [F, this] using ha
  have h2 : 0 < F (b none) y0 := by
    have : (fun o : Option τ => o.elim (b none) y0) = b := by
      funext o; cases o <;> simp [y0, hab]
    simpa only [F, this] using hb
  have hev : ∀ᶠ y in nhds y0, F (a none) y < 0 ∧ 0 < F (b none) y :=
    ((hF _).continuousAt.eventually_lt continuousAt_const h1).and
      (continuousAt_const.eventually_lt (hF _).continuousAt h2)
  have hrz : ∀ y, (F (a none) y < 0 ∧ 0 < F (b none) y) → eval y r = 0 := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨t, ht⟩ : ∃ t, F t y = 0 :=
      mem_range_of_exists_le_of_exists_ge (hF' y) ⟨_, hy1.le⟩ ⟨_, hy2.le⟩
    have hqt := hq _ ht
    have hpt := ht
    simp only [F] at hpt
    rw [eval_opt] at hqt hpt
    have := congrArg (fun G => (G.map (eval y)).eval t) huw
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C] at this
    simp only [Option.elim] at hqt hpt
    rw [hqt, hpt] at this
    simpa using this.symm
  have := Fintype.ofFinite τ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine MvPolynomial.funext_set (fun i => Metric.ball (y0 i) ε) (fun i => ?_) ?_
  · rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  · intro y hy
    rw [map_zero]
    apply hrz y (hball y _)
    rw [ball_pi _ hε]
    exact hy

lemma hasDerivAt_update {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => eval (Function.update v i t) p) (eval v (pderiv i p)) (v i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (v i) a
  | add p q hp hq => 
    simp only [map_add]
    exact HasDerivAt.fun_add hp hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t => Function.update v i t j) (eval v (pderiv i (X j))) (v i) := by
      by_cases h : j = i
      · subst h
        simp only [Function.update_self, pderiv_X_self, map_one]
        exact hasDerivAt_id' (v j)
      · simpa [Function.update_of_ne h, pderiv_X_of_ne h] using hasDerivAt_const (v i) (v j)
    have h := HasDerivAt.fun_mul hp hj
    simp only [Function.update_eq_self] at h
    have e1 : (fun t => eval (Function.update v i t) (p * X j)) =
        fun t => eval (Function.update v i t) p * Function.update v i t j := by
      funext t; simp
    have e2 : eval v (pderiv i (p * X j)) =
        eval v (pderiv i p) * v j + eval v p * eval v (pderiv i (X j)) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X]; ring
    rw [e1, e2]
    exact h

lemma sign_change {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n)
    (h0 : eval v p = 0) (h1 : eval v (pderiv i p) ≠ 0) :
    (∃ t, eval (Function.update v i t) p < 0) ∧ (∃ t, 0 < eval (Function.update v i t) p) := by
  have hder : HasDerivAt (fun t => eval (Function.update v i t) p) (eval v (pderiv i p)) (v i) :=
    hasDerivAt_update p v i
  constructor
  · by_contra! h
    apply h1
    refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hder
    simpa [h0] using h t
  · by_contra! h
    apply h1
    refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hder
    simpa [h0] using h t

lemma dvd_of_vanish {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (hp : Irreducible p)
    (v : Fin n → ℝ) (i : Fin n) (h0 : eval v p = 0) (h1 : eval v (pderiv i p) ≠ 0)
    (hq : ∀ x, eval x p = 0 → eval x q = 0) : p ∣ q := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := sign_change p v i h0 h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  let e : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv' i
  have hei : e i = none := finSuccEquiv'_at i
  have hev : ∀ (x : Option (Fin m) → ℝ) (f : MvPolynomial (Fin (m + 1)) ℝ),
      eval x (renameEquiv ℝ e f) = eval (x ∘ e) f := by
    intro x f; simp [eval_rename]
  have hx : ∀ y : Fin (m + 1) → ℝ, (y ∘ e.symm) ∘ e = y := by
    intro y; funext j; simp
  have hd : renameEquiv ℝ e p ∣ renameEquiv ℝ e q := by
    refine dvd_opt _ _ ((MulEquiv.irreducible_iff (renameEquiv ℝ e)).2 hp)
      (Function.update v i s ∘ e.symm) (Function.update v i t ∘ e.symm) ?_ ?_ ?_ ?_
    · intro j
      have : e.symm (some j) ≠ i := by
        intro h
        have := congrArg e h
        rw [hei] at this
        simp at this
      simp [Function.update_of_ne this]
    · rw [hev, hx]; exact hs
    · rw [hev, hx]; exact ht
    · intro x h
      rw [hev] at h ⊢
      exact hq _ h
  rwa [map_dvd_iff] at hd

end OMA.P_mo_137659_c2

open MvPolynomial OMA.S_mo_137659_c2 OMA.P_mo_137659_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_137659_c2.main := by
  rintro n p hp ⟨v, hv, hg⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
  have hi' : eval v (pderiv i p) ≠ 0 := hi
  refine ⟨⟨Ideal.span {p}, ?_⟩, ⟨v, hv⟩, ?_⟩
  · ext x
    simp only [realZeros, Set.mem_ofPred_eq, mem_zeroLocus_iff]
    constructor
    · intro h f hf
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
      simp [aeval_eq_eval, h]
    · intro h
      simpa [aeval_eq_eval] using h p (Ideal.mem_span_singleton_self p)
  · rintro A B ⟨I, rfl⟩ ⟨J, rfl⟩ hAB
    by_contra! hne
    obtain ⟨hA, hB⟩ := hne
    have key : ∀ K : Ideal (MvPolynomial (Fin n) ℝ), realZeros p ≠ zeroLocus ℝ K →
        zeroLocus ℝ K ⊆ realZeros p → ∃ f ∈ K, ¬ p ∣ f := by
      intro K hK hsub
      by_contra! hall
      refine hK (Set.Subset.antisymm ?_ hsub)
      intro x hx
      rw [mem_zeroLocus_iff]
      intro f hf
      obtain ⟨g, rfl⟩ := hall f hf
      have hx' : eval x p = 0 := hx
      simp [aeval_eq_eval, hx']
    obtain ⟨f, hf, hpf⟩ := key I hA (hAB ▸ Set.subset_union_left)
    obtain ⟨g, hgJ, hpg⟩ := key J hB (hAB ▸ Set.subset_union_right)
    have hdvd : p ∣ f * g := by
      refine dvd_of_vanish p _ hp v i hv hi' fun x hx => ?_
      have hxU : x ∈ zeroLocus ℝ I ∪ zeroLocus ℝ J := hAB ▸ (show x ∈ realZeros p from hx)
      rcases hxU with h | h
      · have := (mem_zeroLocus_iff.1 h) f hf
        rw [aeval_eq_eval] at this
        rw [map_mul, show eval x f = 0 from this, zero_mul]
      · have := (mem_zeroLocus_iff.1 h) g hgJ
        rw [aeval_eq_eval] at this
        rw [map_mul, show eval x g = 0 from this, mul_zero]
    rcases hp.prime.dvd_or_dvd hdvd with h | h
    · exact hpf h
    · exact hpg h
