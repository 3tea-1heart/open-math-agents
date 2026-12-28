import OMAStatements.S_mo_171819

open CategoryTheory Polynomial OMA.S_mo_171819 Abelian

universe w' w v u

section
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w'} C]

lemma cm {T G : C} {n : ℕ} (m : ℕ) (a : Ext T G n) : a.comp (Ext.mk₀ (m • 𝟙 G)) (add_zero n) = m • a := by
  induction m with
  | zero => simp
  | succ m ih => simp [succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih]

lemma kummer (T : C) {M G : C} {m : ℕ} {i : M ⟶ G} {h : i ≫ (m • 𝟙 G) = 0} (S : (ShortComplex.mk i (m • 𝟙 G) h).ShortExact) :
    Subsingleton (Ext T M 2) ↔ (∀ a : Ext T G 1, ∃ b, m • b = a) ∧ ∀ a : Ext T G 2, m • a = 0 → a = 0 := by
  refine ⟨fun _ => ⟨fun a => ?_, fun a ha => ?_⟩, fun ⟨h1, h2⟩ => subsingleton_of_forall_eq 0 fun c => ?_⟩
  · simpa only [← cm] using Ext.covariant_sequence_exact₃ T S a (rfl : 1 + 1 = 2) (Subsingleton.elim _ _)
  · obtain ⟨b, rfl⟩ := Ext.covariant_sequence_exact₂ T S a ((cm m a).trans ha)
    rw [Subsingleton.elim b 0, Ext.zero_comp]
  · obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₁ T S c (h2 _ (by
      rw [← cm, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.mk₀_zero, Ext.comp_zero])) (rfl : 1 + 1 = 2)
    obtain ⟨b, rfl⟩ := h1 a
    rw [← cm]
    exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans
      ((congrArg (fun z => b.comp z (rfl : 1 + 1 = 2)) S.comp_extClass).trans (Ext.comp_zero _ _ _ _ _))

lemma tower (T : C) (F : ℕ → C) (hF : ∀ n, 1 ≤ n → ∃ (f : F 1 ⟶ F (n + 1)) (g : F (n + 1) ⟶ F n) (h : f ≫ g = 0),
    (ShortComplex.mk f g h).ShortExact) (_ : Subsingleton (Ext T (F 1) 3)) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (Ext T (F n) 2) ↔ Subsingleton (Ext T (F 1) 2) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨f, g, h, S⟩ := hF n hn
    refine ⟨fun _ => ih.1 (Function.Surjective.subsingleton fun c =>
      Ext.covariant_sequence_exact₃ T S c (rfl : 2 + 1 = 3) (Subsingleton.elim _ _)), fun s => ?_⟩
    have := ih.2 s
    exact Function.Surjective.subsingleton fun c => Ext.covariant_sequence_exact₂ T S c (Subsingleton.elim _ _)

end

/-- The norm of c_0 + c_1 u + ..., where u^l = t: the matrix of the multiplication is a twisted circulant. -/
def nf {R : Type} [CommRing R] {l : ℕ} (t : R) (c : Fin l → R) : R :=
  (Matrix.of fun i j => if j ≤ i then c (i - j) else t * c (i - j)).det

lemma nm {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {l : ℕ} (t : R) (c : Fin l → R) :
    φ (nf t c) = nf (φ t) fun i => φ (c i) := by
  rw [nf, RingHom.map_det, nf]
  congr 1
  ext i j
  simp [apply_ite φ]

lemma ns {R : Type} [CommRing R] {l : ℕ} (t r : R) (c : Fin l → R) : nf t (fun i => r * c i) = r ^ l * nf t c := by
  have h := Matrix.det_smul (.of fun i j : Fin l => if j ≤ i then c (i - j) else t * c (i - j)) r
  rw [Fintype.card_fin] at h
  rw [nf, nf, ← h]
  congr 1
  ext i j
  simp [mul_left_comm]

variable {E : Type} [Field E]

lemma no {l : ℕ} (hl : 2 ≤ l) (t : E) : ∃ b : Module.Basis (Fin l) E (AdjoinRoot (X ^ l - C t)),
    ∀ a, Algebra.norm E a = nf t (b.repr a) := by
  have : NeZero l := ⟨by omega⟩
  let b := (AdjoinRoot.powerBasis' (monic_X_pow_sub_C t (NeZero.ne l))).basis.reindex (finCongr natDegree_X_pow_sub_C)
  have hb i : b i = AdjoinRoot.root (X ^ l - C t) ^ (i : ℕ) := by
    simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have r : AdjoinRoot.root (X ^ l - C t) ^ l = algebraMap E _ t := by
    have h := AdjoinRoot.eval₂_root (X ^ l - C t)
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    exact h
  refine ⟨b, fun a => ?_⟩
  rw [Algebra.norm_eq_matrix_det b, nf]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have : a * b j = ∑ i, (if j ≤ i then b.repr a (i - j) else t * b.repr a (i - j)) • b i := by
    conv_lhs => rw [← b.sum_repr a, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun k => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, Fin.le_def, hb, Fin.val_add_eq_ite, smul_mul_assoc, ← pow_add]
    split_ifs with h h' h'
    · omega
    · rw [mul_comm t, mul_smul, Algebra.smul_def t, ← r, ← pow_add, Nat.add_sub_cancel' h]
    · rfl
    · omega
  rw [this, b.repr_sum_self]
  rfl

/-- Descent on the power of the variable: the norm is never D^l times the variable. -/
lemma descent {l : ℕ} (hl : 2 ≤ l) (t : E) (hi : Irreducible (X ^ l - C t)) (D : E[X]) (p : Fin l → E[X]) (hD : D ≠ 0) :
    nf (C t) p ≠ D ^ l * X := fun h => by
  have := Fact.mk hi
  obtain ⟨b, hb⟩ := no hl t
  have := Module.Finite.of_basis b
  have h1 : b.equivFun.symm (fun i => (p i).eval 0) = 0 := by
    rw [← Algebra.norm_eq_zero_iff (R := E), hb]
    change nf t (b.equivFun _) = 0
    rw [LinearEquiv.apply_symm_apply]
    have := congrArg (evalRingHom (0 : E)) h
    rw [nm] at this
    simpa using this
  choose q hq using fun i => X_dvd_iff.2 ((coeff_zero_eq_eval_zero _).trans (congrFun ((LinearEquiv.map_eq_zero_iff _).1 h1) i))
  obtain rfl : p = fun i => X * q i := funext hq
  rw [ns] at h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨D, rfl⟩ : X ∣ D := prime_X.dvd_of_dvd_pow (n := l + 2) ⟨X ^ l * nf (C t) q, mul_right_cancel₀ X_ne_zero (by rw [← h]; ring)⟩
  have hD := right_ne_zero_of_mul hD
  exact descent hl t hi D q hD (mul_left_cancel₀ (pow_ne_zero (l + 2) X_ne_zero) (by rw [h]; ring))
termination_by D.natDegree
decreasing_by simp [natDegree_X_mul, *]

theorem OMA.solution : type_of% @OMA.S_mo_171819.main := by
  refine ⟨fun C _ J _ _ M G m i h S => ⟨kummer _ S, fun C' _ J' _ _ G' res hr ⟨a, ha, hm⟩ s =>
      ha (hr ((((kummer _ S).1 s).2 _ (by rw [← map_nsmul, hm, map_zero])).trans (map_zero _).symm))⟩,
    fun C _ J _ _ F => tower _ F, fun k _ l hl a h => ?_⟩
  obtain ⟨b, hb⟩ := no hl (x k)
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (RatFunc k)[X]) (b.repr a)
  choose p hp using hD
  have hm : (X ^ l - C (X : k[X])).Monic := monic_X_pow_sub_C _ (by omega)
  have hd : (X ^ l - C (X : k[X])).natDegree = l := natDegree_X_pow_sub_C
  have hP : (Ideal.span {(X : k[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  have hi : Irreducible (X ^ l - C (X : k[X])) := by
    refine IsEisensteinAt.irreducible (𝓟 := .span {X}) ⟨?_, fun {n} hn => ?_, ?_⟩ hP hm.isPrimitive (by omega)
    · rw [hm.leadingCoeff]
      exact fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, Ideal.mem_span_singleton]
      split_ifs <;> simp
    · rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [X_pow_dvd_iff]
      exact ⟨1, by simp⟩
  refine descent hl RatFunc.X (by simpa using (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 hi) D p
    (nonZeroDivisors.ne_zero D.2) (IsFractionRing.injective _ (K k) ?_)
  rw [nm, map_mul, map_pow, RatFunc.algebraMap_X, ← show _ = RatFunc.X from h, hb, ← ns, RatFunc.algebraMap_C]
  congr 1
  funext i
  rw [hp i, Algebra.smul_def]
