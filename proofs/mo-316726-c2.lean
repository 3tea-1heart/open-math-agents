import OMAStatements.S_mo_316726_c2
namespace OMA.P_mo_316726_c2
open CategoryTheory CategoryTheory.Abelian ModuleCat Limits
universe v u

/-- finitely many polynomial maps from smaller affine spaces do not cover the nonzero vectors -/
lemma poly_not_cover {k : Type*} [Field k] [Infinite k] {N : ℕ} (hN : 0 < N) {J : Type*} [Finite J]
    (σ : J → Type) [∀ j, Fintype (σ j)] (hσ : ∀ j, Fintype.card (σ j) < N)
    (P : ∀ j, Fin N → MvPolynomial (σ j) k) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ j (x : σ j → k), v ≠ fun t => MvPolynomial.eval x (P j t) := by
  classical
  have := Fintype.ofFinite J
  have h1 : ∀ j, ∃ Q : MvPolynomial (Fin N) k, Q ≠ 0 ∧ MvPolynomial.aeval (P j) Q = 0 := by
    intro j
    have h : ¬ AlgebraicIndependent k (P j) := by
      intro h
      have h2 := h.lift_cardinalMk_le_trdeg
      rw [MvPolynomial.trdeg_of_isDomain] at h2
      simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le, Fintype.card_fin] at h2
      exact absurd h2 (not_le.2 (hσ j))
    rw [algebraicIndependent_iff] at h
    push Not at h
    obtain ⟨Q, h1, h2⟩ := h
    exact ⟨Q, h2, h1⟩
  choose Q hQ0 hQ using h1
  have hne : (MvPolynomial.X ⟨0, hN⟩ * ∏ j, Q j : MvPolynomial (Fin N) k) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun j _ => hQ0 j)
  obtain ⟨v, hv⟩ : ∃ v, MvPolynomial.eval v (MvPolynomial.X ⟨0, hN⟩ * ∏ j, Q j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rw [map_mul, map_prod, MvPolynomial.eval_X] at hv
  refine ⟨v, fun h => hv (by simp [h]), fun j x hx => hv ?_⟩
  have h3 : MvPolynomial.eval v (Q j) = 0 := by
    have h4 := congrArg (MvPolynomial.eval x) (hQ j)
    rw [map_zero, MvPolynomial.aeval_def] at h4
    rw [← h4, hx]
    change MvPolynomial.eval₂ (RingHom.id k) _ _ = _
    rw [MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
    congr 1
    ext; simp
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h3, mul_zero]

lemma bilin_not_cover {k D E V : Type*} [Field k] [Infinite k] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V] [FiniteDimensional k D]
    [FiniteDimensional k E] [FiniteDimensional k V] {J : Type*} [Finite J]
    (hE : 0 < Module.finrank k E)
    (h : Module.finrank k D + Module.finrank k E ≤ Module.finrank k V)
    (B : J → D →ₗ[k] E →ₗ[k] V) : ∃ v : V, v ≠ 0 ∧ ∀ j d e, v ≠ B j d e := by
  classical
  let bD := Module.finBasis k D
  let bE := Module.finBasis k E
  let bV := Module.finBasis k V
  let Y : ∀ l : Fin (Module.finrank k E), Fin (Module.finrank k E) →
      MvPolynomial (Fin (Module.finrank k D) ⊕ {x // x ≠ l}) k := fun l b =>
    if h : b = l then 1 else MvPolynomial.X (Sum.inr ⟨b, h⟩)
  obtain ⟨v, hv0, hv⟩ := poly_not_cover (k := k) (N := Module.finrank k V) (by omega)
    (J := J × Fin (Module.finrank k E))
    (fun p => Fin (Module.finrank k D) ⊕ {x // x ≠ p.2})
    (fun p => by
      rw [Fintype.card_sum, Fintype.card_subtype_compl]
      simp; omega)
    (fun p t => ∑ a, ∑ b, MvPolynomial.C (bV.repr (B p.1 (bD a) (bE b)) t) *
      MvPolynomial.X (Sum.inl a) * Y p.2 b)
  refine ⟨bV.equivFun.symm v, (LinearEquiv.map_ne_zero_iff _).2 hv0, fun j d e hde => ?_⟩
  have hv' : v = bV.equivFun (B j d e) := by rw [← hde, LinearEquiv.apply_symm_apply]
  have he : e ≠ 0 := by
    rintro rfl
    exact hv0 (by rw [hv']; simp)
  obtain ⟨l, hl⟩ : ∃ l, bE.repr e l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact he (bE.repr.map_eq_zero_iff.1 (Finsupp.ext hcon))
  set c := bE.repr e l
  refine hv (j, l) (Sum.elim (fun a => c * bD.repr d a) (fun b => c⁻¹ * bE.repr e b)) ?_
  have hY : ∀ b, MvPolynomial.eval (Sum.elim (fun a => c * bD.repr d a)
      (fun b : {x // x ≠ l} => c⁻¹ * bE.repr e b)) (Y l b) = c⁻¹ * bE.repr e b := by
    intro b
    by_cases hb : b = l
    · subst hb; simp [Y, c, hl]
    · simp [Y, hb]
  rw [hv']
  funext t
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hY, Sum.elim_inl]
  conv_lhs => rw [← bD.sum_repr d, ← bE.sum_repr e]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Module.Basis.equivFun_apply,
    Finset.sum_apply, smul_eq_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- the dimension of a space over a division algebra is a multiple -/
lemma two_mul_le {k D V : Type*} [Field k] [AddCommGroup D] [Module k D] [AddCommGroup V]
    [Module k V] [FiniteDimensional k D] [FiniteDimensional k V] (act : D →ₗ[k] V →ₗ[k] V)
    (hinv : ∀ d, d ≠ 0 → ∃ d', ∀ v, act d' (act d v) = v)
    (hmul : ∀ d d', ∃ c, ∀ v, act d (act d' v) = act c v)
    (h : Module.finrank k D < Module.finrank k V) :
    2 * Module.finrank k D ≤ Module.finrank k V := by
  have : 0 < Module.finrank k V := by omega
  have := Module.finrank_pos_iff.1 this
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ LinearMap.range (act.flip x) := by
    by_contra hcon
    push Not at hcon
    have h1 : LinearMap.range (act.flip x) = ⊤ := Submodule.eq_top_iff'.2 hcon
    have h2 := LinearMap.finrank_range_le (act.flip x)
    rw [h1, finrank_top] at h2
    omega
  have hinj : Function.Injective ((act.flip x).coprod (act.flip y)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨d, d'⟩ h0
    simp only [LinearMap.coprod_apply, LinearMap.flip_apply] at h0
    have hd' : d' = 0 := by
      by_contra hd'
      obtain ⟨c, hc⟩ := hinv d' hd'
      obtain ⟨c', hc'⟩ := hmul c d
      apply hy
      refine ⟨-c', ?_⟩
      have h1 : act d' y = - act d x := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
      rw [← hc y, h1, map_neg (act c), hc', map_neg, LinearMap.flip_apply]
    subst hd'
    have hd : d = 0 := by
      by_contra hd
      obtain ⟨c, hc⟩ := hinv d hd
      apply hx
      rw [← hc x]
      simp at h0
      simp [h0]
    rw [hd]; rfl
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at this
  omega

lemma act_surj {k D V : Type*} [Field k] [AddCommGroup D] [Module k D] [AddCommGroup V]
    [Module k V] [FiniteDimensional k D] [FiniteDimensional k V] (act : D →ₗ[k] V →ₗ[k] V)
    (hinv : ∀ d, d ≠ 0 → ∃ d', ∀ v, act d' (act d v) = v)
    (h : Module.finrank k V ≤ Module.finrank k D) {x : V} (hx : x ≠ 0) (y : V) :
    ∃ d, act d x = y := by
  have hinj : Function.Injective (act.flip x) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hd0
    obtain ⟨c, hc⟩ := hinv d hd0
    apply hx
    rw [← hc x]
    simp only [LinearMap.flip_apply] at hd
    simp [hd]
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 hinj y


lemma indec_iff {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Indecomposable M ↔
    Nontrivial M ∧ ∀ N N' : Submodule A M, IsCompl N N' → N = ⊥ ∨ N' = ⊥ := by
  have hz : ∀ X : ModuleCat.{u} A, IsZero X ↔ Subsingleton X := fun X => ModuleCat.isZero_iff_subsingleton
  unfold Indecomposable
  rw [hz, not_subsingleton_iff_nontrivial]
  refine and_congr_right fun _ => ⟨fun h N N' hN => ?_, fun h Y Z e => ?_⟩
  · have e : M ≅ ModuleCat.of A N ⊞ ModuleCat.of A N' :=
      (N.prodEquivOfIsCompl N' hN).symm.toModuleIso ≪≫ (biprodIsoProd (.of A N) (.of A N')).symm
    refine (h _ _ e).imp (fun h => ?_) (fun h => ?_)
    · exact (Submodule.subsingleton_iff_eq_bot).1 ((hz _).1 h)
    · exact (Submodule.subsingleton_iff_eq_bot).1 ((hz _).1 h)
  · let f : M ≃ₗ[A] Y × Z := (e ≪≫ biprodIsoProd Y Z).toLinearEquiv
    have hc : IsCompl (LinearMap.ker (LinearMap.snd A Y Z ∘ₗ f.toLinearMap))
        (LinearMap.ker (LinearMap.fst A Y Z ∘ₗ f.toLinearMap)) := by
      rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
      constructor
      · intro x h1 h2
        apply f.injective
        ext
        · simpa using h2
        · simpa using h1
      · intro x
        rw [Submodule.mem_sup]
        refine ⟨f.symm ((f x).1, 0), by simp, f.symm (0, (f x).2), by simp, ?_⟩
        rw [← map_add]; simp
    refine (h _ _ hc).imp (fun h => (hz _).2 ⟨fun a b => ?_⟩) (fun h => (hz _).2 ⟨fun a b => ?_⟩)
    · have : f.symm (a - b, 0) ∈ LinearMap.ker (LinearMap.snd A Y Z ∘ₗ f.toLinearMap) := by simp
      rw [h, Submodule.mem_bot] at this
      have := congrArg Prod.fst ((LinearEquiv.map_eq_zero_iff _).1 this)
      exact sub_eq_zero.1 this
    · have : f.symm (0, a - b) ∈ LinearMap.ker (LinearMap.fst A Y Z ∘ₗ f.toLinearMap) := by simp
      rw [h, Submodule.mem_bot] at this
      have := congrArg Prod.snd ((LinearEquiv.map_eq_zero_iff _).1 this)
      exact sub_eq_zero.1 this

section
variable {A : Type u} [Ring A] {S T M M' : ModuleCat.{u} A} [IsSimpleModule A S] [IsSimpleModule A T]
  {i : S ⟶ M} {p : M ⟶ T} {w : i ≫ p = 0} {i' : S ⟶ M'} {p' : M' ⟶ T} {w' : i' ≫ p' = 0}

lemma ex_iff (h : (ShortComplex.mk i p w).ShortExact) :
    Function.Injective i.hom ∧ (∀ m, p.hom m = 0 ↔ ∃ s, i.hom s = m) ∧ Function.Surjective p.hom := by
  refine ⟨(ModuleCat.mono_iff_injective _).1 h.mono_f, ?_, (ModuleCat.epi_iff_surjective _).1 h.epi_g⟩
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact

/-- no section when the class is nonzero -/
lemma no_section (h : (ShortComplex.mk i p w).ShortExact) (hx : h.extClass ≠ 0) (s : T ⟶ M)
    (hs : IsIso (s ≫ p)) : False := by
  apply hx
  have h1 : (Ext.mk₀ (s ≫ p)).comp h.extClass (zero_add 1) = 0 := by
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
    have := h.comp_extClass
    dsimp only at this
    rw [this, Ext.comp_zero]
  have h2 : (Ext.mk₀ (inv (s ≫ p))).comp ((Ext.mk₀ (s ≫ p)).comp h.extClass (zero_add 1))
      (zero_add 1) = h.extClass := by
    rw [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp]
  rw [← h2, h1, Ext.comp_zero]

lemma key (h : (ShortComplex.mk i p w).ShortExact) (hx : h.extClass ≠ 0) (N : Submodule A M)
    (hN : ∀ s, i.hom s ∈ N → s = 0) : N = ⊥ := by
  obtain ⟨h1, h2, h3⟩ := ex_iff h
  by_contra hN0
  have hinj : Function.Injective (p.hom ∘ₗ N.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨n, hn⟩ h0
    obtain ⟨s, rfl⟩ := (h2 n).1 h0
    simp [hN s hn]
  have hne : p.hom ∘ₗ N.subtype ≠ 0 := by
    intro h0
    apply hN0
    rw [eq_bot_iff]
    intro n hn
    have := @hinj ⟨n, hn⟩ 0 (by rw [h0]; rfl)
    exact congrArg Subtype.val this
  have hsurj := LinearMap.surjective_of_ne_zero hne
  let e := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  refine no_section h hx (ModuleCat.ofHom (N.subtype ∘ₗ e.symm.toLinearMap)) ?_
  have : ModuleCat.ofHom (N.subtype ∘ₗ e.symm.toLinearMap) ≫ p = 𝟙 T := by
    ext t
    exact e.apply_symm_apply t
  rw [this]; infer_instance

lemma indec_iff_ne (h : (ShortComplex.mk i p w).ShortExact) : Indecomposable M ↔ h.extClass ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := ex_iff h
  have hS := IsSimpleModule.nontrivial A S
  have hT := IsSimpleModule.nontrivial A T
  rw [indec_iff]
  constructor
  · rintro ⟨_, hi⟩ h0
    obtain ⟨r, hr⟩ := Ext.contravariant_sequence_exact₁ h (Y := S) (Ext.mk₀ (𝟙 S)) (add_zero 1)
      (by rw [h0, Ext.zero_comp])
    obtain ⟨r, rfl⟩ := Ext.addEquiv₀.symm.surjective r
    have hr : i ≫ r = 𝟙 S := by
      apply (Ext.addEquiv₀ (X := S) (Y := S)).symm.injective
      simpa using hr
    have hr' : ∀ s, r.hom (i.hom s) = s := fun s => by
      have := congrArg (fun g => g.hom s) hr
      simpa using this
    have hcompl : IsCompl (LinearMap.range i.hom) (LinearMap.ker r.hom) := by
      rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
      constructor
      · rintro _ ⟨s, rfl⟩ h
        rw [LinearMap.mem_ker, hr'] at h
        rw [h, map_zero]
      · intro x
        rw [Submodule.mem_sup]
        refine ⟨i.hom (r.hom x), ⟨_, rfl⟩, x - i.hom (r.hom x), ?_, by abel⟩
        rw [LinearMap.mem_ker, map_sub, hr', sub_self]
    rcases hi _ _ hcompl with h | h
    · obtain ⟨s, hs⟩ := exists_ne (0 : S)
      have : i.hom s ∈ LinearMap.range i.hom := ⟨s, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hs (h1 (by rw [this, map_zero]))
    · obtain ⟨t, ht⟩ := exists_ne (0 : T)
      obtain ⟨m, rfl⟩ := h3 t
      have : m - i.hom (r.hom m) ∈ LinearMap.ker r.hom := by
        rw [LinearMap.mem_ker, map_sub, hr', sub_self]
      rw [h, Submodule.mem_bot, sub_eq_zero] at this
      exact ht ((h2 m).2 ⟨_, this.symm⟩)
  · intro hx
    refine ⟨h1.nontrivial, fun N N' hN => ?_⟩
    by_cases hc : ∀ s, i.hom s ∈ N → s = 0
    · exact Or.inl (key h hx N hc)
    · right
      push Not at hc
      obtain ⟨s, hs, hs0⟩ := hc
      have htop : N.comap i.hom = ⊤ := by
        rcases eq_bot_or_eq_top (N.comap i.hom) with h | h
        · exact absurd ((Submodule.mem_bot A).1 (h ▸ (show s ∈ N.comap i.hom from hs))) hs0
        · exact h
      refine key h hx N' fun s' hs' => ?_
      have : s' ∈ N.comap i.hom := htop ▸ Submodule.mem_top
      exact h1 ((Submodule.disjoint_def.1 hN.disjoint _ this hs').trans (map_zero _).symm)

lemma bij_of_ne {X Y : ModuleCat.{u} A} [IsSimpleModule A X] [IsSimpleModule A Y] {d : X ⟶ Y} (hd : d ≠ 0) :
    Function.Bijective d.hom :=
  LinearMap.bijective_of_ne_zero (fun h => hd (ModuleCat.hom_ext h))

lemma isIso_of_bij {X Y : ModuleCat.{u} A} {d : X ⟶ Y} (hd : Function.Bijective d.hom) : IsIso d :=
  (ConcreteCategory.isIso_iff_bijective d).2 hd

lemma iso_of_left (h : (ShortComplex.mk i p w).ShortExact) (h' : (ShortComplex.mk i' p' w').ShortExact)
    (hx : h.extClass ≠ 0) (φ : M ⟶ M') (d : S ⟶ S) (hd : d ≠ 0) (hc : i ≫ φ = d ≫ i') : IsIso φ := by
  obtain ⟨h1, h2, h3⟩ := ex_iff h
  obtain ⟨h1', h2', h3'⟩ := ex_iff h'
  have hT := IsSimpleModule.nontrivial A T
  have hb := bij_of_ne hd
  have hc' : ∀ s, φ.hom (i.hom s) = i'.hom (d.hom s) := fun s => by
    simpa using congrArg (fun g => g.hom s) hc
  have hinj : Function.Injective φ.hom := by
    rw [← LinearMap.ker_eq_bot]
    refine key h hx _ fun s hs => ?_
    rw [LinearMap.mem_ker, hc'] at hs
    exact hb.1 ((h1' (hs.trans (map_zero _).symm)).trans (map_zero _).symm)
  apply isIso_of_bij
  refine ⟨hinj, ?_⟩
  by_cases h0 : p'.hom ∘ₗ φ.hom = 0
  · exfalso
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    obtain ⟨m, rfl⟩ := h3 t
    obtain ⟨s, hs⟩ := (h2' (φ.hom m)).1 (LinearMap.congr_fun h0 m)
    obtain ⟨s, rfl⟩ := hb.2 s
    rw [← hc'] at hs
    exact ht ((h2 m).2 ⟨s, hinj hs⟩)
  · have h5 : Function.Surjective (p'.hom ∘ₗ φ.hom) := LinearMap.surjective_of_ne_zero h0
    intro m'
    obtain ⟨m, hm⟩ := h5 (p'.hom m')
    obtain ⟨s, hs⟩ := (h2' (m' - φ.hom m)).1 (by rw [map_sub, sub_eq_zero]; exact hm.symm)
    obtain ⟨s, rfl⟩ := hb.2 s
    exact ⟨i.hom s + m, by rw [map_add, hc', hs]; abel⟩

lemma iso_of_right (h : (ShortComplex.mk i p w).ShortExact) (h' : (ShortComplex.mk i' p' w').ShortExact)
    (hx : h.extClass ≠ 0) (hx' : h'.extClass ≠ 0) (φ : M' ⟶ M) (e : T ⟶ T) (he : e ≠ 0)
    (hc : φ ≫ p = p' ≫ e) : IsIso φ := by
  obtain ⟨h1, h2, h3⟩ := ex_iff h
  obtain ⟨h1', h2', h3'⟩ := ex_iff h'
  have hS := IsSimpleModule.nontrivial A S
  have hT := IsSimpleModule.nontrivial A T
  have hb := bij_of_ne he
  have hc' : ∀ m, p.hom (φ.hom m) = e.hom (p'.hom m) := fun s => by
    simpa using congrArg (fun g => g.hom s) hc
  have hr : ∀ s, i.hom s ∈ LinearMap.range φ.hom := by
    by_contra hcon
    have hbot : (LinearMap.range φ.hom).comap i.hom = ⊥ := by
      rcases eq_bot_or_eq_top ((LinearMap.range φ.hom).comap i.hom) with h | h
      · exact h
      · exact absurd (fun s => (h ▸ Submodule.mem_top : s ∈ (LinearMap.range φ.hom).comap i.hom)) hcon
    have h0 := key h hx (LinearMap.range φ.hom) (fun s hs => by
      have : s ∈ (LinearMap.range φ.hom).comap i.hom := hs
      rwa [hbot, Submodule.mem_bot] at this)
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    obtain ⟨t, rfl⟩ := hb.2 t
    obtain ⟨m, rfl⟩ := h3' t
    apply ht
    rw [← hc', LinearMap.range_eq_bot.1 h0]; simp
  apply isIso_of_bij
  constructor
  · rw [← LinearMap.ker_eq_bot]
    refine key h' hx' _ fun s hs => ?_
    by_contra hs0
    have htop : (LinearMap.ker φ.hom).comap i'.hom = ⊤ := by
      rcases eq_bot_or_eq_top ((LinearMap.ker φ.hom).comap i'.hom) with h | h
      · exact absurd ((Submodule.mem_bot A).1 (h ▸ (show s ∈ (LinearMap.ker φ.hom).comap i'.hom from hs))) hs0
      · exact h
    obtain ⟨s0, hs0⟩ := exists_ne (0 : S)
    obtain ⟨m', hm'⟩ := hr s0
    have h5 : p'.hom m' = 0 := by
      apply hb.1
      rw [← hc', hm', map_zero]
      exact (h2 _).2 ⟨_, rfl⟩
    obtain ⟨s1, rfl⟩ := (h2' m').1 h5
    have h6 : s1 ∈ (LinearMap.ker φ.hom).comap i'.hom := htop ▸ Submodule.mem_top
    have h7 : φ.hom (i'.hom s1) = 0 := h6
    exact hs0 (h1 (by rw [← hm', h7, map_zero]))
  · intro m
    obtain ⟨t, ht⟩ := hb.2 (p.hom m)
    obtain ⟨m', rfl⟩ := h3' t
    obtain ⟨s, hs⟩ := (h2 (m - φ.hom m')).1 (by rw [map_sub, sub_eq_zero, hc', ht])
    obtain ⟨m'', hm''⟩ := hr s
    exact ⟨m'' + m', by rw [map_add, hm'', hs]; abel⟩

lemma orbit (h : (ShortComplex.mk i p w).ShortExact) (h' : (ShortComplex.mk i' p' w').ShortExact)
    (hx' : h'.extClass ≠ 0) (φ : M ≅ M') : ∃ (d : S ⟶ S) (e : T ⟶ T),
      h.extClass = (Ext.mk₀ e).comp (h'.extClass.comp (Ext.mk₀ d) (add_zero 1)) (zero_add 1) := by
  obtain ⟨h1, h2, h3⟩ := ex_iff h
  have hS := IsSimpleModule.nontrivial A S
  have := h.mono_f
  have := h'.mono_f
  have := h.epi_g
  have h0 : (i ≫ φ.hom) ≫ p' = 0 := by
    by_contra h0
    have hi := isIso_of_bij (bij_of_ne h0)
    exact no_section h' hx' (inv ((i ≫ φ.hom) ≫ p') ≫ i ≫ φ.hom)
      (by rw [Category.assoc, IsIso.inv_hom_id]; infer_instance)
  let d : S ⟶ S := h'.exact.lift (i ≫ φ.hom) h0
  have hd : d ≫ i' = i ≫ φ.hom := h'.exact.lift_f _ _
  let e : T ⟶ T := h.exact.desc (φ.hom ≫ p') (by rw [← Category.assoc]; exact h0)
  have he : p ≫ e = φ.hom ≫ p' := h.exact.g_desc _ _
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_comp] at hd
    have hi : i = 0 := by
      rw [← cancel_mono φ.hom, ← hd, zero_comp]
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    exact hs (h1 (by rw [hi]; simp))
  have hdi := isIso_of_bij (bij_of_ne hd0)
  let f : ShortComplex.mk i p w ⟶ ShortComplex.mk i' p' w' :=
    { τ₁ := d, τ₂ := φ.hom, τ₃ := e, comm₁₂ := hd, comm₂₃ := he.symm }
  have hn := ShortComplex.ShortExact.extClass_naturality h h' f
  refine ⟨inv d, e, ?_⟩
  have hn' : h.extClass.comp (Ext.mk₀ d) (add_zero 1) = (Ext.mk₀ e).comp h'.extClass (zero_add 1) := hn
  rw [← Ext.comp_assoc_of_third_deg_zero, ← hn', Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    IsIso.hom_inv_id, Ext.comp_mk₀_id]
end
section
variable {A : Type u} [Ring A] {S T : ModuleCat.{u} A} [IsSimpleModule A S] [IsSimpleModule A T]

lemma fin_ext {k : Type v} [Field k] [Algebra k A] [FiniteDimensional k A] :
    Module.Finite k (Ext T S 1) ∧ Module.Finite k (S ⟶ S) ∧ Module.Finite k (T ⟶ T) := by
  have hnoeth : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hfin : ∀ X : ModuleCat.{u} A, Module.Finite A X → Module.Finite k X := fun X _ =>
    Module.Finite.trans A X
  have hhom : ∀ X Y : ModuleCat.{u} A, Module.Finite A X → Module.Finite A Y →
      Module.Finite k (X ⟶ Y) := by
    intro X Y hX hY
    have := hfin X hX
    have := hfin Y hY
    let F : (X ⟶ Y) →ₗ[k] (X →ₗ[k] Y) :=
      { toFun := fun f => f.hom.restrictScalars k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine Module.Finite.of_injective F fun f g hfg => ?_
    ext x
    exact LinearMap.congr_fun hfg x
  refine ⟨?_, hhom _ _ inferInstance inferInstance, hhom _ _ inferInstance inferInstance⟩
  have hT := IsSimpleModule.nontrivial A T
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  have hs : Function.Surjective (LinearMap.toSpanSingleton A T t) := IsSimpleModule.toSpanSingleton_surjective A ht
  have hex := LinearMap.shortExact_shortComplexKer hs
  have hsurj := precomp_extClass_surjective_of_projective_X₂ S hex 0
  have := hhom (.of A (LinearMap.ker (LinearMap.toSpanSingleton A T t))) S inferInstance inferInstance
  have : Module.Finite k (Ext (ModuleCat.of A (LinearMap.ker (LinearMap.toSpanSingleton A T t))) S 0) :=
    Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
  exact Module.Finite.of_surjective (hex.extClass.precompOfLinear k S (add_comm 1 0)) hsurj

/-- every class is realised -/
lemma realise (x : Ext T S 1) : ∃ (M : ModuleCat.{u} A) (i : S ⟶ M) (p : M ⟶ T) (w : i ≫ p = 0)
    (h : (ShortComplex.mk i p w).ShortExact), h.extClass = x := by
  have hT := IsSimpleModule.nontrivial A T
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  let π := LinearMap.toSpanSingleton A T t
  have hs : Function.Surjective π := IsSimpleModule.toSpanSingleton_surjective A ht
  have hex := LinearMap.shortExact_shortComplexKer hs
  obtain ⟨f, hf⟩ := precomp_extClass_surjective_of_projective_X₂ S hex 0 x
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective f
  let f' : LinearMap.ker π →ₗ[A] S := f.hom
  let R : Submodule A (S × A) := LinearMap.range (f'.prod (-(LinearMap.ker π).subtype))
  let i : S →ₗ[A] (S × A) ⧸ R := R.mkQ ∘ₗ LinearMap.inl A S A
  let p : (S × A) ⧸ R →ₗ[A] T := R.liftQ (π ∘ₗ LinearMap.snd A S A) (by
    rintro _ ⟨y, rfl⟩
    have := y.2
    rw [LinearMap.mem_ker] at this
    simp [this])
  have hR : ∀ (s : S) (a : A), (s, a) ∈ R ↔ ∃ y : LinearMap.ker π, f' y = s ∧ -(y : A) = a := by
    intro s a
    simp [R, LinearMap.mem_range, Prod.ext_iff]
  have hi : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have h1 : (s, (0 : A)) ∈ R := (Submodule.Quotient.mk_eq_zero R).1 hs
    obtain ⟨y, hy, hy'⟩ := (hR _ _).1 h1
    have : y = 0 := Subtype.ext (neg_eq_zero.1 hy')
    rw [← hy, this, map_zero]
  have hp : Function.Surjective p := by
    intro t'
    obtain ⟨a, ha⟩ := hs t'
    exact ⟨R.mkQ (0, a), ha⟩
  have hpi : p ∘ₗ i = 0 := by
    ext s
    change π 0 = 0
    rw [map_zero]
  have he : Function.Exact i p := by
    intro m
    constructor
    · intro hm
      obtain ⟨⟨s, a⟩, rfl⟩ := R.mkQ_surjective m
      have ha : a ∈ LinearMap.ker π := hm
      refine ⟨s + f' ⟨a, ha⟩, ?_⟩
      refine (Submodule.Quotient.eq R).2 ?_
      have : ((LinearMap.inl A S A) (s + f' ⟨a, ha⟩) - (s, a) : S × A) = (f' ⟨a, ha⟩, -a) := by
        ext <;> simp
      rw [this]
      exact (hR _ _).2 ⟨⟨a, ha⟩, rfl, rfl⟩
    · rintro ⟨s, rfl⟩
      exact LinearMap.congr_fun hpi s
  have w : ModuleCat.ofHom i ≫ ModuleCat.ofHom p = 0 := by
    rw [← ModuleCat.ofHom_comp, hpi]; rfl
  have hE : (ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) w).ShortExact :=
    ModuleCat.shortComplex_shortExact _ he hi hp
  refine ⟨.of A ((S × A) ⧸ R), ModuleCat.ofHom i, ModuleCat.ofHom p, w, hE, ?_⟩
  let g : π.shortComplexKer ⟶ ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) w :=
    { τ₁ := f
      τ₂ := ModuleCat.ofHom (R.mkQ ∘ₗ LinearMap.inr A S A)
      τ₃ := 𝟙 _
      comm₁₂ := by
        ext y
        change R.mkQ (f' y, 0) = R.mkQ (0, (y : A))
        refine (Submodule.Quotient.eq R).2 ?_
        rw [Prod.mk_sub_mk, sub_zero, zero_sub]
        exact (hR _ _).2 ⟨y, rfl, rfl⟩
      comm₂₃ := by
        ext
        change _ = _
        rfl }
  have hn := ShortComplex.ShortExact.extClass_naturality hex hE g
  rw [← hf]
  have hn' : hex.extClass.comp (Ext.mk₀ f) (add_zero 1) = (Ext.mk₀ (𝟙 T)).comp hE.extClass (zero_add 1) := hn
  rw [Ext.mk₀_id_comp] at hn'
  exact hn'.symm

lemma ext_iff_ex {M : ModuleCat.{u} A} : S_mo_316726_c2.IsLengthTwoExtension S T M ↔
    ∃ (i : S ⟶ M) (p : M ⟶ T) (w : i ≫ p = 0) (h : (ShortComplex.mk i p w).ShortExact),
      h.extClass ≠ 0 := by
  constructor
  · rintro ⟨-, hi, i, p, h1, h2, h3⟩
    have w : ModuleCat.ofHom i ≫ ModuleCat.ofHom p = 0 := by
      ext s; exact h2.apply_apply_eq_zero s
    have hE : (ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) w).ShortExact :=
      ModuleCat.shortComplex_shortExact _ h2 h1 h3
    exact ⟨_, _, w, hE, (indec_iff_ne hE).1 hi⟩
  · rintro ⟨i, p, w, h, hx⟩
    obtain ⟨h1, h2, h3⟩ := ex_iff h
    refine ⟨?_, (indec_iff_ne h).2 hx, i.hom, p.hom, h1, h2, h3⟩
    rw [Module.length_eq_add_of_exact i.hom p.hom h1 h3 h2, Module.length_eq_one, Module.length_eq_one]
    rfl

/-- `End S` acting on `Ext T S 1` -/
noncomputable def actS (k : Type v) [Field k] [Algebra k A] (S T : ModuleCat.{u} A) :
    (S ⟶ S) →ₗ[k] Ext T S 1 →ₗ[k] Ext T S 1 :=
  (Ext.bilinearCompOfLinear k T S S 1 0 1 (add_zero 1)).flip ∘ₗ (Ext.linearEquiv₀ (R := k)).symm.toLinearMap

noncomputable def actT (k : Type v) [Field k] [Algebra k A] (S T : ModuleCat.{u} A) :
    (T ⟶ T) →ₗ[k] Ext T S 1 →ₗ[k] Ext T S 1 :=
  (Ext.bilinearCompOfLinear k T T S 0 1 1 (zero_add 1)) ∘ₗ (Ext.linearEquiv₀ (R := k)).symm.toLinearMap

variable {k : Type v} [Field k] [Algebra k A]

lemma actS_apply (d : S ⟶ S) (x : Ext T S 1) : actS k S T d x = x.comp (Ext.mk₀ d) (add_zero 1) := rfl
lemma actT_apply (e : T ⟶ T) (x : Ext T S 1) : actT k S T e x = (Ext.mk₀ e).comp x (zero_add 1) := rfl

lemma actS_mul (d d' : S ⟶ S) (x : Ext T S 1) : actS k S T d (actS k S T d' x) = actS k S T (d' ≫ d) x := by
  simp only [actS_apply]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma actT_mul (d d' : T ⟶ T) (x : Ext T S 1) : actT k S T d (actT k S T d' x) = actT k S T (d ≫ d') x := by
  simp only [actT_apply]
  rw [Ext.mk₀_comp_mk₀_assoc]

lemma actS_inv (d : S ⟶ S) (hd : d ≠ 0) : ∃ d', ∀ x, actS k S T d' (actS k S T d x) = x := by
  have := isIso_of_bij (bij_of_ne hd)
  refine ⟨inv d, fun x => ?_⟩
  rw [actS_mul, IsIso.hom_inv_id, actS_apply, Ext.comp_mk₀_id]

lemma actT_inv (d : T ⟶ T) (hd : d ≠ 0) : ∃ d', ∀ x, actT k S T d' (actT k S T d x) = x := by
  have := isIso_of_bij (bij_of_ne hd)
  refine ⟨inv d, fun x => ?_⟩
  rw [actT_mul, IsIso.inv_hom_id, actT_apply, Ext.mk₀_id_comp]

theorem part1 [Infinite k] [FiniteDimensional k A] :
    (S_mo_316726_c2.isoClasses (S_mo_316726_c2.IsLengthTwoExtension S T)).Infinite ↔
        Module.finrank k (S ⟶ S) < Module.finrank k (Ext T S 1) ∧
        Module.finrank k (T ⟶ T) < Module.finrank k (Ext T S 1) := by
  obtain ⟨f1, f2, f3⟩ := fin_ext (S := S) (T := T) (k := k)
  constructor
  · intro hinf
    by_contra hcon
    apply hinf
    apply Set.Subsingleton.finite
    rintro _ ⟨M, hM, rfl⟩ _ ⟨M', hM', rfl⟩
    apply Quotient.sound
    obtain ⟨i, p, w, h, hx⟩ := ext_iff_ex.1 hM
    obtain ⟨i', p', w', h', hx'⟩ := ext_iff_ex.1 hM'
    rw [not_and_or, not_lt, not_lt] at hcon
    rcases hcon with hcon | hcon
    · obtain ⟨d, hd⟩ := act_surj (actS k S T) actS_inv hcon hx h'.extClass
      rw [actS_apply] at hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [Ext.mk₀_zero, Ext.comp_zero] at hd
        exact hx' hd.symm
      obtain ⟨φ, hφ⟩ := Ext.contravariant_sequence_exact₁ h (Y := M') (Ext.mk₀ (d ≫ i')) (add_zero 1)
        (by
          rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
          have := h'.extClass_comp
          dsimp only at this hd ⊢
          rw [hd, this])
      obtain ⟨φ, rfl⟩ := Ext.addEquiv₀.symm.surjective φ
      have hc : i ≫ φ = d ≫ i' := by
        apply (Ext.addEquiv₀ (X := S) (Y := M')).symm.injective
        simpa using hφ
      have := iso_of_left h h' hx φ d hd0 hc
      exact ⟨asIso φ⟩
    · obtain ⟨d, hd⟩ := act_surj (actT k S T) actT_inv hcon hx h'.extClass
      rw [actT_apply] at hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [Ext.mk₀_zero, Ext.zero_comp] at hd
        exact hx' hd.symm
      obtain ⟨φ, hφ⟩ := Ext.covariant_sequence_exact₃ (X := M') h (Ext.mk₀ (p' ≫ d)) (zero_add 1)
        (by
          rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
          have := h'.comp_extClass
          dsimp only at this hd ⊢
          rw [hd, this])
      obtain ⟨φ, rfl⟩ := Ext.addEquiv₀.symm.surjective φ
      have hc : φ ≫ p = p' ≫ d := by
        apply (Ext.addEquiv₀ (X := M') (Y := T)).symm.injective
        simpa using hφ
      have := iso_of_right h h' hx hx' φ d hd0 hc
      exact ⟨(asIso φ).symm⟩
  · rintro ⟨h1, h2⟩ hfin
    have h1' := two_mul_le (actS k S T) actS_inv (fun d d' => ⟨_, actS_mul d d'⟩) h1
    have h2' := two_mul_le (actT k S T) actT_inv (fun d d' => ⟨_, actT_mul d d'⟩) h2
    have hT := IsSimpleModule.nontrivial A T
    have hTT : 0 < Module.finrank k (T ⟶ T) := by
      have : Nontrivial (T ⟶ T) := ⟨𝟙 T, 0, fun h => by
        obtain ⟨t, ht⟩ := exists_ne (0 : T)
        exact ht (by simpa using congrArg (fun g => g.hom t) h)⟩
      exact Module.finrank_pos
    have : Finite (S_mo_316726_c2.isoClasses (S_mo_316726_c2.IsLengthTwoExtension S T)) := hfin
    have hrep : ∀ c : S_mo_316726_c2.isoClasses (S_mo_316726_c2.IsLengthTwoExtension S T),
        ∃ (M : ModuleCat.{u} A) (i : S ⟶ M) (p : M ⟶ T) (w : i ≫ p = 0)
          (h : (ShortComplex.mk i p w).ShortExact), h.extClass ≠ 0 ∧ Quotient.mk _ M = c.1 := by
      rintro ⟨_, M, hM, rfl⟩
      obtain ⟨i, p, w, h, hx⟩ := ext_iff_ex.1 hM
      exact ⟨M, i, p, w, h, hx, rfl⟩
    choose M i p w h hx hc using hrep
    obtain ⟨v, hv0, hv⟩ := bilin_not_cover hTT (h := (by omega :
        Module.finrank k (S ⟶ S) + Module.finrank k (T ⟶ T) ≤ Module.finrank k (Ext T S 1)))
      (fun c => (actT k S T).flip ∘ₗ (actS k S T).flip (h c).extClass)
    obtain ⟨M', i', p', w', h', hx'⟩ := realise v
    have hM' : S_mo_316726_c2.IsLengthTwoExtension S T M' :=
      ext_iff_ex.2 ⟨i', p', w', h', by rw [hx']; exact hv0⟩
    let c : S_mo_316726_c2.isoClasses (S_mo_316726_c2.IsLengthTwoExtension S T) := ⟨_, M', hM', rfl⟩
    obtain ⟨φ⟩ : IsIsomorphic M' (M c) := Quotient.exact (hc c).symm
    obtain ⟨d, e, hde⟩ := orbit h' (h c) (hx c) φ
    refine hv c d e ?_
    rw [← hx', hde]
    rfl
end
section
open S_mo_316726_c2
variable {k V : Type u} [Field k] [Fintype V] [Quiver.{u} V] {I : Ideal (PathAlgebra k V)} [I.IsTwoSided]

/-- image of a generator in the bound quiver algebra -/
noncomputable def gen (I : Ideal (PathAlgebra k V)) [I.IsTwoSided] (x : Gen V) : PathAlgebra k V ⧸ I :=
  Ideal.Quotient.mk I (RingQuot.mkAlgHom k (Rel k V) (FreeAlgebra.ι k x))

lemma gen_induction {P : PathAlgebra k V → Prop} (hc : ∀ c : k, P (algebraMap k _ c))
    (hg : ∀ x, P (RingQuot.mkAlgHom k (Rel k V) (FreeAlgebra.ι k x)))
    (hm : ∀ a b, P a → P b → P (a * b)) (ha : ∀ a b, P a → P b → P (a + b)) (a : PathAlgebra k V) : P a := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k V) a
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact hc r
  | grade1 x => exact hg x
  | mul a b h1 h2 => rw [map_mul]; exact hm _ _ h1 h2
  | add a b h1 h2 => rw [map_add]; exact ha _ _ h1 h2

lemma gen_mul_of_rel {x y : FreeAlgebra k (Gen V)} (h : Rel k V x y) :
    Ideal.Quotient.mk I (RingQuot.mkAlgHom k (Rel k V) x) = Ideal.Quotient.mk I (RingQuot.mkAlgHom k (Rel k V) y) := by
  rw [RingQuot.mkAlgHom_rel k h]

lemma g_idem (i : V) : gen I (.vertex i) * gen I (.vertex i) = gen I (.vertex i) := by
  have := gen_mul_of_rel (I := I) (Rel.idem (k := k) i)
  rwa [map_mul, map_mul] at this
lemma g_orth {i j : V} (h : i ≠ j) : gen I (.vertex i) * gen I (.vertex j) = 0 := by
  have := gen_mul_of_rel (I := I) (Rel.orth (k := k) i j h)
  rwa [map_mul, map_mul, map_zero, map_zero] at this
lemma g_sum : ∑ i : V, gen I (.vertex i) = 1 := by
  have := gen_mul_of_rel (I := I) (Rel.sum (k := k) (V := V))
  rwa [map_sum, map_sum, map_one, map_one] at this
lemma g_source {i j : V} (a : i ⟶ j) : gen I (.arrow a) * gen I (.vertex i) = gen I (.arrow a) := by
  have := gen_mul_of_rel (I := I) (Rel.source (k := k) a)
  rwa [map_mul, map_mul] at this
lemma g_target {i j : V} (a : i ⟶ j) : gen I (.vertex j) * gen I (.arrow a) = gen I (.arrow a) := by
  have := gen_mul_of_rel (I := I) (Rel.target (k := k) a)
  rwa [map_mul, map_mul] at this

variable {M M' : ModuleCat.{u} (PathAlgebra k V ⧸ I)}

lemma stable (N : Submodule k M) (h : ∀ x, ∀ n ∈ N, gen I x • n ∈ N) (a : PathAlgebra k V ⧸ I) :
    ∀ n ∈ N, a • n ∈ N := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction a using gen_induction with
  | hc c =>
    intro n hn
    have : Ideal.Quotient.mk I (algebraMap k _ c) • n = c • n := by
      rw [← algebraMap_smul (PathAlgebra k V ⧸ I) c n]; rfl
    rw [this]; exact N.smul_mem _ hn
  | hg x => exact h x
  | hm a b ha hb => intro n hn; rw [map_mul, mul_smul]; exact ha _ (hb _ hn)
  | ha a b ha hb => intro n hn; rw [map_add, add_smul]; exact N.add_mem (ha _ hn) (hb _ hn)

lemma lin_comm (f : M →ₗ[k] M') (h : ∀ x m, f (gen I x • m) = gen I x • f m) (a : PathAlgebra k V ⧸ I) :
    ∀ m, f (a • m) = a • f m := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction a using gen_induction with
  | hc c =>
    intro n
    have h1 : ∀ (X : ModuleCat.{u} (PathAlgebra k V ⧸ I)) (n : X),
        Ideal.Quotient.mk I (algebraMap k _ c) • n = c • n := by
      intro X n
      rw [← algebraMap_smul (PathAlgebra k V ⧸ I) c n]; rfl
    rw [h1, h1, map_smul]
  | hg x => exact h x
  | hm a b ha hb => intro n; rw [map_mul, mul_smul, ha, hb, mul_smul]
  | ha a b ha hb => intro n; rw [map_add, add_smul, map_add, ha, hb, add_smul]

lemma indec_use (hM : Indecomposable M) (N N' : Submodule k M) (h : ∀ x, ∀ n ∈ N, gen I x • n ∈ N)
    (h' : ∀ x, ∀ n ∈ N', gen I x • n ∈ N') (h0 : ∀ x, x ∈ N → x ∈ N' → x = 0)
    (h1 : ∀ x, ∃ a ∈ N, ∃ b ∈ N', a + b = x) : (∀ x ∈ N, x = 0) ∨ (∀ x ∈ N', x = 0) := by
  let P : Submodule (PathAlgebra k V ⧸ I) M :=
    { carrier := N, add_mem' := N.add_mem, zero_mem' := N.zero_mem
      smul_mem' := fun a n hn => stable N h a n hn }
  let P' : Submodule (PathAlgebra k V ⧸ I) M :=
    { carrier := N', add_mem' := N'.add_mem, zero_mem' := N'.zero_mem
      smul_mem' := fun a n hn => stable N' h' a n hn }
  have hc : IsCompl P P' := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
    exact ⟨h0, fun x => Submodule.mem_sup.2 (h1 x)⟩
  refine (((indec_iff M).1 hM).2 P P' hc).imp (fun h x hx => ?_) (fun h x hx => ?_)
  · have : x ∈ P := hx
    rwa [h, Submodule.mem_bot] at this
  · have : x ∈ P' := hx
    rwa [h, Submodule.mem_bot] at this

lemma g_smul_k (x : Gen V) (c : k) (m : M) : gen I x • c • m = c • gen I x • m := by
  rw [← algebraMap_smul (PathAlgebra k V ⧸ I) c m, ← algebraMap_smul (PathAlgebra k V ⧸ I) c (gen I x • m),
    ← mul_smul, ← mul_smul, Algebra.commutes]

lemma exists_arrow (hM : Indecomposable M) (h2 : Module.finrank k M = 2) :
    ∃ (i j : V) (a : i ⟶ j) (m : M), gen I (.vertex i) • m = m ∧ gen I (.arrow a) • m ≠ 0 := by
  have hnt := ((indec_iff M).1 hM).1
  suffices h : ∃ (i j : V) (a : i ⟶ j) (m : M), gen I (.arrow a) • m ≠ 0 by
    obtain ⟨i, j, a, m, h⟩ := h
    refine ⟨i, j, a, gen I (.vertex i) • m, ?_, ?_⟩
    · rw [← mul_smul, g_idem]
    · rwa [← mul_smul, g_source]
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨i, hi⟩ : ∃ i, gen I (.vertex i) • m ≠ 0 := by
    by_contra h
    push Not at h
    apply hm
    rw [← one_smul (PathAlgebra k V ⧸ I) m, ← g_sum, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => h i
  let N : Submodule k M :=
    { carrier := {m | gen I (.vertex i) • m = m}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [smul_add, ha, hb]
      zero_mem' := smul_zero _
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq] at *
        rw [g_smul_k, hx] }
  let N' : Submodule k M :=
    { carrier := {m | gen I (.vertex i) • m = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [smul_add, ha, hb, add_zero]
      zero_mem' := smul_zero _
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq] at *
        rw [g_smul_k, hx, smul_zero] }
  have hall : ∀ x : M, gen I (.vertex i) • x = x := by
    have hor : (∀ x ∈ N, x = 0) ∨ (∀ x ∈ N', x = 0) := by
      refine indec_use hM N N' ?_ ?_ ?_ ?_
      · rintro (l | a) n hn
        · by_cases hl : l = i
          · subst hl
            have hn' : gen I (.vertex l) • n = n := hn
            rwa [hn']
          · have hn' : gen I (.vertex i) • n = n := hn
            rw [← hn', ← mul_smul, g_orth hl, zero_smul]
            exact N.zero_mem
        · rw [hcon]; exact N.zero_mem
      · rintro (l | a) n hn
        · have hn' : gen I (.vertex i) • n = 0 := hn
          change _ • _ = _
          by_cases hl : l = i
          · subst hl
            rw [hn', smul_zero]
          · rw [← mul_smul, g_orth (Ne.symm hl), zero_smul]
        · rw [hcon]; exact N'.zero_mem
      · intro x h1 h2
        have h1' : gen I (.vertex i) • x = x := h1
        have h2' : gen I (.vertex i) • x = 0 := h2
        rw [← h1', h2']
      · intro x
        refine ⟨gen I (.vertex i) • x, ?_, x - gen I (.vertex i) • x, ?_, by abel⟩
        · change _ • _ • _ = _
          rw [← mul_smul, g_idem]
        · change _ • _ = _
          rw [smul_sub, ← mul_smul, g_idem, sub_self]
    rcases hor with h | h
    · refine absurd (h (gen I (.vertex i) • m) ?_) hi
      change _ • _ • _ = _
      rw [← mul_smul, g_idem]
    · intro x
      have := h (gen I (.vertex i) • x - x) (by
        change _ • _ = _
        rw [smul_sub, ← mul_smul, g_idem, sub_self])
      exact sub_eq_zero.1 this
  have hst : ∀ N : Submodule k M, ∀ x, ∀ n ∈ N, gen I x • n ∈ N := by
    rintro N (l | a) n hn
    · by_cases hl : l = i
      · subst hl; rwa [hall]
      · rw [← hall n, ← mul_smul, g_orth hl, zero_smul]
        exact N.zero_mem
    · rw [hcon]; exact N.zero_mem
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (k ∙ m)
  rcases indec_use hM _ W (hst _) (hst _) (Submodule.disjoint_def.1 hW.disjoint)
    (fun x => Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top)) with h | h
  · exact hm (h m (Submodule.mem_span_singleton_self m))
  · have hWb : W = ⊥ := (Submodule.eq_bot_iff _).2 h
    have := hW.sup_eq_top
    rw [hWb, sup_bot_eq] at this
    have h3 := finrank_span_singleton (K := k) hm
    rw [this, finrank_top, h2] at h3
    omega

instance arrow_two : (arrowIdeal k V).IsTwoSided := by
  constructor
  intro a b ha
  unfold arrowIdeal at *
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, c, r, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, j, c, r * b, mul_assoc _ _ _⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- `J ^ t • M` -/
noncomputable def L (M : ModuleCat.{u} (PathAlgebra k V ⧸ I)) (t : ℕ) : Submodule (PathAlgebra k V ⧸ I) M :=
  Submodule.span _ {y | ∃ r ∈ arrowIdeal k V ^ t, ∃ x : M, y = Ideal.Quotient.mk I r • x}

lemma L_mul {s t : ℕ} {r : PathAlgebra k V} (hr : r ∈ arrowIdeal k V ^ s) {y : M} (hy : y ∈ L M t) :
    Ideal.Quotient.mk I r • y ∈ L M (s + t) := by
  unfold L at hy
  induction hy using Submodule.span_induction generalizing r with
  | mem x hx =>
    obtain ⟨r', hr', x, rfl⟩ := hx
    refine Submodule.subset_span ⟨r * r', ?_, x, ?_⟩
    · rw [Ideal.IsTwoSided.pow_add]; exact Ideal.mul_mem_mul hr hr'
    · rw [map_mul, mul_smul]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ (hx hr) (hy hr)
  | smul c x _ hx =>
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← mul_smul, ← map_mul]
    exact hx (Ideal.mul_mem_right _ _ hr)

lemma L_zero_of (hI : IsAdmissible I) : ∃ m, L M m = ⊥ := by
  obtain ⟨-, m, -, hm⟩ := hI
  refine ⟨m, ?_⟩
  unfold L
  rw [Submodule.span_eq_bot]
  rintro _ ⟨r, hr, x, rfl⟩
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (hm hr), zero_smul]

lemma L_le (hI : IsAdmissible I) (h : L M 1 ≤ L M 2) : L M 1 = ⊥ := by
  have h1 : ∀ t, L M (t + 1) ≤ L M (t + 2) := by
    intro t
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, x, rfl⟩
    rw [Ideal.IsTwoSided.pow_add] at hr
    change _ ∈ L M (t + 2)
    refine Submodule.smul_induction_on hr (fun r hr s hs => ?_) (fun a b ha hb => ?_)
    · rw [smul_eq_mul, map_mul, mul_smul]
      exact L_mul hr (h (Submodule.subset_span ⟨s, hs, x, rfl⟩))
    · rw [map_add, add_smul]; exact Submodule.add_mem _ ha hb
  have h2 : ∀ t, L M 1 ≤ L M (t + 1) := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact ih.trans (h1 t)
  obtain ⟨m, hm⟩ := L_zero_of (M := M) hI
  have h3 : L M (m + 1) ≤ ⊥ := by
    rw [← hm]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, x, rfl⟩
    exact Submodule.subset_span ⟨r, Ideal.pow_le_pow_right (Nat.le_succ m) hr, x, rfl⟩
  exact le_bot_iff.1 ((h2 m).trans h3)

lemma L_ne_top (hI : IsAdmissible I) [Nontrivial M] : L M 1 ≠ ⊤ := by
  intro h
  have h2 : L M 1 ≤ L M 2 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, x, rfl⟩
    exact L_mul (s := 1) (t := 1) hr (h ▸ Submodule.mem_top)
  rw [L_le hI h2] at h
  exact bot_ne_top h

lemma arrow_mem {i j : V} (a : i ⟶ j) {t : ℕ} {y : M} (hy : y ∈ L M t) : gen I (.arrow a) • y ∈ L M (1 + t) := by
  refine L_mul (r := arrowElt k a) ?_ hy
  rw [Submodule.pow_one]
  exact Submodule.subset_span ⟨i, j, a, 1, (mul_one _).symm⟩

lemma arrow_mem' {i j : V} (a : i ⟶ j) (y : M) : gen I (.arrow a) • y ∈ L M 1 := by
  refine Submodule.subset_span ⟨arrowElt k a, ?_, y, rfl⟩
  rw [Submodule.pow_one]
  exact Submodule.subset_span ⟨i, j, a, 1, (mul_one _).symm⟩

open Classical in
/-- the matrix entries of the action -/
noncomputable def ent (k : Type u) [Field k] (i j : V) : Gen V → k × k × k
  | .vertex l => (if l = i then 1 else 0, 0, if l = j then 1 else 0)
  | .arrow (i := p) (j := q) _ => (0, if p = i ∧ q = j then 1 else 0, 0)

lemma normal_form (hI : IsAdmissible I) (hs : ∀ i j : V, Subsingleton (i ⟶ j)) (h2 : Module.finrank k M = 2)
    {i j : V} (a : i ⟶ j) (m : M) (hm : gen I (.vertex i) • m = m) (hn : gen I (.arrow a) • m ≠ 0) :
    LinearIndependent k ![m, gen I (.arrow a) • m] ∧
    ∀ x, gen I x • m = (ent k i j x).1 • m + (ent k i j x).2.1 • gen I (.arrow a) • m ∧
      gen I x • gen I (.arrow a) • m = (ent k i j x).2.2 • gen I (.arrow a) • m := by
  classical
  have hfd : FiniteDimensional k M := Module.finite_of_finrank_pos (by omega)
  have hnt : Nontrivial M := ⟨_, _, hn⟩
  set n := gen I (.arrow a) • m with hndef
  have hn1 : n ∈ (L M 1).restrictScalars k := arrow_mem' a m
  have hlt : (L M 1).restrictScalars k < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    exact L_ne_top (M := M) hI ((Submodule.restrictScalars_eq_top_iff _ _ _).1 h)
  have hr1 := Submodule.finrank_lt hlt.ne
  have hle21 : L M 2 ≤ L M 1 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, x, rfl⟩
    exact Submodule.subset_span ⟨r, Ideal.pow_le_pow_right (by norm_num) hr, x, rfl⟩
  have hlt2 : (L M 2).restrictScalars k < (L M 1).restrictScalars k := by
    refine lt_of_le_of_ne hle21 fun h => ?_
    have := L_le (M := M) hI (fun x hx => (h ▸ hx : x ∈ (L M 2).restrictScalars k))
    have h5 : n ∈ L M 1 := hn1
    rw [this, Submodule.mem_bot] at h5
    exact hn h5
  have hr2 := Submodule.finrank_lt_finrank_of_lt hlt2
  have h20 : (L M 2).restrictScalars k = ⊥ := by
    rw [← Submodule.finrank_eq_zero (R := k)]; omega
  have hz : ∀ y ∈ L M 2, y = 0 := fun y hy => by
    have : y ∈ (L M 2).restrictScalars k := hy
    rwa [h20, Submodule.mem_bot] at this
  have hspan : ∀ y ∈ L M 1, ∃ c : k, y = c • n := by
    have h6 : (k ∙ n) = (L M 1).restrictScalars k := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [Submodule.span_singleton_le_iff_mem]; exact hn1
      · rw [finrank_span_singleton hn]; omega
    intro y hy
    have : y ∈ (L M 1).restrictScalars k := hy
    rw [← h6, Submodule.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.symm⟩
  have hm1 : m ∉ L M 1 := fun h => hn (hz _ (arrow_mem (t := 1) a h))
  have hjn : gen I (.vertex j) • n = n := by rw [hndef, ← mul_smul, g_target]
  refine ⟨?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have hs0 : s = 0 := by
      by_contra hs0
      apply hm1
      have : m = (-(s⁻¹ * t)) • n := by
        rw [neg_smul, mul_smul, eq_neg_iff_add_eq_zero, ← smul_right_injective M hs0 |>.eq_iff]
        rw [smul_add, smul_smul s s⁻¹, mul_inv_cancel₀ hs0, one_smul, hst, smul_zero]
      rw [this]
      exact Submodule.smul_mem ((L M 1).restrictScalars k) _ hn1
    rw [hs0, zero_smul, zero_add] at hst
    exact ⟨hs0, (smul_eq_zero.1 hst).resolve_right hn⟩
  · rintro (l | @⟨p, q, b⟩)
    · constructor
      · by_cases hl : l = i
        · subst hl; simp [ent, hm]
        · rw [← hm, ← mul_smul, g_orth hl]; simp [ent, hl]
      · by_cases hl : l = j
        · subst hl; simp [ent, hjn]
        · rw [← hjn, ← mul_smul, g_orth hl]; simp [ent, hl]
    · constructor
      · by_cases hp : p = i
        · by_cases hq : q = j
          · subst hp hq
            have := (hs p q).elim b a
            subst this
            simp [ent, hndef]
          · obtain ⟨c, hc⟩ := hspan _ (arrow_mem' b m)
            have h7 : gen I (.vertex q) • gen I (.arrow b) • m = gen I (.arrow b) • m := by
              rw [← mul_smul, g_target]
            rw [← h7, hc, g_smul_k, ← hjn, ← mul_smul, g_orth hq]
            simp [ent, hq]
        · have : gen I (.arrow b) • m = 0 := by
            rw [← g_source b, mul_smul, ← hm, ← mul_smul (gen I (.vertex p)), g_orth hp, zero_smul, smul_zero]
          rw [this]; simp [ent, hp]
      · have := hz _ (arrow_mem (t := 1) b hn1)
        rw [this]; simp [ent]

lemma iso_of_same (hI : IsAdmissible I) (hs : ∀ i j : V, Subsingleton (i ⟶ j)) (h2 : Module.finrank k M = 2)
    (h2' : Module.finrank k M' = 2) {i j : V} (a : i ⟶ j) (m : M) (hm : gen I (.vertex i) • m = m)
    (hn : gen I (.arrow a) • m ≠ 0) (m' : M') (hm' : gen I (.vertex i) • m' = m')
    (hn' : gen I (.arrow a) • m' ≠ 0) : Nonempty (M ≅ M') := by
  obtain ⟨l1, e1⟩ := normal_form hI hs h2 a m hm hn
  obtain ⟨l2, e2⟩ := normal_form hI hs h2' a m' hm' hn'
  let b := basisOfLinearIndependentOfCardEqFinrank l1 (by simp [h2])
  let b' := basisOfLinearIndependentOfCardEqFinrank l2 (by simp [h2'])
  have hb0 : b 0 = m := by simp [b]
  have hb1 : b 1 = gen I (.arrow a) • m := by simp [b]
  have hb0' : b' 0 = m' := by simp [b']
  have hb1' : b' 1 = gen I (.arrow a) • m' := by simp [b']
  let f : M ≃ₗ[k] M' := b.equiv b' (Equiv.refl _)
  have f0 : f m = m' := by
    rw [← hb0, ← hb0']; exact b.equiv_apply 0 b' (Equiv.refl _)
  have f1 : f (gen I (.arrow a) • m) = gen I (.arrow a) • m' := by
    rw [← hb1, ← hb1']; exact b.equiv_apply 1 b' (Equiv.refl _)
  have hc : ∀ x v, f.toLinearMap (gen I x • v) = gen I x • f.toLinearMap v := by
    intro x v
    have hv := b.sum_repr v
    rw [Fin.sum_univ_two, hb0, hb1] at hv
    rw [← hv]
    simp only [LinearEquiv.coe_coe, smul_add, map_add, g_smul_k, map_smul, f0, f1, (e1 x).1, (e1 x).2,
      (e2 x).1, (e2 x).2]
  let F : M ≃ₗ[PathAlgebra k V ⧸ I] M' :=
    { f with map_smul' := fun a v => lin_comm f.toLinearMap hc a v }
  exact ⟨F.toModuleIso⟩

lemma finite_of_subsingleton (hI : IsAdmissible I) (hs : ∀ i j : V, Subsingleton (i ⟶ j)) :
    (isoClasses fun M : ModuleCat.{u} (PathAlgebra k V ⧸ I) =>
          Indecomposable M ∧ Module.finrank k M = 2).Finite := by
  have hf : (⋃ p : V × V, isoClasses fun M : ModuleCat.{u} (PathAlgebra k V ⧸ I) =>
      Module.finrank k M = 2 ∧ ∃ (a : p.1 ⟶ p.2) (m : M), gen I (.vertex p.1) • m = m ∧
        gen I (.arrow a) • m ≠ 0).Finite := by
    refine Set.finite_iUnion fun p => Set.Subsingleton.finite ?_
    rintro _ ⟨M, ⟨h2, a, m, hm, hn⟩, rfl⟩ _ ⟨M', ⟨h2', a', m', hm', hn'⟩, rfl⟩
    have := (hs p.1 p.2).elim a' a
    subst this
    exact Quotient.sound (iso_of_same hI hs h2 h2' a' m hm hn m' hm' hn')
  refine hf.subset ?_
  rintro _ ⟨M, ⟨hM, h2⟩, rfl⟩
  obtain ⟨i, j, a, m, hm, hn⟩ := exists_arrow hM h2
  exact Set.mem_iUnion.2 ⟨(i, j), M, ⟨h2, a, m, hm, hn⟩, rfl⟩
end
section
open S_mo_316726_c2
variable {k V : Type u} [Field k] [Fintype V] [Quiver.{u} V] {I : Ideal (PathAlgebra k V)} [I.IsTwoSided]

/-- `(x, y) ↦ (α x, β x + γ y)` -/
def low (α β γ : k) : Module.End k (k × k) where
  toFun v := (α * v.1, β * v.1 + γ * v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

lemma low_apply (α β γ : k) (v : k × k) : low α β γ v = (α * v.1, β * v.1 + γ * v.2) := rfl

open Classical in
/-- the arrow `a` acts by `l`, the arrow `b` by `1`, every other arrow by `0` -/
noncomputable def chi {i j : V} (a b : i ⟶ j) (l : k) {p q : V} (c : p ⟶ q) : k :=
  if (⟨p, q, c⟩ : Σ p q : V, (p ⟶ q)) = ⟨i, j, a⟩ then l
  else if (⟨p, q, c⟩ : Σ p q : V, (p ⟶ q)) = ⟨i, j, b⟩ then 1 else 0

lemma chi_ne {i j : V} {a b : i ⟶ j} {l : k} {p q : V} {c : p ⟶ q} (h : chi a b l c ≠ 0) : p = i ∧ q = j := by
  unfold chi at h
  split_ifs at h with h1 h2
  · injection h1 with h1 h2
    subst h1
    have := eq_of_heq h2
    injection this with h3 h4
    exact ⟨rfl, h3⟩
  · injection h2 with h1 h2
    subst h1
    have := eq_of_heq h2
    injection this with h3 h4
    exact ⟨rfl, h3⟩
  · exact absurd rfl h

lemma chi_a {i j : V} (a b : i ⟶ j) (l : k) : chi a b l a = l := by simp [chi]
lemma chi_b {i j : V} {a b : i ⟶ j} (h : a ≠ b) (l : k) : chi a b l b = 1 := by
  have : ¬ b = a := fun h' => h h'.symm
  simp [chi, this]

open Classical in
noncomputable def act0 {i j : V} (a b : i ⟶ j) (l : k) : Gen V → Module.End k (k × k)
  | .vertex p => low (if p = i then 1 else 0) 0 (if p = j then 1 else 0)
  | .arrow c => low 0 (chi a b l c) 0

lemma low_mul (α β γ α' β' γ' : k) : low α β γ * low α' β' γ' = low (α * α') (β * α' + γ * β') (γ * γ') := by
  ext <;> simp [low_apply] <;> ring

noncomputable def act1 {i j : V} (a b : i ⟶ j) (l : k) : PathAlgebra k V →ₐ[k] Module.End k (k × k) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (act0 a b l), by
    classical
    intro x y h
    induction h with
    | idem p =>
      rw [map_mul, FreeAlgebra.lift_ι_apply]
      simp only [act0, low_mul]
      split_ifs <;> simp
    | orth p q h =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_zero]
      simp only [act0, low_mul]
      have h1 : (if p = i then (1 : k) else 0) * (if q = i then 1 else 0) = 0 := by
        split_ifs with h1 h2 <;> simp
        exact h (h1.trans h2.symm)
      have h2 : (if p = j then (1 : k) else 0) * (if q = j then 1 else 0) = 0 := by
        split_ifs with h1 h2 <;> simp
        exact h (h1.trans h2.symm)
      rw [h1, h2]
      ext <;> simp [low_apply]
    | sum =>
      rw [map_sum, map_one]
      simp only [FreeAlgebra.lift_ι_apply, act0]
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.sum_apply]
      ext
      · rw [Prod.fst_sum]; simp [low_apply]
      · rw [Prod.snd_sum]; simp [low_apply]
    | @source p q c =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      simp only [act0, low_mul]
      by_cases hc : chi a b l c = 0
      · simp [hc]
      · simp [(chi_ne hc).1]
    | @target p q c =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      simp only [act0, low_mul]
      by_cases hc : chi a b l c = 0
      · simp [hc]
      · simp [(chi_ne hc).2]⟩

lemma act1_gen {i j : V} (a b : i ⟶ j) (l : k) (x : Gen V) :
    act1 a b l (RingQuot.mkAlgHom k (Rel k V) (FreeAlgebra.ι k x)) = act0 a b l x := by
  unfold act1
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

lemma act1_low {i j : V} (a b : i ⟶ j) (l : k) (r : PathAlgebra k V) :
    ∃ α β γ, act1 a b l r = low α β γ := by
  induction r using gen_induction with
  | hc c =>
    refine ⟨c, 0, c, ?_⟩
    rw [AlgHom.commutes]
    ext <;> simp [low_apply, Module.algebraMap_end_apply]
  | hg x =>
    rw [act1_gen]
    cases x with
    | vertex p => exact ⟨_, _, _, rfl⟩
    | arrow c => exact ⟨_, _, _, rfl⟩
  | hm r s hr hs =>
    obtain ⟨_, _, _, h1⟩ := hr
    obtain ⟨_, _, _, h2⟩ := hs
    exact ⟨_, _, _, by rw [map_mul, h1, h2, low_mul]⟩
  | ha r s hr hs =>
    obtain ⟨α, β, γ, h1⟩ := hr
    obtain ⟨α', β', γ', h2⟩ := hs
    refine ⟨α + α', β + β', γ + γ', ?_⟩
    rw [map_add, h1, h2]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.add_apply]
    ext <;> simp [low_apply] <;> ring

lemma act1_J {i j : V} (a b : i ⟶ j) (l : k) (r : PathAlgebra k V) (hr : r ∈ arrowIdeal k V) :
    ∃ β, act1 a b l r = low 0 β 0 := by
  unfold arrowIdeal at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, c, s, rfl⟩ := hx
    obtain ⟨α, β, γ, h⟩ := act1_low a b l s
    refine ⟨chi a b l c * α, ?_⟩
    rw [map_mul, h, arrowElt, act1_gen]
    simp only [act0, low_mul]
    simp
  | zero => exact ⟨0, by rw [map_zero]; ext <;> simp [low_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, h1⟩ := hx
    obtain ⟨β', h2⟩ := hy
    refine ⟨β + β', ?_⟩
    rw [map_add, h1, h2]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.add_apply]
    ext <;> simp [low_apply] <;> ring
  | smul c x _ hx =>
    obtain ⟨β, h1⟩ := hx
    obtain ⟨α', β', γ', h⟩ := act1_low a b l c
    refine ⟨γ' * β, ?_⟩
    rw [smul_eq_mul, map_mul, h1, h, low_mul]
    simp

lemma act1_J2 {i j : V} (a b : i ⟶ j) (l : k) (r : PathAlgebra k V) (hr : r ∈ arrowIdeal k V ^ 2) :
    act1 a b l r = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hr
  refine Submodule.smul_induction_on hr (fun r hr s hs => ?_) (fun x y hx hy => ?_)
  · obtain ⟨β, h1⟩ := act1_J a b l r hr
    obtain ⟨β', h2⟩ := act1_J a b l s hs
    rw [smul_eq_mul, map_mul, h1, h2, low_mul]
    ext <;> simp [low_apply]
  · rw [map_add, hx, hy, add_zero]

noncomputable def act2 (hI : IsAdmissible I) {i j : V} (a b : i ⟶ j) (l : k) :
    (PathAlgebra k V ⧸ I) →ₐ[k] Module.End k (k × k) :=
  Ideal.Quotient.liftₐ I (act1 a b l) (fun r hr => act1_J2 a b l r (hI.1 hr))

lemma act2_gen (hI : IsAdmissible I) {i j : V} (a b : i ⟶ j) (l : k) (x : Gen V) :
    act2 hI a b l (gen I x) = act0 a b l x := act1_gen a b l x

/-- the module `k × k` where `a` acts by `l` and `b` by `1` -/
noncomputable def Nmod (hI : IsAdmissible I) {i j : V} (a b : i ⟶ j) (l : k) :
    ModuleCat.{u} (PathAlgebra k V ⧸ I) :=
  @ModuleCat.of _ _ (k × k) _ (Module.compHom (k × k) (act2 hI a b l).toRingHom)

noncomputable def toN (hI : IsAdmissible I) {i j : V} (a b : i ⟶ j) (l : k) : (k × k) ≃+ Nmod hI a b l :=
  AddEquiv.refl (k × k)

lemma smul_toN (hI : IsAdmissible I) {i j : V} (a b : i ⟶ j) (l : k) (r : PathAlgebra k V ⧸ I) (v : k × k) :
    r • toN hI a b l v = toN hI a b l (act2 hI a b l r v) := rfl

lemma ksmul_toN (hI : IsAdmissible I) {i j : V} (a b : i ⟶ j) (l : k) (c : k) (v : k × k) :
    algebraMap k (PathAlgebra k V ⧸ I) c • toN hI a b l v = toN hI a b l (c • v) := by
  rw [smul_toN, AlgHom.commutes, Module.algebraMap_end_apply]

lemma finrank_N (hI : IsAdmissible I) {i j : V} (a b : i ⟶ j) (l : k) :
    Module.finrank k (Nmod hI a b l) = 2 := by
  let e : (k × k) ≃ₗ[k] Nmod hI a b l :=
    { toN hI a b l with
      map_smul' := fun c v => by
        change toN hI a b l (c • v) = c • toN hI a b l v
        rw [← ksmul_toN, algebraMap_smul] }
  rw [← e.finrank_eq]; simp

lemma indec_N (hI : IsAdmissible I) {i j : V} {a b : i ⟶ j} (hab : a ≠ b) (l : k) :
    Indecomposable (Nmod hI a b l) := by
  rw [indec_iff]
  have hb : ∀ v : k × k, gen I (.arrow b) • toN hI a b l v = toN hI a b l (0, v.1) := by
    intro v
    rw [smul_toN, act2_gen]
    simp [act0, low_apply, chi_b hab]
  have key : ∀ (N : Submodule (PathAlgebra k V ⧸ I) (Nmod hI a b l)) (v : k × k),
      toN hI a b l v ∈ N → v.1 ≠ 0 → N = ⊤ := by
    intro N v hv h0
    rw [Submodule.eq_top_iff']
    intro w
    obtain ⟨w, rfl⟩ := (toN hI a b l).surjective w
    have h1 := N.smul_mem (gen I (.arrow b)) hv
    rw [hb] at h1
    have h2 := N.smul_mem (algebraMap k _ (w.1 / v.1)) hv
    have h3 := N.smul_mem (algebraMap k _ ((w.2 - w.1 / v.1 * v.2) / v.1)) h1
    rw [ksmul_toN] at h2 h3
    have h4 := N.add_mem h2 h3
    rw [← map_add] at h4
    convert h4 using 2
    ext
    · simp [h0]
    · simp [h0]
  constructor
  · exact (toN hI a b l).injective.nontrivial
  · intro N N' hN
    have h1 : toN hI a b l (1, 0) ∈ N ⊔ N' := hN.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, u', hu', huu⟩ := Submodule.mem_sup.1 h1
    obtain ⟨u, rfl⟩ := (toN hI a b l).surjective u
    obtain ⟨u', rfl⟩ := (toN hI a b l).surjective u'
    rw [← map_add] at huu
    have h2 := congrArg Prod.fst ((toN hI a b l).injective huu)
    by_cases h0 : u.1 = 0
    · left
      have h3 : u'.1 ≠ 0 := by
        intro h3; simp [h0, h3] at h2
      have := hN.inf_eq_bot
      rwa [key N' u' hu' h3, inf_top_eq] at this
    · right
      have := hN.inf_eq_bot
      rwa [key N u hu h0, top_inf_eq] at this

lemma infinite_of [Infinite k] (hI : IsAdmissible I) {i j : V} {a b : i ⟶ j} (hab : a ≠ b) :
    (isoClasses fun M : ModuleCat.{u} (PathAlgebra k V ⧸ I) =>
          Indecomposable M ∧ Module.finrank k M = 2).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun l : k => Quotient.mk (isIsomorphicSetoid _) (Nmod hI a b l)) ?_
    (fun l => ⟨_, ⟨indec_N hI hab l, finrank_N hI a b l⟩, rfl⟩)
  intro l l' hll
  obtain ⟨φ⟩ : IsIsomorphic (Nmod hI a b l) (Nmod hI a b l') := Quotient.exact hll
  let F := φ.toLinearEquiv
  let z : PathAlgebra k V ⧸ I := gen I (.arrow a) - algebraMap k _ l * gen I (.arrow b)
  have hz : ∀ (s : k) (v : k × k), z • toN hI a b s v = toN hI a b s (0, (s - l) * v.1) := by
    intro s v
    rw [smul_toN]
    congr 1
    simp only [z, map_sub, map_mul, act2_gen, AlgHom.commutes, act0, LinearMap.sub_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, low_apply, chi_a, chi_b hab]
    ext <;> simp <;> ring
  obtain ⟨w, hw⟩ := F.surjective (toN hI a b l' (1, 0))
  obtain ⟨w, rfl⟩ := (toN hI a b l).surjective w
  have h1 : z • F (toN hI a b l w) = 0 := by
    rw [← map_smul, hz, sub_self, zero_mul]
    have : toN hI a b l (0, 0) = 0 := map_zero _
    rw [this, map_zero]
  rw [hw, hz] at h1
  have h2 := congrArg Prod.snd ((toN hI a b l').injective (h1.trans (map_zero _).symm))
  simp at h2
  exact (sub_eq_zero.1 h2).symm
end
end OMA.P_mo_316726_c2

theorem OMA.solution : type_of% @OMA.S_mo_316726_c2.main := by
  refine ⟨?_, ?_⟩
  · intro k A _ _ _ _ _ S T _ _
    exact OMA.P_mo_316726_c2.part1
  · intro k V _ _ _ _ _ I _ hI
    refine ⟨fun hf i j => ⟨fun a b => ?_⟩, OMA.P_mo_316726_c2.finite_of_subsingleton hI⟩
    by_contra hab
    exact OMA.P_mo_316726_c2.infinite_of hI hab hf
