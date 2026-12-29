import OMAStatements.S_mo_337397_c2

namespace OMA.P_mo_337397_c2

open OMA.S_mo_337397_c2 Module

/-- If the column space is free, the row space has at most its rank. -/
lemma row_le_col {S : Type} [CommRing S] [Nontrivial S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) S)
    [Module.Free S (colSpace A)] :
    finrank S (rowSpace A) ≤ finrank S (colSpace A) := by
  have hc : ∀ j, A.col j ∈ colSpace A := fun j => Submodule.subset_span ⟨j, rfl⟩
  have : Module.Finite S (colSpace A) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
  let F : Module.Dual S (colSpace A) →ₗ[S] (Fin m → S) :=
    LinearMap.pi fun j => LinearMap.applyₗ (⟨A.col j, hc j⟩ : colSpace A)
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    ext ⟨x, hx⟩
    change φ ⟨x, hx⟩ = 0
    refine Submodule.span_induction (p := fun x hx => φ ⟨x, hx⟩ = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact congrFun hφ j
    · exact map_zero φ
    · intro x y hx hy h1 h2
      have := map_add φ ⟨x, hx⟩ ⟨y, hy⟩
      rw [h1, h2, add_zero] at this
      exact this
    · intro a x hx h1
      have := map_smul φ a ⟨x, hx⟩
      rw [h1, smul_zero] at this
      exact this
  have hle : rowSpace A ≤ LinearMap.range F := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(LinearMap.proj i).comp (colSpace A).subtype, rfl⟩
  let b := Module.Free.chooseBasis S (colSpace A)
  calc finrank S (rowSpace A) ≤ finrank S (LinearMap.range F) := Submodule.finrank_mono hle
    _ = finrank S (Module.Dual S (colSpace A)) := LinearMap.finrank_range_of_inj hF
    _ = finrank S (colSpace A) := by
      classical exact (LinearEquiv.finrank_eq b.toDualEquiv).symm

lemma row_transpose {S : Type} [CommRing S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) S) :
    rowSpace A.transpose = colSpace A := rfl

lemma col_transpose {S : Type} [CommRing S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) S) :
    colSpace A.transpose = rowSpace A := rfl

lemma row_eq_col {S : Type} [CommRing S] [Nontrivial S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) S)
    (h1 : Module.Free S (rowSpace A)) (h2 : Module.Free S (colSpace A)) :
    finrank S (rowSpace A) = finrank S (colSpace A) :=
  le_antisymm (row_le_col A) (by
    have : Module.Free S (colSpace A.transpose) := h1
    exact row_le_col A.transpose)

/-- Localising the row space gives the row space of the localised matrix. -/
lemma exists_equiv {R : Type} [CommRing R] (p : Submonoid R) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization p S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) R)
    {N : Type} [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    (g : rowSpace A →ₗ[R] N) [IsLocalizedModule p g] :
    Nonempty (N ≃ₗ[S] rowSpace (A.map (algebraMap R S))) := by
  let f : (Fin m → R) →ₗ[R] (Fin m → S) :=
    .pi fun i => (Algebra.linearMap R S) ∘ₗ .proj i
  have : IsLocalizedModule p f := inferInstance
  have h : (rowSpace A).localized' S p f = rowSpace (A.map (algebraMap R S)) := by
    unfold rowSpace
    rw [Submodule.localized'_span, ← Set.range_comp]
    rfl
  let e : N ≃ₗ[R] (rowSpace A).localized' S p f :=
    IsLocalizedModule.linearEquiv p g ((rowSpace A).toLocalized' S p f)
  exact ⟨(e.extendScalarsOfIsLocalization p S).trans (LinearEquiv.ofEq _ _ h)⟩

lemma part1 (R : Type) [CommRing R] (n m : ℕ) (A : Matrix (Fin n) (Fin m) R)
    (h1 : Module.Projective R (rowSpace A)) (h2 : Module.Projective R (colSpace A))
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (rowSpace A) p = Module.rankAtStalk (colSpace A) p := by
  let S := Localization.AtPrime p.asIdeal
  obtain ⟨e1⟩ := exists_equiv p.asIdeal.primeCompl S A
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (rowSpace A))
  obtain ⟨e2⟩ := exists_equiv p.asIdeal.primeCompl S A.transpose
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (rowSpace A.transpose))
  have g1 : Module.Flat S (LocalizedModule p.asIdeal.primeCompl (rowSpace A)) := inferInstance
  have g2 : Module.Flat S (LocalizedModule p.asIdeal.primeCompl (rowSpace A.transpose)) :=
    inferInstanceAs (Module.Flat S (LocalizedModule p.asIdeal.primeCompl (colSpace A)))
  have g3 := Module.Flat.of_linearEquiv e1.symm
  have g4 := Module.Flat.of_linearEquiv e2.symm
  have k1 : Module.Finite S (rowSpace (A.map (algebraMap R S))) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
  have k2 : Module.Finite S (rowSpace (A.transpose.map (algebraMap R S))) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
  have f1 : Module.Free S (rowSpace (A.map (algebraMap R S))) :=
    Module.free_of_flat_of_isLocalRing
  have f2 : Module.Free S (rowSpace (A.transpose.map (algebraMap R S))) :=
    Module.free_of_flat_of_isLocalRing
  have := row_eq_col (A.map (algebraMap R S)) f1 f2
  exact e1.finrank_eq.trans (this.trans e2.finrank_eq.symm)

open TensorProduct in
lemma part2 (R : Type) [CommRing R] [IsDomain R] (n m : ℕ) (A : Matrix (Fin n) (Fin m) R) :
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] rowSpace A) =
      Module.finrank (FractionRing R) (FractionRing R ⊗[R] colSpace A) := by
  obtain ⟨e1⟩ := exists_equiv (nonZeroDivisors R) (FractionRing R) A
    (TensorProduct.mk R (FractionRing R) (rowSpace A) 1)
  obtain ⟨e2⟩ := exists_equiv (nonZeroDivisors R) (FractionRing R) A.transpose
    (TensorProduct.mk R (FractionRing R) (rowSpace A.transpose) 1)
  have := row_eq_col (A.map (algebraMap R (FractionRing R))) inferInstance inferInstance
  exact e1.finrank_eq.trans (this.trans e2.finrank_eq.symm)

open PowerSeries in
lemma part3 : ¬ (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (n m : ℕ)
    (A : Matrix (Fin n) (Fin m) R), (rowSpace A).spanFinrank = (colSpace A).spanFinrank) := by
  intro h
  let a : PowerSeries (PowerSeries ℚ) := C X
  let A : Matrix (Fin 1) (Fin 2) (PowerSeries (PowerSeries ℚ)) := !![a, X]
  have h := h (PowerSeries (PowerSeries ℚ)) 1 2 A
  have hr : (rowSpace A).spanFinrank = 1 := by
    have : rowSpace A = Submodule.span _ {A.row 0} := by
      unfold rowSpace
      rw [Set.range_unique]
      rfl
    rw [this]
    refine Submodule.spanFinrank_singleton fun h0 => ?_
    exact PowerSeries.X_ne_zero (R := PowerSeries ℚ) (congrFun h0 1)
  have hfg : (colSpace A).FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨s, hs, hsp⟩ := hfg.exists_span_finset_card_eq_spanFinrank
  rw [← h, hr, Finset.card_eq_one] at hs
  obtain ⟨v, rfl⟩ := hs
  rw [Finset.coe_singleton] at hsp
  have hv : v ∈ colSpace A := hsp ▸ Submodule.mem_span_singleton_self v
  have h0 : A.col 0 ∈ colSpace A := Submodule.subset_span ⟨0, rfl⟩
  have h1 : A.col 1 ∈ colSpace A := Submodule.subset_span ⟨1, rfl⟩
  rw [← hsp, Submodule.mem_span_singleton] at h0 h1
  obtain ⟨c, hc⟩ := h0
  obtain ⟨d, hd⟩ := h1
  have hc : c * v 0 = C X := congrFun hc 0
  have hd : d * v 0 = X := congrFun hd 0
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
  have hw : w 0 * C X + w 1 * X = v 0 := by
    have := congrFun hw 0
    rw [Fin.sum_univ_two] at this
    exact this
  have e1 := congrArg (coeff 0) hc
  have e2 := congrArg (coeff 0) hd
  have e3 := congrArg (coeff 1) hd
  have e4 := congrArg (coeff 0) hw
  simp only [coeff_zero_eq_constantCoeff, map_mul, map_add, constantCoeff_C, constantCoeff_X,
    mul_zero, add_zero] at e1 e2 e4
  have hg : constantCoeff (v 0) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e1
    exact PowerSeries.X_ne_zero e1.symm
  have hd0 : constantCoeff d = 0 := (mul_eq_zero.1 e2).resolve_right hg
  rw [coeff_one_mul, coeff_one_X, hd0, mul_zero, add_zero, ← e4] at e3
  have := congrArg constantCoeff e3
  simp at this

end OMA.P_mo_337397_c2

theorem OMA.solution : type_of% @OMA.S_mo_337397_c2.main :=
  ⟨fun R _ n m A h1 h2 p => OMA.P_mo_337397_c2.part1 R n m A h1 h2 p,
    fun R _ _ n m A => OMA.P_mo_337397_c2.part2 R n m A, OMA.P_mo_337397_c2.part3⟩
