import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H2_R1
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H2.R1.H3.lean
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/
instance mvDom {σ R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _

section
-- variables
open IsLocalRing
theorem MvPowerSeries.mem_maximalIdeal_iff_constantCoeff {R σ : Type*} [CommRing R] [IsLocalRing R]
    {φ : MvPowerSeries σ R} :
    φ ∈ maximalIdeal (MvPowerSeries σ R) ↔ MvPowerSeries.constantCoeff φ ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    ← mem_nonunits_iff, ← mem_maximalIdeal]
theorem MvPowerSeries.ker_constantCoeff_fin_eq_span_range_X (n : ℕ) (R : Type*) [CommRing R] :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := R)) =
      Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n))) := by
  induction n generalizing R with
  | zero =>
    refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
    rw [RingHom.mem_ker] at hφ
    have h0 : φ = 0 := (MvPowerSeries.isEmptyEquiv (Fin 0) R).injective (by simpa using hφ)
    exact h0 ▸ zero_mem _
  | succ n ih =>
    refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [RingHom.mem_ker] at hφ
      let e := MvPowerSeries.finSuccEquiv R n
      let f : PowerSeries (MvPowerSeries (Fin n) R) := e φ
      let f0 : MvPowerSeries (Fin n) R := PowerSeries.constantCoeff f
      have hf_ker : f - PowerSeries.C f0 ∈ RingHom.ker PowerSeries.constantCoeff := by
        rw [RingHom.mem_ker, map_sub, PowerSeries.constantCoeff_C, sub_self]
      rw [RingHom.mem_ker, ← PowerSeries.X_dvd_iff] at hf_ker
      obtain ⟨g, hg⟩ := hf_ker
      have hf0_eq : f0 = PowerSeries.coeff 0 (e φ) :=
        congrFun PowerSeries.coeff_zero_eq_constantCoeff.symm (e φ)
      have hf0_const : MvPowerSeries.constantCoeff f0 = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hf0_eq,
          MvPowerSeries.coeff_coeff_finSuccEquiv, Finsupp.cons_zero_zero,
          MvPowerSeries.coeff_zero_eq_constantCoeff, hφ]
      have hf0_mem : f0 ∈ Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n))) :=
        ih R ▸ RingHom.mem_ker.mpr hf0_const
      have hφ_decomp : φ = MvPowerSeries.X 0 * e.symm g + e.symm (PowerSeries.C f0) := by
        apply e.injective
        rw [map_add, map_mul, MvPowerSeries.finSuccEquiv_X_zero, e.apply_symm_apply,
          e.apply_symm_apply]
        exact eq_add_of_sub_eq hg
      rw [hφ_decomp]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)) ?_
      have hC_mem : e.symm (PowerSeries.C f0) ∈
          (Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n)))).map
            (e.symm.toRingHom.comp PowerSeries.C) :=
        Ideal.mem_map_of_mem _ hf0_mem
      rw [Ideal.map_span] at hC_mem
      refine Ideal.span_mono ?_ hC_mem
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨j.succ, ?_⟩
      apply e.injective
      simp [e]
    · rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
theorem MvPowerSeries.ker_constantCoeff_eq_span_range_X (R σ : Type*) [CommRing R] [Finite σ] :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) =
      Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := σ))) := by
  cases nonempty_fintype σ
  let e := Fintype.equivFin σ
  refine le_antisymm (fun φ hφ ↦ ?_)
    (Ideal.span_le.mpr fun _ hx ↦ by rcases hx with ⟨i, rfl⟩; simp [RingHom.mem_ker])
  rw [RingHom.mem_ker] at hφ
  let eqv := MvPowerSeries.renameEquiv R e
  have hφ' : eqv φ ∈ RingHom.ker
      (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card σ)) (R := R)) := by
    rw [RingHom.mem_ker]
    simpa [eqv] using hφ
  rw [MvPowerSeries.ker_constantCoeff_fin_eq_span_range_X] at hφ'
  have hmap : φ ∈ (Ideal.span
      (Set.range (MvPowerSeries.X (R := R) (σ := Fin (Fintype.card σ))))).map
      eqv.symm.toRingHom :=
    eqv.symm_apply_apply φ ▸ Ideal.mem_map_of_mem eqv.symm.toRingHom hφ'
  rw [Ideal.map_span] at hmap
  refine Ideal.span_mono ?_ hmap
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨e.symm j, by simp [eqv]⟩
theorem MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X (R σ : Type*) [CommRing R] [IsLocalRing R]
    [Finite σ] :
    maximalIdeal (MvPowerSeries σ R) =
      (maximalIdeal R).map (MvPowerSeries.C (σ := σ) (R := R)) ⊔
        Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := σ))) := by
  refine le_antisymm (fun φ hφ ↦ ?_) (sup_le ?_ ?_)
  · have hc : MvPowerSeries.constantCoeff φ ∈ maximalIdeal R :=
      MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hφ
    have h1 : MvPowerSeries.C (σ := σ) (MvPowerSeries.constantCoeff φ) ∈
        (maximalIdeal R).map (MvPowerSeries.C (σ := σ) (R := R)) :=
      Ideal.mem_map_of_mem _ hc
    have h2 : φ - MvPowerSeries.C (σ := σ) (MvPowerSeries.constantCoeff φ) ∈
        Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := σ))) := by
      rw [← MvPowerSeries.ker_constantCoeff_eq_span_range_X, RingHom.mem_ker, map_sub,
        MvPowerSeries.constantCoeff_C, sub_self]
    rw [(add_sub_cancel (MvPowerSeries.C (σ := σ) (MvPowerSeries.constantCoeff φ)) φ).symm]
    exact Submodule.add_mem_sup h1 h2
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff,
      MvPowerSeries.constantCoeff_C]
    exact hr
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine SetLike.mem_coe.mpr ?_
    rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact zero_mem _
theorem MvPowerSeries.maximalIdeal_eq_span_range_X (k σ : Type*) [Field k] [Finite σ] :
    maximalIdeal (MvPowerSeries σ k) =
      Ideal.span (Set.range (MvPowerSeries.X (R := k) (σ := σ))) := by
  rw [MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X, maximalIdeal_eq_bot, Ideal.map_bot,
    bot_sup_eq]
end

namespace EqualNorm
open IsLocalRing Module
open scoped nonZeroDivisors
universe u
private noncomputable def ratHomOfCharZeroResidue (R : Type u) [CommRing R] [IsLocalRing R]
    [CharZero (ResidueField R)] : ℚ →+* R := by
  classical
  have hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R) := fun n hn ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact Nat.cast_ne_zero.mpr hn
  let invDen (q : ℚ) : R := ((hunit_nat q.den q.den_nz).unit⁻¹ : Rˣ)
  have hmul_den : ∀ q : ℚ, ((q.num : R) * invDen q) * (q.den : R) = (q.num : R) := fun q ↦ by
    dsimp only [invDen]
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  exact
    { toFun := fun q ↦ (q.num : R) * invDen q
      map_one' := by simp [invDen]
      map_zero' := by simp
      map_mul' q₁ q₂ := by
        have hu : IsUnit ((q₁.den : R) * q₂.den * (q₁ * q₂).den) :=
          ((hunit_nat _ q₁.den_nz).mul (hunit_nat _ q₂.den_nz)).mul
            (hunit_nat _ (q₁ * q₂).den_nz)
        apply hu.mul_right_cancel
        have hint : ((q₁ * q₂).num : ℤ) * q₁.den * q₂.den =
            q₁.num * q₂.num * (q₁ * q₂).den := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          have h1 := Rat.mul_den_eq_num (q := q₁)
          have h2 := Rat.mul_den_eq_num (q := q₂)
          have h3 := Rat.mul_den_eq_num (q := q₁ * q₂)
          calc ((q₁ * q₂).num : ℚ) * q₁.den * q₂.den
              = ((q₁ * q₂ : ℚ) * (q₁ * q₂).den) * q₁.den * q₂.den := by rw [h3]
            _ = (q₁ * q₁.den) * (q₂ * q₂.den) * (q₁ * q₂).den := by ring
            _ = (q₁.num : ℚ) * q₂.num * (q₁ * q₂).den := by rw [h1, h2]
        have hcast := congrArg (Int.cast (R := R)) hint
        push_cast at hcast
        calc ((q₁ * q₂).num : R) * invDen (q₁ * q₂) *
              ((q₁.den : R) * q₂.den * (q₁ * q₂).den)
            = (((q₁ * q₂).num : R) * invDen (q₁ * q₂) * (q₁ * q₂).den) *
                (q₁.den : R) * q₂.den := by ring
          _ = ((q₁ * q₂).num : R) * (q₁.den : R) * q₂.den := by rw [hmul_den]
          _ = (q₁.num : R) * q₂.num * (q₁ * q₂).den := hcast
          _ = ((q₁.num : R) * invDen q₁ * (q₁.den : R)) *
                ((q₂.num : R) * invDen q₂ * (q₂.den : R)) * (q₁ * q₂).den := by
              rw [hmul_den, hmul_den]
          _ = (q₁.num : R) * invDen q₁ * ((q₂.num : R) * invDen q₂) *
                ((q₁.den : R) * q₂.den * (q₁ * q₂).den) := by ring
      map_add' q₁ q₂ := by
        have hu : IsUnit ((q₁.den : R) * q₂.den * (q₁ + q₂).den) :=
          ((hunit_nat _ q₁.den_nz).mul (hunit_nat _ q₂.den_nz)).mul
            (hunit_nat _ (q₁ + q₂).den_nz)
        apply hu.mul_right_cancel
        have hint : ((q₁ + q₂).num : ℤ) * q₁.den * q₂.den =
            (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          have h1 := Rat.mul_den_eq_num (q := q₁)
          have h2 := Rat.mul_den_eq_num (q := q₂)
          have h3 := Rat.mul_den_eq_num (q := q₁ + q₂)
          calc ((q₁ + q₂).num : ℚ) * q₁.den * q₂.den
              = ((q₁ + q₂ : ℚ) * (q₁ + q₂).den) * q₁.den * q₂.den := by rw [h3]
            _ = (q₁ * q₁.den * q₂.den + q₂ * q₂.den * q₁.den) *
                  (q₁ + q₂).den := by ring
            _ = (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by rw [h1, h2]
        have hcast := congrArg (Int.cast (R := R)) hint
        push_cast at hcast
        calc ((q₁ + q₂).num : R) * invDen (q₁ + q₂) *
              ((q₁.den : R) * q₂.den * (q₁ + q₂).den)
            = (((q₁ + q₂).num : R) * invDen (q₁ + q₂) * (q₁ + q₂).den) *
                (q₁.den : R) * q₂.den := by ring
          _ = ((q₁ + q₂).num : R) * (q₁.den : R) * q₂.den := by rw [hmul_den]
          _ = (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := hcast
          _ = (((q₁.num : R) * invDen q₁ * (q₁.den : R)) * q₂.den +
                ((q₂.num : R) * invDen q₂ * (q₂.den : R)) * q₁.den) *
                  (q₁ + q₂).den := by
              rw [hmul_den, hmul_den]
          _ = ((q₁.num : R) * invDen q₁ + (q₂.num : R) * invDen q₂) *
                ((q₁.den : R) * q₂.den * (q₁ + q₂).den) := by ring }

private theorem exists_seriesMap {V B : Type*} [CommRing V] [CommRing B] [IsLocalRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (φ : V →+* B) {m : ℕ}
    (x : Fin m → B) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal B) :
    ∃ f : MvPowerSeries (Fin m) V →+* B,
      (∀ a : V, f (MvPowerSeries.C a) = φ a) ∧ ∀ i, f (MvPowerSeries.X i) = x i := by
  let I := IsLocalRing.maximalIdeal B
  let J := MvPolynomial.idealOfVars (Fin m) V
  let e := MvPolynomial.eval₂Hom φ x
  have hJ : J.map e ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    change Ideal.span (Set.range MvPolynomial.X) ≤ I.comap e
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change e (MvPolynomial.X i) ∈ I
    simpa only [e, MvPolynomial.eval₂Hom_X'] using hx i
  have hpow (n : ℕ) : J ^ n ≤ (I ^ n).comap e := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hJ n
  let q (n : ℕ) : MvPolynomial (Fin m) V ⧸ J ^ n →+* B ⧸ I ^ n :=
    Ideal.quotientMap (I ^ n) e (hpow n)
  let g (n : ℕ) : MvPowerSeries (Fin m) V →+* B ⧸ I ^ n :=
    (q n).comp (MvPowerSeries.truncTotalAlgHom (Fin m) V n).toRingHom
  have hg : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow I hle).comp (g n) = g k := by
    intro k n hle
    apply RingHom.ext
    intro s
    change Ideal.Quotient.mk (I ^ k) (e (s.truncTotal n)) =
      Ideal.Quotient.mk (I ^ k) (e (s.truncTotal k))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hpow k (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl s)
  let f := IsAdicComplete.liftRingHom I g hg
  have he : (fun p : MvPolynomial (Fin m) V ↦ f (p : MvPowerSeries (Fin m) V)) = e := by
    apply IsHausdorff.funext' I
    intro n p
    rw [IsAdicComplete.mk_liftRingHom]
    have h := (MvPowerSeries.truncTotalAlgHom (Fin m) V n).commutes p
    have hp : (MvPowerSeries.truncTotalAlgHom (Fin m) V n) (p : MvPowerSeries (Fin m) V) =
        Ideal.Quotient.mk (J ^ n) p := by
      simpa [MvPowerSeries.algebraMap_apply', MvPowerSeries.map_id] using h
    change q n ((MvPowerSeries.truncTotalAlgHom (Fin m) V n) ↑p) = _
    rw [hp]
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro a
    simpa [e] using congrFun he (MvPolynomial.C a)
  · intro i
    simpa [e] using congrFun he (MvPolynomial.X i)

private theorem mem_ideal_smul_top_pi {A : Type*} [CommRing A] {n : ℕ} (I : Ideal A)
    (v : Fin n → A) : v ∈ I • (⊤ : Submodule A (Fin n → A)) ↔ ∀ i, v i ∈ I := by
  classical
  constructor
  · intro hv i
    have h := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := A) (φ := fun _ : Fin n ↦ A) i) hv
    rw [Submodule.map_smul''] at h
    have hA : v i ∈ I • (⊤ : Submodule A A) := (Submodule.smul_mono le_rfl le_top) h
    simpa only [smul_eq_mul, Ideal.mul_top] using hA
  · intro hv
    have hsum : ∑ i : Fin n, Pi.single i (v i) = v := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    have heq : Pi.single i (v i) = v i • (Pi.single i (1 : A)) := by
      ext j
      by_cases hij : j = i <;> simp [hij]
    rw [heq]
    exact Submodule.smul_mem_smul (hv i) Submodule.mem_top

private theorem precomplete_fin {A : Type*} [CommRing A] (I : Ideal A)
    [IsPrecomplete I A] (n : ℕ) : IsPrecomplete I (Fin n → A) := by
  classical
  constructor
  intro a ha
  have hcoord (i : Fin n) : ∃ c : A, ∀ k : ℕ,
      a k i ≡ c [SMOD (I ^ k • (⊤ : Submodule A A))] := by
    apply IsPrecomplete.prec' (I := I) (fun k ↦ a k i)
    intro k l hkl
    have h := (mem_ideal_smul_top_pi (I ^ k) (a k - a l)).mp (SModEq.sub_mem.mp (ha hkl)) i
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Pi.sub_apply] using h
  choose c hc using hcoord
  use c
  intro k
  apply SModEq.sub_mem.mpr
  apply (mem_ideal_smul_top_pi (I ^ k) (a k - c)).mpr
  intro i
  have h := SModEq.sub_mem.mp (hc i k)
  simpa only [smul_eq_mul, Ideal.mul_top, Pi.sub_apply] using h

private theorem finite_of_complete_mod {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) [IsPrecomplete I A] [IsHausdorff I B]
    (h : Module.Finite A (B ⧸ I.map (algebraMap A B))) : Module.Finite A B := by
  classical
  let J := I • (⊤ : Submodule A B)
  let K := (I.map (algebraMap A B)).restrictScalars A
  have : Module.Finite A (B ⧸ K) := h
  let e := Submodule.quotEquivOfEq K J (Ideal.smul_top_eq_map I).symm
  have : Module.Finite A (B ⧸ J) := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨n, y, hy⟩ := Module.Finite.exists_fin (R := A) (M := B ⧸ J)
  choose z hz using fun i : Fin n ↦ Submodule.mkQ_surjective J (y i)
  let g : (Fin n → A) →ₗ[A] B := Fintype.linearCombination A z
  have heq : J.mkQ ∘ₗ g = Fintype.linearCombination A y := by
    ext a
    simp only [LinearMap.comp_apply, g, Fintype.linearCombination_apply, map_sum, map_smul, hz]
  have hsurjmod : Function.Surjective (J.mkQ ∘ₗ g) := by
    rw [heq]
    exact (span_range_eq_top_iff_surjective_fintypeLinearCombination _ _).mp hy
  have : IsPrecomplete I (Fin n → A) := precomplete_fin I n
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective hsurjmod)

private theorem finite_quotient_of_residue_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] (J : Ideal B)
    (hrad : J.radical = maximalIdeal B)
    (hres : Function.Surjective ((residue B).comp (algebraMap A B))) :
    Module.Finite A (B ⧸ J) := by
  let D := B ⧸ J
  let π : B →+* D := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hle : J ≤ maximalIdeal B := hrad ▸ Ideal.le_radical
  have hproper : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hle
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hproper
  have : IsLocalRing D := IsLocalRing.of_surjective' π hπ
  have hmax : (maximalIdeal B).map π = maximalIdeal D := map_maximalIdeal_of_surjective π hπ
  have : IsArtinianRing D := by
    apply (isArtinianRing_iff_isNilpotent_maximalIdeal D).mpr
    obtain ⟨n, hn⟩ := J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing
    refine ⟨n, ?_⟩
    rw [← hmax, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    rw [show RingHom.ker π = J from Ideal.mk_ker]
    simpa only [hrad] using hn
  have hmap : Function.Surjective (algebraMap A (D ⧸ Ring.jacobson D)) := by
    intro q
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨b, rfl⟩ := hπ d
    obtain ⟨a, ha⟩ := hres (residue B b)
    have hd : algebraMap A B a - b ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact ha
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk (Ring.jacobson D) (π (algebraMap A B a)) =
      Ideal.Quotient.mk (Ring.jacobson D) (π b)
    rw [Ideal.Quotient.eq, ← map_sub, ringJacobson_eq_maximalIdeal, ← hmax]
    exact Ideal.mem_map_of_mem π hd
  have : Module.Finite A (D ⧸ Ring.jacobson D) :=
    Module.Finite.of_surjective (Algebra.linearMap A _) hmap
  exact IsSemiprimaryRing.finite_of_isNoetherian A D D

set_option maxHeartbeats 800000 in
private theorem injective_of_finite_of_dim {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Module.Finite A B] (n : ℕ) (hA : ringKrullDim A ≤ (n : WithBot ℕ∞))
    (hB : ringKrullDim B = (n : WithBot ℕ∞)) :
    Function.Injective (algebraMap A B) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hspan : Ideal.span {a} ≤ RingHom.ker (algebraMap A B) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha)
  let g (x : PrimeSpectrum B) :
      PrimeSpectrum.zeroLocus ((Ideal.span {a} : Ideal A) : Set A) :=
    ⟨PrimeSpectrum.comap (algebraMap A B) x, hspan.trans (fun b hb => by
      change algebraMap A B b ∈ x.asIdeal
      rw [RingHom.mem_ker] at hb
      rw [hb]
      exact x.asIdeal.zero_mem)⟩
  have hg : StrictMono g := by
    intro x y hxy
    exact Ideal.IsIntegral.comap_lt_comap (I := x.asIdeal) (J := y.asIdeal) hxy
  have hdim : ringKrullDim B ≤ ringKrullDim (A ⧸ Ideal.span {a}) := by
    rw [ringKrullDim_quotient]
    exact Order.krullDim_le_of_strictMono g hg
  have hle : ringKrullDim B + 1 ≤ (n : WithBot ℕ∞) :=
    (add_le_add hdim le_rfl).trans ((ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_iff_ne_zero.mpr hne)).trans hA)
  rw [hB] at hle
  exact Nat.not_succ_le_self n (by exact_mod_cast hle)


private lemma params (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ x : List A, ((x.length : WithBot ℕ∞) = ringKrullDim A ∧ (Ideal.ofList x).radical = maximalIdeal A) := by
    classical
    obtain ⟨s, hs_min, hs_card⟩ :=
      Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal A)
    have hrad : (Ideal.span (s : Set A)).radical = maximalIdeal A := by
      apply le_antisymm
      · exact (Ideal.radical_mono hs_min.1.2).trans (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical.le
      · rw [Ideal.radical_eq_sInf]
        refine le_sInf fun P hP => ?_
        have : P.IsPrime := hP.2
        obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hP.1
        have hQmax : Q ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hQmin.1.1.ne_top
        have hQeq : Q = maximalIdeal A := by
          have := hs_min.2 ⟨hQmin.1.1, hQmin.1.2⟩ hQmax
          exact le_antisymm hQmax this
        exact hQeq ▸ hQP

    refine ⟨s.toList, ⟨?_, ?_⟩⟩
    · rw [Finset.length_toList, ← maximalIdeal_height_eq_ringKrullDim]
      exact congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) hs_card
    · simpa [Ideal.ofList] using hrad
set_option maxHeartbeats 1200000 in
theorem normalize : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)],
    ∃ (x : List R) (_ : ((x.length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList x).radical = maximalIdeal R))
      (φ : MvPowerSeries (Fin x.length) (ResidueField R) →+* R),
      Function.Injective φ ∧ φ.Finite ∧ ∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i] := by
  classical
  intro R _ _ _ _ _ hzero
  let k := ResidueField R
  let _ : Algebra ℚ R := (ratHomOfCharZeroResidue R).toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (ResidueField R)
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth ℚ (ResidueField R) :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  let f : ResidueField R →ₐ[ℚ] R ⧸ maximalIdeal R :=
    { RingHom.id (ResidueField R) with
      commutes' := fun a ↦ RingHom.congr_fun
        (RingHom.ext_rat (algebraMap ℚ (ResidueField R))
          (algebraMap ℚ (R ⧸ maximalIdeal R))) a }
  obtain ⟨σ, hσ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal R) f
  obtain ⟨x,hx⟩ := params R
  let v : Fin x.length → R := fun i ↦ x[i]
  obtain ⟨φ, hC, hX⟩ := exists_seriesMap σ.toRingHom v
    (fun i ↦ (Ideal.le_radical.trans hx.2.le) (Ideal.subset_span (List.getElem_mem i.isLt)))
  let A := MvPowerSeries (Fin x.length) k
  let _ : Algebra A R := φ.toAlgebra
  let I := Ideal.span (Set.range (MvPowerSeries.X : Fin x.length → A))
  have hrad : (I.map (algebraMap A R)).radical = maximalIdeal R := by
    have h : I.map φ = Ideal.ofList x := by
      dsimp [I]
      rw [Ideal.map_span, ← Set.range_comp]
      have heq : φ ∘ (MvPowerSeries.X : Fin x.length → A) = v := funext hX
      rw [heq, Ideal.ofList]
      congr 1
      ext a
      simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem, v]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i,hi⟩, h⟩⟩
    change (Ideal.map φ I).radical = _
    rw [h, hx.2]
  have hres : Function.Surjective ((residue R).comp (algebraMap A R)) := by
    intro y
    refine ⟨MvPowerSeries.C y, ?_⟩
    change residue R (φ (MvPowerSeries.C y)) = y
    rw [hC]
    exact AlgHom.congr_fun hσ y
  have hfm := finite_quotient_of_residue_surjective _ hrad hres
  have : IsHausdorff I R := IsHausdorff.of_map (Ideal.le_radical.trans hrad.le)
  have : Module.Finite A R := finite_of_complete_mod I hfm
  refine ⟨x,hx,φ,injective_of_finite_of_dim (A := A) (B := R) x.length ?_ hx.1.symm,
    ‹Module.Finite A R›, hX⟩
  let U := Finset.univ.image (MvPowerSeries.X : Fin x.length → A)
  have hU : Ideal.span (U : Set A) = maximalIdeal A := by
    simp [U,MvPowerSeries.maximalIdeal_eq_span_range_X,A]
  have hdim := ringKrullDim_le_ringKrullDim_quotient_add_card U (R := A)
  have H := hdim (by rw [ringJacobson_eq_maximalIdeal]; exact Ideal.span_le.mp hU.le)
  rw [hU] at H
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  rw [ringKrullDim_eq_zero_of_field (A ⧸ maximalIdeal A),zero_add] at H
  refine H.trans ?_
  exact_mod_cast (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin x.length)).card ≤ x.length) : U.card ≤ x.length)
end EqualNorm

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H2_R1.H3 := EqualNorm.normalize
