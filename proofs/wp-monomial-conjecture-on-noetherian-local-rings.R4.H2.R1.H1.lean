import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H2_R1
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H2.R1.H1.lean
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
open scoped PowerSeries nonZeroDivisors
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma coeff_in_base (x : K⟦X⟧) (h : ∃ c : R⟦X⟧, c ≠ 0 ∧
    ∀ m : ℕ, ∃ y : R⟦X⟧, map (algebraMap R K) y = map (algebraMap R K) c * x ^ m)
    (n : ℕ) : ∃ r, algebraMap R K r = coeff n x := by
  classical
  let f := algebraMap R K
  let F := PowerSeries.map f
  let _ := F.toAlgebra
  have hi : IsAlmostIntegral R⟦X⟧ x := by
    obtain ⟨c,hc,H⟩ := h
    refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc, fun m ↦ ?_⟩
    rw [Algebra.smul_def]
    exact H m
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let a := PowerSeries.mk (fun i ↦ if hi : i < n then (ih i hi).choose else 0)
    have hh : X ^ n ∣ x - F a := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, sub_eq_zero]
      exact (show coeff m (F a) = coeff m x by
        rw [show F = PowerSeries.map f from rfl, coeff_map]
        simp only [a, coeff_mk, dif_pos hm]
        exact (ih m hm).choose_spec).symm
    obtain ⟨z, hz⟩ := hh
    have hz0 : constantCoeff z = coeff n x := by
      have he := congrArg (coeff n) hz
      rw [map_sub, show F = PowerSeries.map f from rfl, coeff_map, show coeff n a = 0 by simp [a],
        map_zero, sub_zero] at he
      rw [he, ← coeff_zero_eq_constantCoeff_apply]
      simpa using (coeff_X_pow_mul z n 0).symm
    have ht : IsAlmostIntegral R⟦X⟧ (x - F a) :=
      (completeIntegralClosure R⟦X⟧ K⟦X⟧).sub_mem hi
        ((completeIntegralClosure R⟦X⟧ K⟦X⟧).algebraMap_mem a)
    obtain ⟨b, hb, hm⟩ := ht
    have hc : IsAlmostIntegral R (constantCoeff z) := by
      refine ⟨constantCoeff (divXPowOrder b), mem_nonZeroDivisors_iff_ne_zero.mpr
        (mt constantCoeff_divXPowOrder_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp hb)), ?_⟩
      intro m
      obtain ⟨y, hy⟩ := hm m
      rw [Algebra.smul_def, hz, mul_pow] at hy
      change F y = F b * ((X ^ n) ^ m * z ^ m) at hy
      have hprod : F y = X ^ (b.order.toNat + n * m) * (F (divXPowOrder b) * z ^ m) := by
        have hb' := congrArg F (X_pow_order_mul_divXPowOrder (f := b))
        rw [map_mul, map_pow, show F X = X from PowerSeries.map_X _] at hb'
        rw [hy, ← hb', pow_add, pow_mul]
        ring
      refine ⟨coeff (0 + (b.order.toNat + n*m)) y, ?_⟩
      rw [← coeff_map, hprod, coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply,
        map_mul, map_pow, Algebra.smul_def]
      rw [← coeff_zero_eq_constantCoeff_apply, show F = PowerSeries.map f from rfl, coeff_map,
        coeff_zero_eq_constantCoeff_apply]
    rw [← hz0]
    exact (isIntegrallyClosed_iff K).mp inferInstance hc.isIntegral

private theorem powerSeries_normal (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] : IsIntegrallyClosed R⟦X⟧ := by
  let K := FractionRing R
  let L := FractionRing K⟦X⟧
  let F := PowerSeries.map (algebraMap R K)
  let G := algebraMap K⟦X⟧ L
  have hi := (IsFractionRing.injective K⟦X⟧ L).comp
    (PowerSeries.map_injective _ (IsFractionRing.injective R K))
  let i : FractionRing R⟦X⟧ →+* L := IsFractionRing.lift (g := G.comp F) hi
  have hi' (a : R⟦X⟧) : i (algebraMap R⟦X⟧ _ a) = G (F a) := IsFractionRing.lift_algebraMap ..
  apply (isIntegrallyClosed_iff (FractionRing R⟦X⟧)).mpr
  intro x hx
  obtain ⟨c, hc, hn⟩ := hx.isAlmostIntegral
  have hc0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have h (n : ℕ) : ∃ a, G (F a) = G (F c) * i x ^ n := by
    obtain ⟨a, ha⟩ := hn n
    rw [Algebra.smul_def] at ha
    exact ⟨a, by rw [← hi', ha, map_mul, map_pow, hi']⟩
  have ht : IsAlmostIntegral K⟦X⟧ (i x) := by
    refine ⟨F c, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, ?_⟩
    · exact fun hz ↦ hc0 ((PowerSeries.map_injective _ (IsFractionRing.injective R K)) (hz.trans (map_zero F).symm))
    · intro n
      obtain ⟨a,ha⟩ := h n
      rw [Algebra.smul_def]
      exact ⟨F a, ha⟩
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff L).mp inferInstance ht.isIntegral
  have hy' : ∀ n : ℕ, ∃ a, F a = F c * y ^ n := by
    intro n
    obtain ⟨a,ha⟩ := h n
    exact ⟨a, (IsFractionRing.injective K⟦X⟧ L) (by rw [map_mul, map_pow, hy]; exact ha)⟩
  choose b hb using coeff_in_base y (R := R) ⟨c,hc0,hy'⟩
  refine ⟨PowerSeries.mk b, i.injective ?_⟩
  rw [hi', ← hy]
  apply congrArg G
  ext n
  rw [show F = PowerSeries.map (algebraMap R K) from rfl, coeff_map, coeff_mk, hb]

theorem mv_normal (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (d : ℕ) : IsIntegrallyClosed (MvPowerSeries (Fin d) R) := by
  induction d with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv.symm
  | succ d ih =>
    have := powerSeries_normal (MvPowerSeries (Fin d) R)
    exact IsIntegrallyClosed.of_equiv (MvPowerSeries.finSuccEquiv R d).toRingEquiv.symm
end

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

section
-- tail
open IsLocalRing
theorem MvPowerSeries.X_mem_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] {σ : Type*}
    (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ R) ∈ maximalIdeal (MvPowerSeries σ R) := by
  rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
  exact zero_mem _
namespace MvPowerSeries

open Finsupp

section VarsIdeal

variable (σ R : Type*) [Semiring R]

noncomputable def varsIdeal : Ideal (MvPowerSeries σ R) :=
  Ideal.span (Set.range (X : σ → MvPowerSeries σ R))

theorem varsIdeal_def :
    varsIdeal σ R = Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) :=
  rfl

variable {σ R}

end VarsIdeal
private lemma monomial_one_mem_varsIdeal_pow {σ R : Type*} [CommSemiring R] (e : σ →₀ ℕ) :
    monomial e (1 : R) ∈ varsIdeal σ R ^ e.degree := by
  have hmem : MvPolynomial.monomial e (1 : R) ∈
      MvPolynomial.idealOfVars σ R ^ e.degree :=
    (MvPolynomial.mem_pow_idealOfVars_iff e.degree _).mpr fun x hx ↦ by
      classical
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hx
      split_ifs at hx with hxe
      · subst hxe; exact le_rfl
      · exact absurd rfl hx
  have hmap :=
    Ideal.mem_map_of_mem (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := R)) hmem
  rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp] at hmap
  simpa [varsIdeal_def, Function.comp_def] using hmap

theorem sub_truncTotal_mem_varsIdeal_pow {σ R : Type*} [CommRing R] [Finite σ]
    (f : MvPowerSeries σ R) (n : ℕ) :
    f - (f.truncTotal n : MvPowerSeries σ R) ∈ varsIdeal σ R ^ n := by
  classical
  let S := (finite_of_degree_eq (σ := σ) n).toFinset
  have hexists : ∀ d : σ →₀ ℕ, n ≤ d.degree → ∃ e ∈ S, e ≤ d := fun d hd ↦ by
    obtain ⟨e, hed, hdeg⟩ := exists_le_degree_eq d n hd
    exact ⟨e, (finite_of_degree_eq n).mem_toFinset.mpr hdeg, hed⟩
  let pick : {d : σ →₀ ℕ // n ≤ d.degree} → S := fun d ↦
    ⟨Classical.choose (hexists d.1 d.2), (Classical.choose_spec (hexists d.1 d.2)).1⟩
  have hpick_le : ∀ d : {d : σ →₀ ℕ // n ≤ d.degree}, (pick d : σ →₀ ℕ) ≤ d.1 :=
    fun d ↦ (Classical.choose_spec (hexists d.1 d.2)).2
  let q : S → MvPowerSeries σ R := fun e u ↦
    if hnd : n ≤ (e.1 + u).degree then
      if pick ⟨e.1 + u, hnd⟩ = e then coeff (e.1 + u) f else 0
    else 0
  have hsum : f - (f.truncTotal n : MvPowerSeries σ R) =
      ∑ e ∈ S.attach, monomial e.1 (1 : R) * q e := by
    ext d
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite, map_sum]
    by_cases hd : d.degree < n
    · rw [if_pos hd, sub_self, eq_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have he_deg : e.1.degree = n := (finite_of_degree_eq n).mem_toFinset.mp e.2
      rw [coeff_monomial_mul]
      split_ifs with hed
      · exfalso
        have := degree_mono hed
        omega
      · rfl
    · have hnd : n ≤ d.degree := not_lt.mp hd
      rw [if_neg hd, sub_zero, eq_comm]
      rw [Finset.sum_eq_single (pick ⟨d, hnd⟩)]
      · let e₀ := pick ⟨d, hnd⟩
        have hle : (e₀ : σ →₀ ℕ) ≤ d := hpick_le ⟨d, hnd⟩
        rw [coeff_monomial_mul, if_pos hle, one_mul]
        change (if h : n ≤ ((e₀ : σ →₀ ℕ) + (d - (e₀ : σ →₀ ℕ))).degree then
            if pick ⟨_, h⟩ = e₀ then coeff _ f else 0 else 0) = coeff d f
        have hadd : (e₀ : σ →₀ ℕ) + (d - (e₀ : σ →₀ ℕ)) = d :=
          add_tsub_cancel_of_le hle
        simp [e₀, hadd, hnd]
      · intro e _ hne
        rw [coeff_monomial_mul]
        split_ifs with hed
        · rw [one_mul]
          change (if h : n ≤ (e.1 + (d - e.1)).degree then
              if pick ⟨e.1 + (d - e.1), h⟩ = e then coeff (e.1 + (d - e.1)) f else 0 else 0) = 0
          have hadd : e.1 + (d - e.1) = d := add_tsub_cancel_of_le hed
          simp [hadd, hnd, hne.symm]
        · rfl
      · intro hmem
        exact absurd (Finset.mem_attach S _) hmem
  rw [hsum]
  refine Submodule.sum_mem _ fun e _ ↦ Ideal.mul_mem_right _ _ ?_
  have he_deg : e.1.degree = n := (finite_of_degree_eq n).mem_toFinset.mp e.2
  exact he_deg ▸ monomial_one_mem_varsIdeal_pow e.1

end MvPowerSeries
end

section
-- jacobson
namespace TauCeti

open Ideal

theorem isJacobsonRing_of_quotient_span_singleton {R : Type*} [CommRing R]
    (hR : (⊥ : Ideal R).jacobson = ⊥)
    (h : ∀ x : R, x ≠ 0 → IsJacobsonRing (R ⧸ span {x})) : IsJacobsonRing R := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP ↦ ?_
  rcases eq_or_ne P ⊥ with rfl | hP0
  · exact hR
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hxP' : span {x} ≤ P := (span_singleton_le_iff_mem P).mpr hxP

  rw [← comap_map_mk hxP', ← comap_jacobson_of_surjective Ideal.Quotient.mk_surjective,
    isJacobsonRing_iff_prime_eq.mp (h x hx0) _ (isPrime_map_quotientMk_of_isPrime hxP')]

end TauCeti
namespace Int

instance instIsJacobsonRing : IsJacobsonRing ℤ := by
  refine TauCeti.isJacobsonRing_of_quotient_span_singleton ?_ fun x hx ↦ ?_
  · rw [eq_bot_iff]
    intro a ha; rw [Ideal.mem_bot]; by_contra ha0
    have hu := Ideal.mem_jacobson_bot.mp ha 1
    have hu' := Ideal.mem_jacobson_bot.mp ha (-1)
    rw [Int.isUnit_iff] at hu hu'; omega
  · have : NeZero x.natAbs := ⟨Int.natAbs_ne_zero.mpr hx⟩
    have : Finite (ℤ ⧸ Ideal.span {x}) :=
      Finite.of_equiv _ (Int.quotientSpanEquivZMod x).symm.toEquiv
    infer_instance

end Int
end

section
-- jacobian
namespace TauCeti
open MvPolynomial
variable {R ι σ : Type*} [CommSemiring R]
noncomputable def jacobiMatrixAt (p : ι → MvPolynomial σ R) (v : σ → R) : Matrix ι σ R :=
  Matrix.of fun i j ↦ eval v (pderiv j (p i))

@[simp]
theorem jacobiMatrixAt_apply (p : ι → MvPolynomial σ R) (v : σ → R) (i : ι) (j : σ) :
    jacobiMatrixAt p v i j = eval v (pderiv j (p i)) := (rfl)
end TauCeti
end
section
-- AlgPowSer
namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial

section Defs

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def polyFracToPSFrac (k : Type*) [Field k] (d : ℕ) :
    FractionRing (MvPolynomial (Fin d) k) →+* FractionRing (MvPowerSeries (Fin d) k) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPowerSeries (Fin d) k)
      (FractionRing (MvPowerSeries (Fin d) k))).comp MvPolynomial.coeToMvPowerSeries.ringHom)
    ((IsFractionRing.injective (MvPowerSeries (Fin d) k) _).comp
      (MvPolynomial.coe_injective (R := k) (σ := Fin d)))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma polyFracToPSFrac_comp (k : Type*) [Field k] (d : ℕ) :
    (polyFracToPSFrac k d).comp (algebraMap (MvPolynomial (Fin d) k) _) =
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k))).comp
        MvPolynomial.coeToMvPowerSeries.ringHom :=
  RingHom.ext fun a ↦ by
  change polyFracToPSFrac k d (algebraMap (MvPolynomial (Fin d) k) _ a) =
    algebraMap (MvPowerSeries (Fin d) k) _ ((a : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k)
  rw [polyFracToPSFrac, IsFractionRing.lift_algebraMap]
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isIntegral_frac_of_isAlgebraic {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k} (hf : IsAlgebraic (MvPolynomial (Fin d) k) f) :
    let alg : Algebra (FractionRing (MvPolynomial (Fin d) k))
      (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
    @IsIntegral (FractionRing (MvPolynomial (Fin d) k)) (FractionRing (MvPowerSeries (Fin d) k))
      _ _ alg
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) := by
  intro alg
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨P, hP0, hPf⟩ := hf
  have hlK : algebraMap A K P.leadingCoeff ≠ 0 := by
    intro h0
    apply Polynomial.leadingCoeff_ne_zero.mpr hP0
    exact IsFractionRing.injective A K (h0.trans (map_zero _).symm)
  let c : K := (algebraMap A K P.leadingCoeff)⁻¹
  let Q : K[X] := Polynomial.C c * P.map (algebraMap A K)
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : Q.natDegree = (P.map (algebraMap A K)).natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hlK)
    rw [hdeg, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A K)]
    change c * algebraMap A K (P.coeff P.natDegree) = 1
    exact inv_mul_cancel₀ hlK
  refine ⟨Q, hQ_monic, ?_⟩
  change Polynomial.eval₂ (polyFracToPSFrac k d) (algebraMap B L f) Q = 0
  have hcomm : (polyFracToPSFrac k d).comp (algebraMap A K) =
      (algebraMap B L).comp (algebraMap A B) := polyFracToPSFrac_comp k d
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hcomm,
    ← Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f]
  have hpf0 : Polynomial.eval₂ (algebraMap A B) f P = 0 := hPf
  rw [hpf0, map_zero, mul_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isAlgebraic_of_isIntegral_frac {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k}
    (hf : ∃ Q : (FractionRing (MvPolynomial (Fin d) k))[X], Q.Monic ∧
      Polynomial.eval₂ (polyFracToPSFrac k d)
        (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) Q = 0) :
    IsAlgebraic (MvPolynomial (Fin d) k) f := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hf
  have hsurj : ∀ i : Q.support, ∃ (num : A) (den : A⁰),
      Q.coeff i.1 = algebraMap A K num * (algebraMap A K den)⁻¹ := fun i ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj A⁰ (Q.coeff i.1)
    have hdne : algebraMap A K (den : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    exact ⟨num, den, by rw [← div_eq_mul_inv, (eq_div_iff hdne).mpr hnd]⟩
  choose num den hnd using hsurj
  let D_sub : A⁰ := ∏ i : Q.support, den i
  let P : A[X] := ∑ i : Q.support,
    Polynomial.monomial i.1 (num i * (∏ j ∈ Finset.univ.erase i, (den j : A)))
  have hPQ : algebraMap A K (D_sub : A) • Q = P.map (algebraMap A K) := by
    ext n
    rw [← Polynomial.C_mul', Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hn : n ∈ Q.support
    · let i₀ : Q.support := ⟨n, hn⟩
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod,
          i₀]
        dsimp only [D_sub]
        rw [show (D_sub : A) = ∏ j : Q.support, (den j : A) from
            map_prod (Submonoid.subtype A⁰) den Finset.univ, map_prod,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ algebraMap A K (den j : A))
          (Finset.mem_univ ⟨n, hn⟩), hnd ⟨n, hn⟩]
        have hdne : algebraMap A K (den ⟨n, hn⟩ : A) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den ⟨n, hn⟩).2
        field_simp [hdne]
      · intro j _ hji
        rw [Polynomial.coeff_monomial, ite_eq_right_iff]
        exact fun h ↦ False.elim (hji (Subtype.ext h))
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
      intro j _
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hn (h ▸ j.2))
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, smul_eq_zero] at hPQ
    have hd_ne : algebraMap A K (D_sub : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D_sub.2
    exact hQ_monic.ne_zero (hPQ.resolve_left hd_ne)
  refine ⟨P, hP0, ?_⟩
  apply IsFractionRing.injective B L
  rw [map_zero, Polynomial.aeval_def]
  have hcomm : (algebraMap B L).comp (algebraMap A B) =
      (polyFracToPSFrac k d).comp (algebraMap A K) := (polyFracToPSFrac_comp k d).symm
  rw [Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f, hcomm,
    ← Polynomial.eval₂_map, ← hPQ, Polynomial.eval₂_smul, hQ_eval, mul_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algPowSer_mul_mem {k : Type*} [Field k] {d : ℕ} {f g : MvPowerSeries (Fin d) k}
    (hf : IsAlgebraic (MvPolynomial (Fin d) k) f)
    (hg : IsAlgebraic (MvPolynomial (Fin d) k) g) :
    IsAlgebraic (MvPolynomial (Fin d) k) (f * g) := by
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k))
    (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
  have hmul := (isIntegral_frac_of_isAlgebraic hf).mul (isIntegral_frac_of_isAlgebraic hg)
  rw [← map_mul] at hmul
  exact isAlgebraic_of_isIntegral_frac hmul

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algPowSer_add_mem {k : Type*} [Field k] {d : ℕ} {f g : MvPowerSeries (Fin d) k}
    (hf : IsAlgebraic (MvPolynomial (Fin d) k) f)
    (hg : IsAlgebraic (MvPolynomial (Fin d) k) g) :
    IsAlgebraic (MvPolynomial (Fin d) k) (f + g) := by
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k))
    (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
  have hadd := (isIntegral_frac_of_isAlgebraic hf).add (isIntegral_frac_of_isAlgebraic hg)
  rw [← map_add] at hadd
  exact isAlgebraic_of_isIntegral_frac hadd

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def AlgPowSer (k : Type*) [Field k] (d : ℕ) :
    Subalgebra (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) where
  carrier := {f | IsAlgebraic (MvPolynomial (Fin d) k) f}
  mul_mem' hf hg := algPowSer_mul_mem hf hg
  add_mem' hf hg := algPowSer_add_mem hf hg
  algebraMap_mem' p := isAlgebraic_algebraMap p

instance charZeroAlg (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    CharZero (AlgPowSer k d) := by
  let φ := (MvPowerSeries.constantCoeff (σ := Fin d) (R := k)).comp (AlgPowSer k d).val.toRingHom
  exact ⟨fun a b h ↦ Nat.cast_injective (R := k) (by simpa only [map_natCast] using congrArg φ h)⟩

variable {k : Type*} [Field k] {d : ℕ}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem mem_algPowSer_iff (f : MvPowerSeries (Fin d) k) :
    f ∈ AlgPowSer k d ↔ IsAlgebraic (MvPolynomial (Fin d) k) f :=
  Iff.rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma exists_coeff_zero_ne_zero_of_aeval_eq_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hx0 : x ≠ 0) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → Polynomial.aeval x P = 0 →
      ∃ Q : K[X], Q.coeff 0 ≠ 0 ∧ Polynomial.aeval x Q = 0
  | 0, P, hdeg, hP0, hPx => by
    refine ⟨P, ?_, hPx⟩
    intro h0
    apply hP0
    ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [h0]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi)]
  | n + 1, P, hdeg, hP0, hPx => by
    by_cases hc0 : P.coeff 0 = 0
    · have hPX : Polynomial.X * P.divX = P := by
        have h := Polynomial.X_mul_divX_add P
        rw [hc0, map_zero, add_zero] at h
        exact h
      have hdiv0 : P.divX ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hPX
        exact hP0 hPX.symm
      have hdeg_div : P.divX.natDegree + 1 = P.natDegree := by
        conv_rhs => rw [← hPX, mul_comm, Polynomial.natDegree_mul_X hdiv0]
      have hax : Polynomial.aeval x P.divX = 0 := by
        have hmul : Polynomial.aeval x (Polynomial.X * P.divX) = 0 := by rw [hPX, hPx]
        rw [map_mul, Polynomial.aeval_X] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left hx0
      exact exists_coeff_zero_ne_zero_of_aeval_eq_zero hx0 n P.divX (by omega) hdiv0 hax
    · exact ⟨P, hc0, hPx⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isIntegral_inv_of_isIntegral_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx0 : x ≠ 0) (hx : IsIntegral K x) :
    x⁻¹ ∈ integralClosure K L := by
  have hx_keep : IsIntegral K x := hx
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨Q, hQ0, hQx⟩ :=
    exists_coeff_zero_ne_zero_of_aeval_eq_zero hx0 P.natDegree P le_rfl hP.ne_zero hPx
  let R : K[X] := Q.divX
  have hQR : Polynomial.C (Q.coeff 0) + Polynomial.X * R = Q := by
    rw [add_comm]
    exact Polynomial.X_mul_divX_add Q
  have hRx : algebraMap K L (Q.coeff 0) + x * Polynomial.aeval x R = 0 := by
    have := congrArg (Polynomial.aeval x) hQR
    simp only [hQx, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
    exact this
  have hq0 : algebraMap K L (Q.coeff 0) ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective K L).ne hQ0
  have h1 : algebraMap K L (Q.coeff 0) * x⁻¹ + Polynomial.aeval x R = 0 := by
    have hmul := congrArg (fun t ↦ x⁻¹ * t) hRx
    simp only [mul_zero] at hmul
    rw [mul_add, mul_comm (x⁻¹) (algebraMap K L (Q.coeff 0)), ← mul_assoc,
      inv_mul_cancel₀ hx0, one_mul] at hmul
    exact hmul
  have hinv : x⁻¹ = algebraMap K L (-(Q.coeff 0)⁻¹) * Polynomial.aeval x R := by
    rw [map_neg, map_inv₀, neg_mul]
    have h2 : algebraMap K L (Q.coeff 0) * x⁻¹ = -Polynomial.aeval x R :=
      eq_neg_of_add_eq_zero_left h1
    calc x⁻¹ = (algebraMap K L (Q.coeff 0))⁻¹ * (algebraMap K L (Q.coeff 0) * x⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      _ = -((algebraMap K L (Q.coeff 0))⁻¹ * Polynomial.aeval x R) := by
          rw [h2, mul_neg]
  rw [hinv, mem_integralClosure_iff]
  refine IsIntegral.mul isIntegral_algebraMap ?_
  have hx_pow : ∀ m : ℕ, IsIntegral K (x ^ m) := fun m ↦ by
    induction m with
    | zero => simpa using isIntegral_one
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hx_keep
  rw [Polynomial.aeval_eq_sum_range]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact IsIntegral.mul isIntegral_algebraMap (hx_pow i)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem mem_algPowSer_of_isAlgebraic_root {b : MvPowerSeries (Fin d) k}
    {P : (AlgPowSer k d)[X]} (hP : P ≠ 0)
    (hb : Polynomial.eval₂ (AlgPowSer k d).val.toRingHom b P = 0) :
    b ∈ AlgPowSer k d := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  let _ : Algebra K L := (polyFracToPSFrac k d).toAlgebra
  let I : Subalgebra K L := integralClosure K L
  let toI : AlgPowSer k d →+* I :=
    RingHom.codRestrict ((algebraMap B L).comp (AlgPowSer k d).val.toRingHom) I
      fun x ↦ isIntegral_frac_of_isAlgebraic (show x.1 ∈ AlgPowSer k d from x.2)
  have hinj_toI : Function.Injective toI := fun x y hxy ↦
    Subtype.coe_injective <| IsFractionRing.injective B L (congrArg Subtype.val hxy)
  let PI : I[X] := P.map toI
  have hPI0 : PI ≠ 0 := (Polynomial.map_ne_zero_iff hinj_toI).mpr hP
  have hPI_eval : Polynomial.aeval (algebraMap B L b) PI = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap I L).comp toI = (algebraMap B L).comp (AlgPowSer k d).val.toRingHom :=
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂ P (AlgPowSer k d).val.toRingHom (algebraMap B L) b, hb,
      map_zero]
  have hc0 : (PI.leadingCoeff : L) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective I L).ne (Polynomial.leadingCoeff_ne_zero.mpr hPI0)
  have hcinv : (PI.leadingCoeff : L)⁻¹ ∈ I :=
    isIntegral_inv_of_isIntegral_field hc0 PI.leadingCoeff.2
  let cinv : I := ⟨(PI.leadingCoeff : L)⁻¹, hcinv⟩
  let QI : I[X] := Polynomial.C cinv * PI
  have hQI_monic : QI.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hcinv0 : cinv ≠ 0 := fun h ↦
      inv_ne_zero hc0 (congrArg Subtype.val h)
    rw [Polynomial.natDegree_C_mul hcinv0, Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff]
    apply Subtype.ext
    change (PI.leadingCoeff : L)⁻¹ * (PI.leadingCoeff : L) = 1
    exact inv_mul_cancel₀ hc0
  have hint_I : IsIntegral I (algebraMap B L b) := ⟨QI, hQI_monic, by
    rw [← Polynomial.aeval_def, map_mul, hPI_eval, mul_zero]⟩
  have htrans : IsIntegral K (algebraMap B L b) := by
    have _ : Algebra.IsIntegral K I := ⟨fun x ↦ by
      obtain ⟨Q, hQm, hQe⟩ := x.2
      refine ⟨Q, hQm, ?_⟩
      apply Subtype.ext
      have hhom := Polynomial.hom_eval₂ Q (algebraMap K I) I.val.toRingHom x
      have hcomp : I.val.toRingHom.comp (algebraMap K I) = algebraMap K L := rfl
      rw [hcomp] at hhom
      exact hhom.trans hQe⟩
    exact isIntegral_trans (R := K) (A := I) (algebraMap B L b) hint_I
  exact isAlgebraic_of_isIntegral_frac htrans

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem inv_mem_algPowSer_unit (u : (MvPowerSeries (Fin d) k)ˣ)
    (hu : (u : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d) :
    ((u⁻¹ : (MvPowerSeries (Fin d) k)ˣ) : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d := by
  let P : (AlgPowSer k d)[X] :=
    Polynomial.C ⟨(u : MvPowerSeries (Fin d) k), hu⟩ * Polynomial.X - 1
  refine mem_algPowSer_of_isAlgebraic_root (P := P) ?_ ?_
  · intro hP0
    have h1 := congrArg (fun q : (AlgPowSer k d)[X] ↦ q.coeff 0) hP0
    simp [P] at h1
  · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Subalgebra.coe_val]
    rw [u.mul_inv, sub_self]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem inv_mem_algPowSer {f : MvPowerSeries (Fin d) k} (hf : f ∈ AlgPowSer k d)
    (h0 : constantCoeff f ≠ 0) :
    (((isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)).unit⁻¹ :
      (MvPowerSeries (Fin d) k)ˣ) : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d :=
  inv_mem_algPowSer_unit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)).unit hf

end Defs

section LocalAndHenselian

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def algConst (k : Type*) [Field k] (d : ℕ) : AlgPowSer k d →+* k :=
  (MvPowerSeries.constantCoeff (σ := Fin d) (R := k)).comp (AlgPowSer k d).val.toRingHom

variable {k : Type*} [Field k] {d : ℕ}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algConst_surjective : Function.Surjective (algConst k d) := fun c ↦
  ⟨⟨MvPowerSeries.C c, by
    rw [mem_algPowSer_iff]
    refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.C c), Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [sub_eq_zero]
    change MvPowerSeries.C c =
      algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) (MvPolynomial.C c)
    change algebraMap k (MvPowerSeries (Fin d) k) c =
      algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)
        (algebraMap k (MvPolynomial (Fin d) k) c)
    exact IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) c⟩,
    by simp [algConst]⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem isUnit_algPowSer_iff (f : AlgPowSer k d) :
    IsUnit f ↔ algConst k d f ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : algConst k d ((u : AlgPowSer k d) * (u⁻¹ : (AlgPowSer k d)ˣ)) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    let v : AlgPowSer k d :=
      ⟨(hu.unit⁻¹ : (MvPowerSeries (Fin d) k)ˣ), inv_mem_algPowSer_unit hu.unit f.2⟩
    refine isUnit_iff_exists_inv.mpr ⟨v, Subtype.ext hu.unit.mul_inv⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable instance instIsLocalRingAlgPowSer : IsLocalRing (AlgPowSer k d) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ by
    rw [isUnit_algPowSer_iff, isUnit_algPowSer_iff, map_sub, map_one]
    by_cases h0 : algConst k d f = 0
    · right; simp [h0]
    · left; exact h0

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem maximalIdeal_algPowSer_eq :
    maximalIdeal (AlgPowSer k d) = RingHom.ker (algConst k d) := by
  ext f
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_algPowSer_iff, not_ne_iff, RingHom.mem_ker]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algPowSer_mem_maximalIdeal_iff (f : AlgPowSer k d) :
    f ∈ maximalIdeal (AlgPowSer k d) ↔ constantCoeff (f : MvPowerSeries (Fin d) k) = 0 := by
  rw [maximalIdeal_algPowSer_eq, RingHom.mem_ker]
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isHenselian_mvPowerSeries (P : (MvPowerSeries (Fin d) k)[X]) (hP : P.Monic)
    (a₀ : MvPowerSeries (Fin d) k)
    (ha₀ : P.eval a₀ ∈ maximalIdeal (MvPowerSeries (Fin d) k))
    (hd : IsUnit (P.derivative.eval a₀)) :
    ∃ a : MvPowerSeries (Fin d) k,
      P.IsRoot a ∧ a - a₀ ∈ maximalIdeal (MvPowerSeries (Fin d) k) := by
  let I := Ideal.span (Set.range (MvPowerSeries.X (R := k) (σ := Fin d)))
  have hI : I = maximalIdeal (MvPowerSeries (Fin d) k) :=
    (MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)).symm
  have _ : IsAdicComplete I (MvPowerSeries (Fin d) k) := inferInstance
  have hhens : HenselianRing (MvPowerSeries (Fin d) k) I := IsAdicComplete.henselianRing _ _
  have ha₀' : P.eval a₀ ∈ I := hI ▸ ha₀
  have hd' : IsUnit (Ideal.Quotient.mk I (P.derivative.eval a₀)) :=
    hd.map (Ideal.Quotient.mk I)
  obtain ⟨a, ha₁, ha₂⟩ := hhens.is_henselian P hP a₀ ha₀' hd'
  exact ⟨a, ha₁, hI ▸ ha₂⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable instance instHenselianLocalRingAlgPowSer :
    HenselianLocalRing (AlgPowSer k d) where
  is_henselian P hP a₀ ha₀ hd := by
    let B := MvPowerSeries (Fin d) k
    let valHom : AlgPowSer k d →+* B := (AlgPowSer k d).val.toRingHom
    let P_B : B[X] := P.map valHom
    have hP_B : P_B.Monic := hP.map valHom
    have hev : P_B.eval (a₀ : B) = valHom (P.eval a₀) := by
      simpa [P_B, Polynomial.eval_map, valHom] using
        (Polynomial.hom_eval₂ P (RingHom.id _) valHom a₀).symm
    have hdev : P_B.derivative.eval (a₀ : B) = valHom (P.derivative.eval a₀) := by
      simpa [P_B, Polynomial.derivative_map, Polynomial.eval_map, valHom] using
        (Polynomial.hom_eval₂ P.derivative (RingHom.id _) valHom a₀).symm
    have ha₀_B : P_B.eval (a₀ : B) ∈ maximalIdeal B := by
      rw [hev, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot, Ideal.mem_bot]
      exact (algPowSer_mem_maximalIdeal_iff _).mp ha₀
    have hd_B : IsUnit (P_B.derivative.eval (a₀ : B)) := by
      rw [hdev]
      exact hd.map valHom
    obtain ⟨b, hb_root, hb_mem⟩ := isHenselian_mvPowerSeries P_B hP_B (a₀ : B) ha₀_B hd_B
    have hb_alg : b ∈ AlgPowSer k d :=
      mem_algPowSer_of_isAlgebraic_root hP.ne_zero
        (by simpa [P_B, Polynomial.eval_map, valHom] using hb_root)
    refine ⟨⟨b, hb_alg⟩, ?_, ?_⟩
    · apply Subtype.ext
      have hev_b : valHom (P.eval ⟨b, hb_alg⟩) = P_B.eval b := by
        simpa [P_B, Polynomial.eval_map, valHom] using
          Polynomial.hom_eval₂ P (RingHom.id _) valHom ⟨b, hb_alg⟩
      exact hev_b.trans hb_root
    · rw [algPowSer_mem_maximalIdeal_iff]
      simpa using MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hb_mem

end LocalAndHenselian

section ShiftAndEvZero

variable (k : Type*) [Field k] (d : ℕ)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def algX (i : Fin d) : AlgPowSer k d :=
  ⟨X i, by
    rw [← MvPolynomial.coe_X]
    exact (AlgPowSer k d).algebraMap_mem (MvPolynomial.X i)⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem coe_algX (i : Fin d) : ((algX k d i : AlgPowSer k d) : MvPowerSeries (Fin d) k) = X i :=
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma mvPowerSeries_X_ne_zero (i : Fin d) : (X i : MvPowerSeries (Fin d) k) ≠ 0 := by
  intro h0
  have h1 := congrArg (coeff (Finsupp.single i 1)) h0
  simp at h1

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def shiftPS : MvPowerSeries (Fin d) k →+* MvPowerSeries (Fin (d + 1)) k :=
  (finSuccEquiv k d).symm.toRingHom.comp PowerSeries.C

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem shiftPS_X (i : Fin d) : shiftPS k d (X i) = X i.succ := by
  simp [shiftPS, AlgEquiv.symm_apply_eq]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem shiftPS_C (a : k) : shiftPS k d (C a) = C a := by
  simp [shiftPS, AlgEquiv.symm_apply_eq]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem finSuccEquiv_shiftPS (f : MvPowerSeries (Fin d) k) :
    finSuccEquiv k d (shiftPS k d f) = PowerSeries.C f := by
  simp [shiftPS]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma shiftPS_coe_mvPolynomial (p : MvPolynomial (Fin d) k) :
    shiftPS k d (p : MvPowerSeries (Fin d) k) =
      ((MvPolynomial.rename Fin.succ p : MvPolynomial (Fin (d + 1)) k) :
        MvPowerSeries (Fin (d + 1)) k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.coe_C, shiftPS_C]
  | add p q hp hq => simp [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, shiftPS_X]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem shiftPS_mem_algPowSer {f : MvPowerSeries (Fin d) k} (hf : f ∈ AlgPowSer k d) :
    shiftPS k d f ∈ AlgPowSer k (d + 1) := by
  obtain ⟨P, hP0, hPf⟩ := hf
  let ren : MvPolynomial (Fin d) k →+* MvPolynomial (Fin (d + 1)) k :=
    (MvPolynomial.rename Fin.succ).toRingHom
  refine ⟨P.map ren, (Polynomial.map_ne_zero_iff
    (MvPolynomial.rename_injective (Fin.succ : Fin d → Fin (d + 1))
      (Fin.succ_injective d))).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : ((algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)).comp ren) =
      (shiftPS k d).comp (algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)) := by
    apply RingHom.ext
    intro p
    exact (shiftPS_coe_mvPolynomial k d p).symm
  rw [hcomp, ← Polynomial.hom_eval₂ P _ (shiftPS k d) f]
  have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)) f
      P = 0 := hPf
  rw [hf0, map_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def algShift : AlgPowSer k d →+* AlgPowSer k (d + 1) :=
  RingHom.codRestrict ((shiftPS k d).comp (AlgPowSer k d).val.toRingHom) (AlgPowSer k (d + 1))
    fun f ↦ shiftPS_mem_algPowSer k d f.2

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem coe_algShift (f : AlgPowSer k d) :
    ((algShift k d f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      shiftPS k d (f : MvPowerSeries (Fin d) k) :=
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem algShift_algX (i : Fin d) : algShift k d (algX k d i) = algX k (d + 1) i.succ :=
  Subtype.ext (shiftPS_X k d i)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def evZeroPS : MvPowerSeries (Fin (d + 1)) k →+* MvPowerSeries (Fin d) k :=
  PowerSeries.constantCoeff.comp (finSuccEquiv k d).toRingHom

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem evZeroPS_X_zero : evZeroPS k d (X 0) = 0 := by
  simp [evZeroPS]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem evZeroPS_X_succ (i : Fin d) : evZeroPS k d (X i.succ) = X i := by
  simp [evZeroPS]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem evZeroPS_C (a : k) : evZeroPS k d (C a) = C a := by
  simp [evZeroPS]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem evZeroPS_shiftPS (f : MvPowerSeries (Fin d) k) :
    evZeroPS k d (shiftPS k d f) = f := by
  simp [evZeroPS, shiftPS]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def evZeroPoly :
    MvPolynomial (Fin (d + 1)) k →+* MvPolynomial (Fin d) k :=
  (MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin d) k) MvPolynomial.X)).toRingHom

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma evZeroPS_coe_mvPolynomial (p : MvPolynomial (Fin (d + 1)) k) :
    evZeroPS k d (p : MvPowerSeries (Fin (d + 1)) k) =
      ((evZeroPoly k d p : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evZeroPoly, MvPolynomial.coe_C, evZeroPS_C]
  | add p q hp hq => simp [evZeroPoly, MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    cases j using Fin.cases with
    | zero => simp [evZeroPoly, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, evZeroPS_X_zero]
    | succ i =>
      simp [evZeroPoly, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, evZeroPS_X_succ]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma exists_factor_X_zero_of_evZeroPoly_eq_zero {p : MvPolynomial (Fin (d + 1)) k}
    (hp : evZeroPoly k d p = 0) :
    ∃ q : MvPolynomial (Fin (d + 1)) k, p = MvPolynomial.X 0 * q := by
  let φ := MvPolynomial.finSuccEquiv k d
  have hconst : (φ p).coeff 0 = 0 := by
    have hcoeff : ∀ (r : MvPolynomial (Fin (d + 1)) k),
        evZeroPoly k d r = (φ r).coeff 0 := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp [evZeroPoly, φ, MvPolynomial.finSuccEquiv_apply]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a j ha =>
        cases j using Fin.cases with
        | zero => simp [evZeroPoly, φ, MvPolynomial.finSuccEquiv_X_zero]
        | succ i =>
          rw [map_mul, map_mul, MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_mul_C, ← ha]
          simp [evZeroPoly]
    rw [← hcoeff p, hp]
  have hX : Polynomial.X * (φ p).divX = φ p := by
    have h := Polynomial.X_mul_divX_add (φ p)
    rw [hconst, map_zero, add_zero] at h
    exact h
  refine ⟨φ.symm (φ p).divX, ?_⟩
  apply φ.injective
  rw [map_mul, φ.apply_symm_apply]
  have hX0 : φ (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  rw [hX0, hX]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma evZeroPS_mem_algPowSer_aux :
    ∀ n : ℕ, ∀ {f : MvPowerSeries (Fin (d + 1)) k}, ∀ P : (MvPolynomial (Fin (d + 1)) k)[X],
      P ≠ 0 → Polynomial.aeval f P = 0 →
      (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree ≤ n →
      evZeroPS k d f ∈ AlgPowSer k d
  | n, f, P, hP0, hPf, hdeg => by
    by_cases hmap : P.map (evZeroPoly k d) = 0
    · cases n with
      | zero =>
        exfalso
        have hlc0 : evZeroPoly k d P.leadingCoeff = 0 := by
          have := congrArg (fun q : (MvPolynomial (Fin d) k)[X] ↦ q.coeff P.natDegree) hmap
          simpa [Polynomial.coeff_map] using this
        obtain ⟨q, hq⟩ := exists_factor_X_zero_of_evZeroPoly_eq_zero k d hlc0
        have hq0 : q ≠ 0 := fun h ↦ by
          apply Polynomial.leadingCoeff_ne_zero.mpr hP0
          rw [hq, h, mul_zero]
        let q' := MvPolynomial.finSuccEquiv k d q
        have hq'0 : q' ≠ 0 := (MvPolynomial.finSuccEquiv k d).map_ne_zero_iff.mpr hq0
        have hdeg1 : (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree =
            q'.natDegree + 1 := by
          rw [hq, map_mul, MvPolynomial.finSuccEquiv_X_zero, mul_comm]
          exact Polynomial.natDegree_mul_X hq'0
        omega
      | succ m =>
        have hfac : ∀ j, ∃ q : MvPolynomial (Fin (d + 1)) k,
            P.coeff j = MvPolynomial.X 0 * q := fun j ↦ by
          apply exists_factor_X_zero_of_evZeroPoly_eq_zero k d
          have := congrArg (fun q : (MvPolynomial (Fin d) k)[X] ↦ q.coeff j) hmap
          simpa [Polynomial.coeff_map] using this
        choose q hq using hfac
        let Q : (MvPolynomial (Fin (d + 1)) k)[X] :=
          ∑ j ∈ P.support, Polynomial.monomial j (q j)
        have hPQ : Polynomial.C (MvPolynomial.X 0) * Q = P := by
          ext j
          rw [Polynomial.coeff_C_mul]
          by_cases hj : j ∈ P.support
          · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
            · simp [hq j]
            · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
            · intro hmem; exact (hmem hj).elim
          · rw [Polynomial.notMem_support_iff.mp hj]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
            · rw [mul_zero]
            · intro i hi
              simp only [Polynomial.coeff_monomial]
              split_ifs with hij
              · exact (hj (hij ▸ hi)).elim
              · rfl
        have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by rw [← hPQ, h, mul_zero])
        have hQf : Polynomial.aeval f Q = 0 := by
          have hmul : Polynomial.aeval f (Polynomial.C (MvPolynomial.X 0) * Q) = 0 := by
            rw [hPQ, hPf]
          rw [map_mul, Polynomial.aeval_C] at hmul
          have hX0f : (algebraMap (MvPolynomial (Fin (d + 1)) k)
              (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) ≠ 0 := by
            rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k)
                (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) = MvPowerSeries.X 0 from
              MvPolynomial.coe_X 0]
            exact mvPowerSeries_X_ne_zero k (d + 1) 0
          exact (mul_eq_zero.mp hmul).resolve_left hX0f
        have hdeg_Q : (MvPolynomial.finSuccEquiv k d Q.leadingCoeff).natDegree ≤ m := by
          have hPQ_deg : P.natDegree = Q.natDegree := by
            rw [← hPQ, Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero 0)]
          have hlc_eq : P.leadingCoeff = MvPolynomial.X 0 * Q.leadingCoeff := by
            rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hPQ_deg, ← hPQ,
              Polynomial.coeff_C_mul]
          have hQl0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
          let q' := MvPolynomial.finSuccEquiv k d Q.leadingCoeff
          have hq'0 : q' ≠ 0 := (MvPolynomial.finSuccEquiv k d).map_ne_zero_iff.mpr hQl0
          have hdeg1 : (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree =
              q'.natDegree + 1 := by
            rw [hlc_eq, map_mul, MvPolynomial.finSuccEquiv_X_zero, mul_comm]
            exact Polynomial.natDegree_mul_X hq'0
          have hq1 : q'.natDegree + 1 ≤ m + 1 := by
            rw [← hdeg1]
            exact hdeg
          exact Nat.le_of_succ_le_succ hq1
        exact evZeroPS_mem_algPowSer_aux m Q hQ0 hQf hdeg_Q
    · refine ⟨P.map (evZeroPoly k d), hmap, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : ((algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)).comp
          (evZeroPoly k d)) = (evZeroPS k d).comp
          (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k)) := by
        apply RingHom.ext
        intro p
        exact (evZeroPS_coe_mvPolynomial k d p).symm
      rw [hcomp, ← Polynomial.hom_eval₂ P _ (evZeroPS k d) f]
      have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k)
          (MvPowerSeries (Fin (d + 1)) k)) f P = 0 := hPf
      rw [hf0, map_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem evZeroPS_mem_algPowSer {f : MvPowerSeries (Fin (d + 1)) k}
    (hf : f ∈ AlgPowSer k (d + 1)) :
    evZeroPS k d f ∈ AlgPowSer k d := by
  obtain ⟨P, hP0, hPf⟩ := hf
  exact evZeroPS_mem_algPowSer_aux k d _ P hP0 hPf le_rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def algEvZero : AlgPowSer k (d + 1) →+* AlgPowSer k d :=
  RingHom.codRestrict ((evZeroPS k d).comp (AlgPowSer k (d + 1)).val.toRingHom) (AlgPowSer k d)
    fun f ↦ evZeroPS_mem_algPowSer k d f.2

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem coe_algEvZero (f : AlgPowSer k (d + 1)) :
    ((algEvZero k d f : AlgPowSer k d) : MvPowerSeries (Fin d) k) =
      evZeroPS k d (f : MvPowerSeries (Fin (d + 1)) k) :=
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem algEvZero_algShift (f : AlgPowSer k d) :
    algEvZero k d (algShift k d f) = f :=
  Subtype.ext (evZeroPS_shiftPS k d (f : MvPowerSeries (Fin d) k))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algEvZero_algX_zero : algEvZero k d (algX k (d + 1) 0) = 0 :=
  Subtype.ext (evZeroPS_X_zero k d)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algEvZero_algX_succ (i : Fin d) :
    algEvZero k d (algX k (d + 1) i.succ) = algX k d i :=
  Subtype.ext (evZeroPS_X_succ k d i)

end ShiftAndEvZero

section Shear

variable (k : Type*) [Field k] (d : ℕ)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def shearFamily (c : Fin d → k) :
    Fin (d + 1) → MvPowerSeries (Fin (d + 1)) k :=
  Fin.cases (X 0) (fun i ↦ X i.succ + C (c i) * X 0)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem constantCoeff_shearFamily (c : Fin d → k) (j : Fin (d + 1)) :
    constantCoeff (shearFamily k d c j) = 0 := by
  cases j using Fin.cases <;> simp [shearFamily]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem hasSubst_shearFamily (c : Fin d → k) : HasSubst (shearFamily k d c) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_shearFamily k d c)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma subst_shearFamily_comp (c : Fin d → k) :
    (fun s ↦ subst (shearFamily k d c) (shearFamily k d (-c) s)) = X := by
  funext j
  cases j using Fin.cases with
  | zero => simp [shearFamily, subst_X (hasSubst_shearFamily k d c)]
  | succ i =>
    simp only [shearFamily, Fin.cases_succ, Pi.neg_apply]
    rw [subst_add (hasSubst_shearFamily k d c), subst_X (hasSubst_shearFamily k d c),
      subst_mul (hasSubst_shearFamily k d c), subst_X (hasSubst_shearFamily k d c),
      subst_C]
    simp only [shearFamily, Fin.cases_succ, Fin.cases_zero, map_neg]
    ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def shearPS (c : Fin d → k) :
    MvPowerSeries (Fin (d + 1)) k ≃ₐ[k] MvPowerSeries (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_shearFamily k d c))
    (substAlgHom (hasSubst_shearFamily k d (-c)))
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_shearFamily k d (-c)) (hasSubst_shearFamily k d c),
        subst_shearFamily_comp k d c, subst_self, id_eq])
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_shearFamily k d c) (hasSubst_shearFamily k d (-c))]
      have hcomp := subst_shearFamily_comp k d (-c)
      simp only [neg_neg] at hcomp
      rw [hcomp, subst_self, id_eq])

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem shearPS_apply (c : Fin d → k) (f : MvPowerSeries (Fin (d + 1)) k) :
    shearPS k d c f = subst (shearFamily k d c) f := by
  change (substAlgHom (hasSubst_shearFamily k d c)) f = _
  rw [substAlgHom_apply]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem shearPS_symm_apply (c : Fin d → k) (f : MvPowerSeries (Fin (d + 1)) k) :
    (shearPS k d c).symm f = subst (shearFamily k d (-c)) f := by
  change (substAlgHom (hasSubst_shearFamily k d (-c))) f = _
  rw [substAlgHom_apply]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def shearPoly (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def shearPolyEquiv (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (shearPoly k d c) (shearPoly k d (-c))
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPoly]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPoly,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPoly]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPoly,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem shearPS_mem_algPowSer {c : Fin d → k} {f : MvPowerSeries (Fin (d + 1)) k}
    (hf : f ∈ AlgPowSer k (d + 1)) :
    shearPS k d c f ∈ AlgPowSer k (d + 1) := by
  obtain ⟨P, hP0, hPf⟩ := hf
  refine ⟨P.map (shearPolyEquiv k d c).toRingEquiv.toRingHom,
    (Polynomial.map_ne_zero_iff (shearPolyEquiv k d c).injective).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : ((algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)).comp (shearPolyEquiv k d c).toRingEquiv.toRingHom) =
      (shearPS k d c).toRingEquiv.toRingHom.comp
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k)) := by
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq]
      change (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          ((shearPolyEquiv k d c) ((algebraMap k (MvPolynomial (Fin (d + 1)) k)) a)) =
        (shearPS k d c) ((algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          ((algebraMap k (MvPolynomial (Fin (d + 1)) k)) a))
      rw [(shearPolyEquiv k d c).commutes a,
        ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (d + 1)) k)
          (MvPowerSeries (Fin (d + 1)) k),
        AlgEquiv.commutes (shearPS k d c) a]
    | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]
    | mul_X a j ha =>
      simp only [map_mul]
      rw [ha]
      congr 1
      change (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          (shearPoly k d c (MvPolynomial.X j)) =
        (shearPS k d c)
          ((algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X j))
      simp only [shearPoly, MvPolynomial.aeval_X, shearPS_apply]
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cases_zero, show (algebraMap (MvPolynomial (Fin (d + 1)) k)
            (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) = X 0 from MvPolynomial.coe_X 0,
          subst_X (hasSubst_shearFamily k d c)]
        rfl
      | succ i =>
        rw [Fin.cases_succ, map_add, map_mul]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X i.succ) = X i.succ from MvPolynomial.coe_X i.succ]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.C (c i)) = C (c i) from MvPolynomial.coe_C (c i)]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X 0) = X 0 from MvPolynomial.coe_X 0]
        rw [subst_X (hasSubst_shearFamily k d c)]
        rfl
  rw [hcomp]
  have hhom := Polynomial.hom_eval₂ P
    (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
    (shearPS k d c).toRingEquiv.toRingHom f
  have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)) f P = 0 := hPf
  rw [hf0, map_zero] at hhom
  exact hhom.symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def algShear (c : Fin d → k) :
    AlgPowSer k (d + 1) ≃ₐ[k] AlgPowSer k (d + 1) :=
  AlgEquiv.ofBijective
    { toFun := fun f ↦ ⟨shearPS k d c f.1, shearPS_mem_algPowSer k d f.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext ((shearPS k d c).commutes r) }
    ⟨fun x y hxy ↦ Subtype.ext ((shearPS k d c).injective (congrArg Subtype.val hxy)),
      fun y ↦ ⟨⟨(shearPS k d c).symm y.1, by
        rw [shearPS_symm_apply, ← shearPS_apply]
        exact shearPS_mem_algPowSer k d (c := -c) y.2⟩,
        Subtype.ext ((shearPS k d c).apply_symm_apply y.1)⟩⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem coe_algShear (c : Fin d → k) (f : AlgPowSer k (d + 1)) :
    ((algShear k d c f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      shearPS k d c (f : MvPowerSeries (Fin (d + 1)) k) :=
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma exists_mvPolynomial_eval_ne_zero [Infinite k] :
    ∀ n : ℕ, ∀ Q : MvPolynomial (Fin n) k, Q ≠ 0 →
      ∃ c : Fin n → k, MvPolynomial.eval c Q ≠ 0
  | 0, Q, hQ => ⟨Fin.elim0, fun h0 ↦ hQ <| by
    have heval : MvPolynomial.eval Fin.elim0 Q = Q.coeff 0 := by
      clear hQ h0
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, ha, hb]; rfl
      | mul_X a j _ => exact Fin.elim0 j
    have hcoeff0 : Q.coeff 0 = 0 := heval.symm.trans h0
    ext α
    have hα : α = 0 := Subsingleton.elim α 0
    simpa [hα] using hcoeff0⟩
  | n + 1, Q, hQ => by
    let P : (MvPolynomial (Fin n) k)[X] := MvPolynomial.finSuccEquiv k n Q
    have hP0 : P ≠ 0 := (MvPolynomial.finSuccEquiv k n).map_ne_zero_iff.mpr hQ
    obtain ⟨c', hc'⟩ := exists_mvPolynomial_eval_ne_zero n P.leadingCoeff
      (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    let P1 : k[X] := P.map (MvPolynomial.eval c' : MvPolynomial (Fin n) k →+* k)
    have hP1 : P1 ≠ 0 := fun h0 ↦ by
      apply hc'
      have := congrArg (fun q : k[X] ↦ q.coeff P.natDegree) h0
      simpa [P1] using this
    obtain ⟨c0, hc0⟩ : ∃ c : k, P1.eval c ≠ 0 := by
      by_contra! h
      exact hP1 (Polynomial.zero_of_eval_zero _ h)
    refine ⟨Fin.cons c0 c', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons c0 c') Q = P1.eval c0 := by
      clear hQ hP0 hc' hP1 hc0
      induction Q using MvPolynomial.induction_on with
      | C a =>
        simp [P, P1, MvPolynomial.finSuccEquiv_apply]
      | add a b ha hb => simp [P, P1, map_add, ha, hb]
      | mul_X a j ha =>
        cases j using Fin.cases with
        | zero => simp [P, P1, MvPolynomial.finSuccEquiv_X_zero, ha]
        | succ i => simp [P, P1, MvPolynomial.finSuccEquiv_X_succ, ha]
    rw [hev]
    exact hc0

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem exists_shear_constantCoeff_finSuccEquiv_ne_zero [Infinite k]
    {f : MvPowerSeries (Fin (d + 1)) k} (hf : f ≠ 0) :
    ∃ (c : Fin d → k) (m : ℕ),
      constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) ≠ 0 := by
  have hcoeff : ∃ α : Fin (d + 1) →₀ ℕ, coeff α f ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hf (MvPowerSeries.ext h0)
  obtain ⟨α, hα⟩ := hcoeff
  let m : ℕ := α.sum (fun _ n ↦ n)
  let evalX0 : MvPowerSeries (Fin (d + 1)) k →+* PowerSeries k :=
    (PowerSeries.map (constantCoeff (σ := Fin d) (R := k))).comp
      (MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom
  have hevalX0_coeff : ∀ (m' : ℕ) (g : MvPowerSeries (Fin (d + 1)) k),
      PowerSeries.coeff m' (evalX0 g) = coeff (Finsupp.single 0 m') g := by
    intro m' g
    have hcons : Finsupp.cons m' (0 : Fin d →₀ ℕ) = Finsupp.single 0 m' := by
      ext j; cases j using Fin.cases <;> simp
    simp [evalX0, ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv, hcons]
  have hevalX0_X0 : evalX0 (X 0) = PowerSeries.X := by
    simp [evalX0]
  have hevalX0_Xs : ∀ i : Fin d, evalX0 (X i.succ) = 0 := by
    intro i; simp [evalX0]
  have hevalX0_C : ∀ r : k, evalX0 (C r) = PowerSeries.C r := by
    intro r; simp [evalX0]
  have hprod : ∀ (c : Fin d → k) (β : Fin (d + 1) →₀ ℕ),
      evalX0 (β.prod fun s n ↦ (shearFamily k d c s) ^ n) =
        PowerSeries.C (∏ i : Fin d, (c i) ^ (β i.succ)) *
          PowerSeries.X ^ (∑ s : Fin (d + 1), β s) := by
    intro c β
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      map_prod, Fin.prod_univ_succ]
    simp only [shearFamily, Fin.cases_zero, Fin.cases_succ, map_pow, hevalX0_X0,
      map_add, map_mul, hevalX0_Xs, hevalX0_C, zero_add]
    have hpow : (∏ x : Fin d, (PowerSeries.C (c x) * PowerSeries.X) ^ β x.succ) =
        PowerSeries.C (∏ x : Fin d, (c x) ^ β x.succ) *
          PowerSeries.X ^ (∑ x : Fin d, β x.succ) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    rw [hpow, Fin.sum_univ_succ, pow_add]
    ring
  let B_m : Finset (Fin (d + 1) →₀ ℕ) :=
    (Finset.univ : Finset (Fin (d + 1) → Fin (m + 1))).image
      (fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i : ℕ)))
  let S_m : Finset (Fin (d + 1) →₀ ℕ) := B_m.filter (fun β ↦ ∑ s : Fin (d + 1), β s = m)
  have hmem_Sm : ∀ β : Fin (d + 1) →₀ ℕ,
      β ∈ S_m ↔ ∑ s : Fin (d + 1), β s = m := fun β ↦ by
    simp only [S_m, B_m, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun hsum ↦ ⟨⟨fun i ↦ ⟨β i, Nat.lt_succ_of_le <| by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)⟩, ?_⟩,
      hsum⟩⟩
    ext i; rfl
  let Q : MvPolynomial (Fin d) k :=
    ∑ β ∈ S_m, MvPolynomial.C (coeff β f) * ∏ i : Fin d, (MvPolynomial.X i) ^ (β i.succ)
  have hQ_eval : ∀ c : Fin d → k,
      MvPolynomial.eval c Q =
        constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) := by
    intro c
    have hcons : Finsupp.cons m (0 : Fin d →₀ ℕ) = Finsupp.single 0 m := by
      ext j; cases j using Fin.cases <;> simp
    have h1 : constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) =
        coeff (Finsupp.single 0 m) (subst (shearFamily k d c) f) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv, hcons, shearPS_apply]
    rw [h1, coeff_subst (hasSubst_shearFamily k d c)]
    have hterm : ∀ β : Fin (d + 1) →₀ ℕ,
        coeff β f • coeff (Finsupp.single 0 m) (β.prod fun s n ↦ (shearFamily k d c s) ^ n) =
          if β ∈ S_m then coeff β f * ∏ i : Fin d, (c i) ^ (β i.succ) else 0 := fun β ↦ by
      rw [← hevalX0_coeff m, hprod c β, smul_eq_mul, PowerSeries.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hmem_Sm β).mpr h1.symm) h2
      · exact absurd ((hmem_Sm β).mp h2).symm h1
      · simp
    simp_rw [hterm]
    rw [finsum_eq_sum_of_support_subset (s := S_m) _ (fun β hβ ↦ by
      by_contra hnot
      have h0 : (if β ∈ S_m then coeff β f * ∏ i : Fin d, (c i) ^ (β i.succ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      exact (Function.mem_support.mp hβ) h0)]
    rw [Finset.sum_congr rfl fun β hβ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
    simp [Q]
  have hQ0 : Q ≠ 0 := by
    intro h0
    let eα : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ α i.succ)
    have hcoeff_eα : Q.coeff eα = coeff α f := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
      · simp only [MvPolynomial.coeff_C_mul]
        have hprodX : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ α i.succ) =
            MvPolynomial.monomial eα (1 : k) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset eα
            (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          rfl
        simp [hprodX]
      · intro β hβ hβα
        simp only [MvPolynomial.coeff_C_mul]
        let eβ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ β i.succ)
        have hprodX : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ β i.succ) =
            MvPolynomial.monomial eβ (1 : k) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset eβ
            (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          rfl
        rw [hprodX, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hβα
          have hsucc : ∀ i : Fin d, β i.succ = α i.succ := fun i ↦ by
            have := congrArg (fun g : Fin d →₀ ℕ ↦ g i) heq
            simpa [eβ, eα] using this
          have hsumβ := (hmem_Sm β).mp hβ
          have hsumα : ∑ s : Fin (d + 1), α s = m := by
            dsimp [m]
            exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
          rw [Fin.sum_univ_succ] at hsumβ hsumα
          have h0eq : β 0 = α 0 := by
            have hsum_succ : ∑ i : Fin d, β i.succ = ∑ i : Fin d, α i.succ :=
              Finset.sum_congr rfl fun i _ ↦ hsucc i
            omega
          ext j
          cases j using Fin.cases with
          | zero => exact h0eq
          | succ i => exact hsucc i
        · simp
      · intro hnot
        exfalso
        apply hnot
        rw [hmem_Sm]
        dsimp [m]
        exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
    have hzero := congrArg (fun q : MvPolynomial (Fin d) k ↦ q.coeff eα) h0
    simp only [hcoeff_eα, AddMonoidAlgebra.coeff_zero] at hzero
    exact hα hzero
  obtain ⟨c, hc⟩ := exists_mvPolynomial_eval_ne_zero k d Q hQ0
  refine ⟨c, m, ?_⟩
  rw [← hQ_eval c]
  exact hc

end Shear

section IdealAndPower

variable (k : Type*) [Field k]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem maximalIdeal_algPowSer_eq_span_X :
    ∀ d : ℕ, maximalIdeal (AlgPowSer k d) = Ideal.span (Set.range (algX k d))
  | 0 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
    intro f hf
    rw [algPowSer_mem_maximalIdeal_iff] at hf
    have hf0 : f = 0 := Subtype.ext <| MvPowerSeries.ext fun e ↦ by
      have he : e = 0 := Subsingleton.elim e 0
      simpa [he] using hf
    simp [hf0]
  | d + 1 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro f hf
      have hf_mem : f ∈ maximalIdeal (AlgPowSer k (d + 1)) := hf
      have hev_mem : algEvZero k d f ∈ maximalIdeal (AlgPowSer k d) := by
        rw [algPowSer_mem_maximalIdeal_iff] at hf_mem ⊢
        have hev_def : ((algEvZero k d f : AlgPowSer k d) : MvPowerSeries (Fin d) k) =
            PowerSeries.constantCoeff (finSuccEquiv k d (f : MvPowerSeries (Fin (d + 1)) k)) :=
          rfl
        rw [hev_def, ← coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv,
          Finsupp.cons_zero_zero, coeff_zero_eq_constantCoeff_apply]
        exact hf_mem
      have hspan_d := maximalIdeal_algPowSer_eq_span_X d
      have hev_span : algEvZero k d f ∈ Ideal.span (Set.range (algX k d)) := hspan_d ▸ hev_mem
      have hshift_span : algShift k d (algEvZero k d f) ∈
          Ideal.span (Set.range (algX k (d + 1))) := by
        have hle : Ideal.map (algShift k d) (Ideal.span (Set.range (algX k d))) ≤
            Ideal.span (Set.range (algX k (d + 1))) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Ideal.subset_span ⟨i.succ, (algShift_algX k d i).symm⟩
        exact hle (Ideal.mem_map_of_mem _ hev_span)
      let g : AlgPowSer k (d + 1) := f - algShift k d (algEvZero k d f)
      let shiftg := PowerSeries.mk fun p ↦
        PowerSeries.coeff (p + 1) (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k))
      have eqg := PowerSeries.eq_X_mul_shift_add_const
        (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k))
      have hconst0 : PowerSeries.constantCoeff
          (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k)) = 0 := by
        change evZeroPS k d (g : MvPowerSeries (Fin (d + 1)) k) = 0
        simp [g]
      rw [hconst0, map_zero, add_zero] at eqg
      let q_B : MvPowerSeries (Fin (d + 1)) k := (finSuccEquiv k d).symm shiftg
      have hgq : (g : MvPowerSeries (Fin (d + 1)) k) = X 0 * q_B := by
        apply (finSuccEquiv k d).injective
        rw [eqg, map_mul, finSuccEquiv_X_zero, (finSuccEquiv k d).apply_symm_apply]
      let P : (AlgPowSer k (d + 1))[X] :=
        Polynomial.C (algX k (d + 1) 0) * Polynomial.X - Polynomial.C g
      have hP0 : P ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
          Polynomial.coeff_zero] at this
        have hX0 : ((algX k (d + 1) 0 : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
            0 := by
          simpa using congrArg Subtype.val this
        exact mvPowerSeries_X_ne_zero k (d + 1) 0 hX0
      have hq_alg : q_B ∈ AlgPowSer k (d + 1) :=
        mem_algPowSer_of_isAlgebraic_root hP0 (by
          simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
            coe_algX, ← hgq, sub_self])
      have hg_eq : g = algX k (d + 1) 0 * ⟨q_B, hq_alg⟩ := Subtype.ext hgq
      have hg_span : g ∈ Ideal.span (Set.range (algX k (d + 1))) := by
        rw [hg_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
      have hf_eq : f = algShift k d (algEvZero k d f) + g := by simp [g]
      rw [hf_eq]
      exact Ideal.add_mem _ hshift_span hg_span
    · rintro _ ⟨i, rfl⟩
      change algX k (d + 1) i ∈ maximalIdeal (AlgPowSer k (d + 1))
      rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_algPowSer_iff, not_not]
      simp [algConst]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma sup_ideal_pow_succ {R : Type*} [CommRing R] (L J : Ideal R) (M : ℕ) :
    (L ⊔ J) ^ (M + 1) = L * (L ⊔ J) ^ M ⊔ J ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    refine le_antisymm ?_ ?_
    · calc (L ⊔ J) ^ (m + 1 + 1) = (L ⊔ J) * (L ⊔ J) ^ (m + 1) := pow_succ' _ _
        _ = (L ⊔ J) * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) := by rw [ih]
        _ = L * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) ⊔
              J * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) := Ideal.sup_mul _ _ _
        _ = L * (L ⊔ J) ^ (m + 1) ⊔
              (J * (L * (L ⊔ J) ^ m) ⊔ J * J ^ (m + 1)) := by
            conv_lhs => lhs; rw [← ih]
            conv_lhs => rhs; rw [Ideal.mul_sup]
        _ ≤ L * (L ⊔ J) ^ (m + 1) ⊔ J ^ (m + 1 + 1) := by
            refine sup_le le_sup_left (sup_le (le_sup_of_le_left ?_) ?_)
            · calc J * (L * (L ⊔ J) ^ m) = L * (J * (L ⊔ J) ^ m) := by ring
                _ ≤ L * ((L ⊔ J) * (L ⊔ J) ^ m) :=
                    Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_right)
                _ = L * (L ⊔ J) ^ (m + 1) := by rw [← pow_succ']
            · rw [← pow_succ']
              exact le_sup_right
    · refine sup_le ?_ ?_
      · exact (Ideal.mul_mono_left le_sup_left).trans_eq (pow_succ' _ _).symm
      · exact Ideal.pow_right_mono le_sup_right _

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem mem_maximalIdeal_pow_iff_mvPowerSeries :
    ∀ (d M : ℕ) (f : AlgPowSer k d),
      f ∈ maximalIdeal (AlgPowSer k d) ^ M ↔
        (f : MvPowerSeries (Fin d) k) ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ M
  | d, 0, f => by simp
  | 0, M + 1, f => by
    constructor
    · intro hf
      have hle : Ideal.map (AlgPowSer k 0).val.toRingHom (maximalIdeal (AlgPowSer k 0)) ≤
          maximalIdeal (MvPowerSeries (Fin 0) k) := by
        rw [maximalIdeal_algPowSer_eq_span_X k 0, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, _⟩, _⟩
        exact Fin.elim0 i
      have hpow := Ideal.pow_right_mono hle (M + 1)
      rw [← Ideal.map_pow] at hpow
      exact hpow (Ideal.mem_map_of_mem _ hf)
    · intro hf
      have hf_max : (f : MvPowerSeries (Fin 0) k) ∈ maximalIdeal (MvPowerSeries (Fin 0) k) :=
        Ideal.pow_le_self (Nat.succ_ne_zero M) hf
      rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot, Ideal.mem_bot]
        at hf_max
      have hf0 : f = 0 := Subtype.ext <| MvPowerSeries.ext fun e ↦ by
        have he : e = 0 := Subsingleton.elim e 0
        simpa [he] using hf_max
      simp [hf0]
  | d + 1, M + 1, f => by
    let B := MvPowerSeries (Fin (d + 1)) k
    let Bd := MvPowerSeries (Fin d) k
    constructor
    · intro hf
      have hle : Ideal.map (AlgPowSer k (d + 1)).val.toRingHom
          (maximalIdeal (AlgPowSer k (d + 1))) ≤ maximalIdeal B := by
        rw [maximalIdeal_algPowSer_eq_span_X k (d + 1), Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        change (X i : B) ∈ maximalIdeal B
        exact MvPowerSeries.X_mem_maximalIdeal k i
      have hpow := Ideal.pow_right_mono hle (M + 1)
      rw [← Ideal.map_pow] at hpow
      exact hpow (Ideal.mem_map_of_mem _ hf)
    · intro hf
      let L : Ideal B := Ideal.span {(X 0 : B)}
      let J : Ideal B := Ideal.map (shiftPS k d) (maximalIdeal Bd)
      have hmaxB : maximalIdeal B = L ⊔ J := by
        rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin (d + 1))]
        refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) ?_)
        · rintro _ ⟨j, rfl⟩
          cases j using Fin.cases with
          | zero => exact Ideal.mem_sup_left (Ideal.subset_span rfl)
          | succ i =>
            rw [← shiftPS_X k d i]
            exact Ideal.mem_sup_right (Ideal.mem_map_of_mem (shiftPS k d)
              (MvPowerSeries.X_mem_maximalIdeal k i))
        · rintro _ rfl
          exact Ideal.subset_span ⟨0, rfl⟩
        · change Ideal.map (shiftPS k d) (maximalIdeal Bd) ≤
            Ideal.span (Set.range (X : Fin (d + 1) → B))
          rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d), Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [shiftPS_X]
          exact Ideal.subset_span ⟨i.succ, rfl⟩
      have hpow_B : (f : B) ∈ L * (maximalIdeal B) ^ M ⊔ J ^ (M + 1) := by
        rw [hmaxB, ← sup_ideal_pow_succ L J M, ← hmaxB]
        exact hf
      rw [Submodule.mem_sup] at hpow_B
      obtain ⟨lx, hlx, hj, hhj, hsum⟩ := hpow_B
      have hev_lx : evZeroPS k d lx = 0 := by
        have hle : Ideal.map (evZeroPS k d) L = ⊥ := by
          rw [Ideal.map_span, Ideal.span_eq_bot]
          rintro _ ⟨_, rfl, rfl⟩
          exact evZeroPS_X_zero k d
        have hmul_le : L * (maximalIdeal B) ^ M ≤ L := Ideal.mul_le_left
        have hmem_L : evZeroPS k d lx ∈ Ideal.map (evZeroPS k d) L :=
          Ideal.mem_map_of_mem _ (hmul_le hlx)
        rw [hle, Ideal.mem_bot] at hmem_L
        exact hmem_L
      have hev_hj : evZeroPS k d hj ∈ maximalIdeal Bd ^ (M + 1) := by
        have hle : Ideal.map (evZeroPS k d) J ≤ maximalIdeal Bd := by
          rw [Ideal.map_map]
          have hcomp : (evZeroPS k d).comp (shiftPS k d) = RingHom.id Bd := by
            ext1 x; exact evZeroPS_shiftPS k d x
          simp [hcomp]
        have hpow := Ideal.pow_right_mono hle (M + 1)
        rw [← Ideal.map_pow] at hpow
        exact hpow (Ideal.mem_map_of_mem _ hhj)
      have hev_f : evZeroPS k d (f : B) ∈ maximalIdeal Bd ^ (M + 1) := by
        rw [← hsum, map_add, hev_lx, zero_add]
        exact hev_hj
      have hev_alg : algEvZero k d f ∈ maximalIdeal (AlgPowSer k d) ^ (M + 1) :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries d (M + 1) (algEvZero k d f)).mpr hev_f
      have hshift_alg : algShift k d (algEvZero k d f) ∈
          maximalIdeal (AlgPowSer k (d + 1)) ^ (M + 1) := by
        have hle : Ideal.map (algShift k d) (maximalIdeal (AlgPowSer k d)) ≤
            maximalIdeal (AlgPowSer k (d + 1)) := by
          rw [maximalIdeal_algPowSer_eq_span_X k d, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [algShift_algX, maximalIdeal_algPowSer_eq_span_X k (d + 1)]
          exact Ideal.subset_span ⟨i.succ, rfl⟩
        have hpow := Ideal.pow_right_mono hle (M + 1)
        rw [← Ideal.map_pow] at hpow
        exact hpow (Ideal.mem_map_of_mem _ hev_alg)
      have hsub_hj : hj - shiftPS k d (evZeroPS k d hj) ∈ L * (maximalIdeal B) ^ M := by
        rw [← Ideal.map_pow] at hhj
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hhj
        · rintro _ ⟨j, hj_mem, rfl⟩
          rw [evZeroPS_shiftPS, sub_self]
          exact Ideal.zero_mem _
        · rw [map_zero, map_zero, sub_zero]
          exact Ideal.zero_mem _
        · intro a b _ _ ha hb
          rw [map_add, map_add, add_sub_add_comm]
          exact Ideal.add_mem _ ha hb
        · intro b y hy_mem hy
          simp only [smul_eq_mul]
          have hdecomp : b * y - shiftPS k d (evZeroPS k d (b * y)) =
              (b - shiftPS k d (evZeroPS k d b)) * y +
                shiftPS k d (evZeroPS k d b) * (y - shiftPS k d (evZeroPS k d y)) := by
            rw [map_mul, map_mul]; ring
          rw [hdecomp]
          refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hy)
          have hker : evZeroPS k d (b - shiftPS k d (evZeroPS k d b)) = 0 := by simp
          have hconst0 : PowerSeries.constantCoeff
              (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b))) = 0 := hker
          have eqb := PowerSeries.eq_X_mul_shift_add_const
            (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b)))
          rw [hconst0, map_zero, add_zero] at eqb
          have hb_X : b - shiftPS k d (evZeroPS k d b) ∈ L := by
            refine Ideal.mem_span_singleton.mpr ⟨(finSuccEquiv k d).symm
              (PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1)
                (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b)))), ?_⟩
            apply (finSuccEquiv k d).injective
            conv_lhs => rw [eqb]
            rw [map_mul, finSuccEquiv_X_zero, (finSuccEquiv k d).apply_symm_apply]
          have hy_pow : y ∈ (maximalIdeal B) ^ M := by
            have hle : J ^ (M + 1) ≤ (maximalIdeal B) ^ M :=
              (Ideal.pow_right_mono (by rw [hmaxB]; exact le_sup_right) (M + 1)).trans
                (Ideal.pow_le_pow_right (Nat.le_succ M))
            rw [← Ideal.map_pow] at hle
            exact hle hy_mem
          exact Ideal.mul_mem_mul hb_X hy_pow
      let g : AlgPowSer k (d + 1) := f - algShift k d (algEvZero k d f)
      have hg_in_LM : (g : B) ∈ L * (maximalIdeal B) ^ M := by
        have heq : (g : B) = lx + (hj - shiftPS k d (evZeroPS k d hj)) := by
          have hgval : (g : B) = (f : B) - shiftPS k d (evZeroPS k d (f : B)) := rfl
          rw [hgval, ← hsum, map_add, hev_lx, zero_add]
          ring
        rw [heq]
        exact Ideal.add_mem _ hlx hsub_hj
      have hLM_mul : ∀ z ∈ L * (maximalIdeal B) ^ M,
          ∃ q₀ ∈ (maximalIdeal B) ^ M, z = X 0 * q₀ := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
          exact ⟨r * b, Ideal.mul_mem_left _ r hb, by ring⟩
        · rintro x y ⟨qx, hqx, rfl⟩ ⟨qy, hqy, rfl⟩
          exact ⟨qx + qy, Ideal.add_mem _ hqx hqy, by ring⟩
      obtain ⟨q₀, hq₀_mem, hgq₀⟩ := hLM_mul (g : B) hg_in_LM
      let P : (AlgPowSer k (d + 1))[X] :=
        Polynomial.C (algX k (d + 1) 0) * Polynomial.X - Polynomial.C g
      have hP0 : P ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
          Polynomial.coeff_zero] at this
        have hX0 : ((algX k (d + 1) 0 : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
            0 := by
          simpa using congrArg Subtype.val this
        exact mvPowerSeries_X_ne_zero k (d + 1) 0 hX0
      have hq₀_alg : q₀ ∈ AlgPowSer k (d + 1) :=
        mem_algPowSer_of_isAlgebraic_root hP0 (by
          simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
            coe_algX, ← hgq₀, sub_self])
      have hq₀_alg_mem : ⟨q₀, hq₀_alg⟩ ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ M :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries (d + 1) M ⟨q₀, hq₀_alg⟩).mpr hq₀_mem
      have hg_alg_mem : g ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ (M + 1) := by
        have hg_eq : g = algX k (d + 1) 0 * ⟨q₀, hq₀_alg⟩ := Subtype.ext hgq₀
        have hX0_mem : algX k (d + 1) 0 ∈ maximalIdeal (AlgPowSer k (d + 1)) := by
          rw [maximalIdeal_algPowSer_eq_span_X k (d + 1)]
          exact Ideal.subset_span ⟨0, rfl⟩
        rw [hg_eq, pow_succ']
        exact Ideal.mul_mem_mul hX0_mem hq₀_alg_mem
      have hf_eq : f = algShift k d (algEvZero k d f) + g := by simp [g]
      rw [hf_eq]
      exact Ideal.add_mem _ hshift_alg hg_alg_mem

end IdealAndPower

end BigCohenMacaulay
end

section
-- AlgWeierstrass
namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial IntermediateField

section Prelim

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def polyFracToPSFracW (k : Type*) [Field k] (d : ℕ) :
    FractionRing (MvPolynomial (Fin d) k) →+* FractionRing (MvPowerSeries (Fin d) k) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPowerSeries (Fin d) k)
      (FractionRing (MvPowerSeries (Fin d) k))).comp MvPolynomial.coeToMvPowerSeries.ringHom)
    ((IsFractionRing.injective (MvPowerSeries (Fin d) k) _).comp
      (MvPolynomial.coe_injective (R := k) (σ := Fin d)))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma polyFracToPSFracW_comp (k : Type*) [Field k] (d : ℕ) :
    (polyFracToPSFracW k d).comp (algebraMap (MvPolynomial (Fin d) k) _) =
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k))).comp
        MvPolynomial.coeToMvPowerSeries.ringHom :=
  RingHom.ext fun a ↦ by
    change polyFracToPSFracW k d (algebraMap (MvPolynomial (Fin d) k) _ a) =
      algebraMap (MvPowerSeries (Fin d) k) _
        ((a : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k)
    rw [polyFracToPSFracW, IsFractionRing.lift_algebraMap]
    rfl

private abbrev AlgCl (k : Type*) [Field k] (d : ℕ) :=
  AlgebraicClosure (FractionRing (MvPowerSeries (Fin d) k))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def algKToAlgCl (k : Type*) [Field k] (d : ℕ) :
    FractionRing (MvPolynomial (Fin d) k) →+* AlgCl k d :=
  (algebraMap (FractionRing (MvPowerSeries (Fin d) k)) (AlgCl k d)).comp (polyFracToPSFracW k d)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma algKToAlgCl_comp (k : Type*) [Field k] (d : ℕ) :
    (algKToAlgCl k d).comp (algebraMap (MvPolynomial (Fin d) k) _) =
      (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d)).comp
        MvPolynomial.coeToMvPowerSeries.ringHom :=
  RingHom.ext fun x ↦ by
    change algebraMap (FractionRing (MvPowerSeries (Fin d) k)) (AlgCl k d)
      (polyFracToPSFracW k d (algebraMap (MvPolynomial (Fin d) k) _ x)) =
      algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d)
        (MvPolynomial.coeToMvPowerSeries.ringHom x)
    have h := congrArg (fun φ : MvPolynomial (Fin d) k →+*
        FractionRing (MvPowerSeries (Fin d) k) ↦
      algebraMap (FractionRing (MvPowerSeries (Fin d) k)) (AlgCl k d) (φ x))
      (polyFracToPSFracW_comp k d)
    simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] using h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma clearPolyDenom {A : Type*} [CommRing A] [IsDomain A]
    (Q : (FractionRing A)[X]) :
    ∃ (D : A⁰) (P : A[X]),
      algebraMap A (FractionRing A) (D : A) • Q = P.map (algebraMap A (FractionRing A)) := by
  let K := FractionRing A
  have hsurj : ∀ i : Q.support, ∃ (num : A) (den : A⁰),
      Q.coeff i.1 = algebraMap A K num * (algebraMap A K den)⁻¹ := fun i ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj A⁰ (Q.coeff i.1)
    have hdne : algebraMap A K (den : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    exact ⟨num, den, by rw [← div_eq_mul_inv, (eq_div_iff hdne).mpr hnd]⟩
  choose num den hnd using hsurj
  let D : A⁰ := ∏ i : Q.support, den i
  let P : A[X] := ∑ i : Q.support,
    Polynomial.monomial i.1 (num i * (∏ j ∈ Finset.univ.erase i, (den j : A)))
  refine ⟨D, P, ?_⟩
  ext n
  rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map]
  by_cases hn : n ∈ Q.support
  · let i₀ : Q.support := ⟨n, hn⟩
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · simp only [Polynomial.coeff_monomial, if_true, map_mul, map_prod, i₀]
      dsimp only [D]
      rw [show (D : A) = ∏ j : Q.support, (den j : A) from
          map_prod (Submonoid.subtype A⁰) den Finset.univ, map_prod,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ algebraMap A K (den j : A))
        (Finset.mem_univ ⟨n, hn⟩), hnd ⟨n, hn⟩]
      have hdne : algebraMap A K (den ⟨n, hn⟩ : A) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den ⟨n, hn⟩).2
      field_simp [hdne]
      ring
    · intro j _ hji
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hji (Subtype.ext h))
    · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
  · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
    intro j _
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ False.elim (hn (h ▸ j.2))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isAlgebraic_of_isIntegral_fracW {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k}
    (hf : ∃ Q : (FractionRing (MvPolynomial (Fin d) k))[X], Q.Monic ∧
      Polynomial.eval₂ (polyFracToPSFracW k d)
        (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) Q =
          0) :
    f ∈ AlgPowSer k d := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hf
  obtain ⟨D_sub, P, hPQ⟩ := clearPolyDenom Q
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, smul_eq_zero] at hPQ
    have hd_ne : algebraMap A K (D_sub : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D_sub.2
    exact hQ_monic.ne_zero (hPQ.resolve_left hd_ne)
  rw [mem_algPowSer_iff]
  refine ⟨P, hP0, ?_⟩
  apply IsFractionRing.injective B L
  rw [map_zero, Polynomial.aeval_def]
  have hcomm : (algebraMap B L).comp (algebraMap A B) =
      (polyFracToPSFracW k d).comp (algebraMap A K) := (polyFracToPSFracW_comp k d).symm
  rw [Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f, hcomm,
    ← Polynomial.eval₂_map, ← hPQ, Polynomial.eval₂_smul, hQ_eval, mul_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma mem_algPowSer_of_isIntegral_algClosure {k : Type*} [Field k] {d : ℕ}
    {b : MvPowerSeries (Fin d) k}
    (hb : let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      IsIntegral (FractionRing (MvPolynomial (Fin d) k))
        (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d) b)) :
    b ∈ AlgPowSer k d := by
  let B := MvPowerSeries (Fin d) k
  let L := FractionRing B
  let M := AlgCl k d
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) M := (algKToAlgCl k d).toAlgebra
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hb
  refine isAlgebraic_of_isIntegral_fracW ⟨Q, hQ_monic, ?_⟩
  apply (FaithfulSMul.algebraMap_injective L M)
  rw [map_zero]
  have h1 : algebraMap L M (Polynomial.eval₂ (polyFracToPSFracW k d) (algebraMap B L b) Q) =
      Polynomial.eval₂ (algKToAlgCl k d) (algebraMap L M (algebraMap B L b)) Q :=
    Polynomial.hom_eval₂ Q (polyFracToPSFracW k d) (algebraMap L M) (algebraMap B L b)
  rw [h1, ← IsScalarTower.algebraMap_apply B L M]
  exact hQ_eval

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def evalX0Alg (k : Type*) [Field k] (d : ℕ) :
    (AlgPowSer k d)[X] →+* AlgPowSer k (d + 1) :=
  Polynomial.eval₂RingHom (algShift k d) (algX k (d + 1) 0)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem evalX0Alg_C {k : Type*} [Field k] {d : ℕ} (a : AlgPowSer k d) :
    evalX0Alg k d (Polynomial.C a) = algShift k d a :=
  Polynomial.eval₂_C _ _

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem evalX0Alg_X {k : Type*} [Field k] {d : ℕ} :
    evalX0Alg k d Polynomial.X = algX k (d + 1) 0 :=
  Polynomial.eval₂_X _ _

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem evalX0Alg_eq_sum {k : Type*} [Field k] {d : ℕ} (r : (AlgPowSer k d)[X]) :
    evalX0Alg k d r = ∑ i ∈ r.support, algShift k d (r.coeff i) * (algX k (d + 1) 0) ^ i := by
  rw [evalX0Alg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem coe_evalX0Alg {k : Type*} [Field k] {d : ℕ} (F : (AlgPowSer k d)[X]) :
    MvPowerSeries.finSuccEquiv k d
        ((evalX0Alg k d F : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (F.map (AlgPowSer k d).val.toRingHom : PowerSeries (MvPowerSeries (Fin d) k)) := by
  refine congrFun (congrArg DFunLike.coe (Polynomial.ringHom_ext'
    (f := ((MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom.comp
      (AlgPowSer k (d + 1)).val.toRingHom).comp (evalX0Alg k d))
    (g := Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.mapRingHom (AlgPowSer k d).val.toRingHom)) ?_ ?_)) F
  · refine RingHom.ext fun a ↦ ?_
    change MvPowerSeries.finSuccEquiv k d
        ((evalX0Alg k d (Polynomial.C a) : AlgPowSer k (d + 1)) :
          MvPowerSeries (Fin (d + 1)) k) =
      ((Polynomial.C a).map (AlgPowSer k d).val.toRingHom : PowerSeries (MvPowerSeries (Fin d) k))
    rw [evalX0Alg_C, coe_algShift, finSuccEquiv_shiftPS, Polynomial.map_C, Polynomial.coe_C]
    rfl
  · simp [MvPowerSeries.finSuccEquiv_X_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma mvPowerSeries_isAdicComplete (k : Type*) [Field k] (d : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) k)) (MvPowerSeries (Fin d) k) := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)]
  infer_instance

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isDistinguishedAt_of_monic_dvd {A : Type*} [CommRing A] [IsLocalRing A]
    {F Q : A[X]} (hF : F.IsDistinguishedAt (maximalIdeal A)) (hQ : Q.Monic) (hdvd : Q ∣ F) :
    Q.IsDistinguishedAt (maximalIdeal A) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hQ⟩
  obtain ⟨C, hFC⟩ := hdvd
  let k := ResidueField A
  have hmap_eq : Q.map (residue A) * C.map (residue A) = Polynomial.X ^ F.natDegree := by
    rw [← Polynomial.map_mul, ← hFC]
    exact hF.map_eq_X_pow
  have hQmap_dvd : Q.map (residue A) ∣ (Polynomial.X : k[X]) ^ F.natDegree :=
    ⟨C.map (residue A), hmap_eq.symm⟩
  obtain ⟨m, _, hQm⟩ := (dvd_prime_pow Polynomial.prime_X F.natDegree).mp hQmap_dvd
  have hQmap_monic : (Q.map (residue A)).Monic := hQ.map (residue A)
  obtain ⟨u, hu_mul⟩ := hQm
  have hu1 : (u : k[X]) = 1 := by
    have hlc : (Q.map (residue A)).leadingCoeff * (u : k[X]).leadingCoeff =
        (Polynomial.X ^ m : k[X]).leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, hu_mul]
    rw [hQmap_monic.leadingCoeff, one_mul, (Polynomial.monic_X_pow m).leadingCoeff] at hlc
    have hu_deg : (u : k[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg] at hlc ⊢
    rw [Polynomial.leadingCoeff_C] at hlc
    rw [hlc, map_one]
  have hQmap_eq : Q.map (residue A) = Polynomial.X ^ Q.natDegree := by
    have hxm : Q.map (residue A) = Polynomial.X ^ m := by
      rw [← hu_mul, hu1, mul_one]
    have hdeg : Q.natDegree = m := by
      rw [← hQ.natDegree_map (residue A), hxm, Polynomial.natDegree_X_pow]
    rwa [hdeg]
  rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hQmap_eq,
    Polynomial.coeff_X_pow, ite_eq_right_iff]
  exact fun h ↦ absurd h hi.ne

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isDistinguishedAt_algPowSer_of_coe {k : Type*} [Field k] {d : ℕ}
    {F : (AlgPowSer k d)[X]}
    (hF : (F.map (AlgPowSer k d).val.toRingHom).IsDistinguishedAt
      (maximalIdeal (MvPowerSeries (Fin d) k))) :
    F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, ?_⟩
  · have hi' : i < (F.map (AlgPowSer k d).val.toRingHom).natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
        Subtype.coe_injective]
    have hmem := hF.mem hi'
    rw [Polynomial.coeff_map] at hmem
    rw [algPowSer_mem_maximalIdeal_iff]
    by_contra hne
    exact MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hmem (Ne.isUnit hne)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff]
    apply Subtype.ext
    change (AlgPowSer k d).val.toRingHom (F.coeff F.natDegree) = 1
    rw [← Polynomial.coeff_map,
      ← Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
        Subtype.coe_injective (p := F)]
    exact hF.monic.leadingCoeff

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isDistinguishedAt_coe_of_algPowSer {k : Type*} [Field k] {d : ℕ}
    {F : (AlgPowSer k d)[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d))) :
    (F.map (AlgPowSer k d).val.toRingHom).IsDistinguishedAt
      (maximalIdeal (MvPowerSeries (Fin d) k)) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hF.monic.map _⟩
  rw [Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
    Subtype.coe_injective] at hi
  rw [Polynomial.coeff_map]
  exact MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mpr fun hu ↦
    hu.ne_zero ((algPowSer_mem_maximalIdeal_iff _).mp (hF.mem hi))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def liftPolyAlg {k : Type*} [Field k] {d : ℕ}
    (P : (MvPowerSeries (Fin d) k)[X]) (hP : ∀ i : ℕ, P.coeff i ∈ AlgPowSer k d) :
    (AlgPowSer k d)[X] :=
  ∑ i ∈ P.support, Polynomial.monomial i ⟨P.coeff i, hP i⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma liftPolyAlg_map {k : Type*} [Field k] {d : ℕ}
    (P : (MvPowerSeries (Fin d) k)[X]) (hP : ∀ i : ℕ, P.coeff i ∈ AlgPowSer k d) :
    (liftPolyAlg P hP).map (AlgPowSer k d).val.toRingHom = P :=
  Polynomial.ext fun i ↦ by
    simp only [liftPolyAlg, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hi'; exact (hi' hi).elim
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.notMem_support_iff.mp hi).symm
      · intro x hx; simp [ne_of_mem_of_not_mem hx hi]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma mem_algPowSer_of_forall_root_isIntegral {k : Type*} [Field k] {d : ℕ}
    {F : (MvPowerSeries (Fin d) k)[X]} (hF : F.Monic)
    (hroots : let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      ∀ α : AlgCl k d, (F.map (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
        IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) :
    ∀ i : ℕ, F.coeff i ∈ AlgPowSer k d := by
  intro i
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  let I : Subalgebra K_d M := integralClosure K_d M
  let FM : M[X] := F.map (algebraMap B_d M)
  have hFM_monic : FM.Monic := hF.map (algebraMap B_d M)
  have hsplits : FM.Splits := IsAlgClosed.splits FM
  have hprod : FM = (FM.roots.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod :=
    hsplits.eq_prod_roots_of_monic hFM_monic
  have hex : ∃ P : I[X], P.map I.val.toRingHom = FM := by
    have hmem_all : ∀ α ∈ FM.roots, α ∈ I := fun α hα ↦
      hroots α ((Polynomial.mem_roots hFM_monic.ne_zero).mp hα)
    suffices h : ∀ s : Multiset M, (∀ α ∈ s, α ∈ I) →
        ∃ P : I[X],
          P.map I.val.toRingHom = (s.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod by
      obtain ⟨P, hP⟩ := h FM.roots hmem_all
      exact ⟨P, hP.trans hprod.symm⟩
    intro s hs
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | cons a s ih =>
      obtain ⟨P, hP⟩ := ih (fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα))
      let aI : I := ⟨a, hs a (Multiset.mem_cons_self a s)⟩
      refine ⟨(Polynomial.X - Polynomial.C aI) * P, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hP,
        Multiset.map_cons, Multiset.prod_cons]
      rfl
  obtain ⟨P, hP⟩ := hex
  refine mem_algPowSer_of_isIntegral_algClosure ?_
  have hcoeff : algebraMap B_d M (F.coeff i) = (P.map I.val.toRingHom).coeff i := by
    rw [hP]
    simp [FM]
  rw [hcoeff, Polynomial.coeff_map]
  exact (P.coeff i).2

end Prelim

section RootsAlgebraic

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma exists_polyX0_annihilating {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin (d + 1)) k} (hf0 : f ≠ 0) (hf : f ∈ AlgPowSer k (d + 1)) :
    ∃ P : ((MvPolynomial (Fin d) k)[X])[X], P.coeff 0 ≠ 0 ∧
      Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom
        (R := MvPowerSeries (Fin d) k)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom))
        (MvPowerSeries.finSuccEquiv k d f) P = 0 := by
  rw [mem_algPowSer_iff] at hf
  obtain ⟨Q, hQ0, hQf⟩ := hf
  let A_d := MvPolynomial (Fin d) k
  let B_d := MvPowerSeries (Fin d) k
  let φ := MvPolynomial.finSuccEquiv k d
  have hQ_trim : ∃ Q' : (MvPolynomial (Fin (d + 1)) k)[X],
      Q'.coeff 0 ≠ 0 ∧ Polynomial.aeval f Q' = 0 := by
    suffices h : ∀ n : ℕ, ∀ R : (MvPolynomial (Fin (d + 1)) k)[X],
        R.natDegree ≤ n → R ≠ 0 → Polynomial.aeval f R = 0 →
        ∃ Q' : (MvPolynomial (Fin (d + 1)) k)[X],
          Q'.coeff 0 ≠ 0 ∧ Polynomial.aeval f Q' = 0 from
      h Q.natDegree Q le_rfl hQ0 hQf
    intro n
    induction n with
    | zero =>
      intro R hdeg hR0 hRf
      refine ⟨R, ?_, hRf⟩
      intro h0
      refine hR0 (Polynomial.ext fun i ↦ ?_)
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi)
    | succ n ih =>
      intro R hdeg hR0 hRf
      by_cases hc0 : R.coeff 0 = 0
      · have hRX : Polynomial.X * R.divX = R := by
          have h := Polynomial.X_mul_divX_add R
          rw [hc0, map_zero, add_zero] at h
          exact h
        have hdiv0 : R.divX ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hRX; exact hR0 hRX.symm
        have hdeg_div : R.divX.natDegree + 1 = R.natDegree := by
          conv_rhs => rw [← hRX, mul_comm, Polynomial.natDegree_mul_X hdiv0]
        have haf : Polynomial.aeval f R.divX = 0 := by
          have hmul : Polynomial.aeval f (Polynomial.X * R.divX) = 0 := by rw [hRX, hRf]
          rw [map_mul, Polynomial.aeval_X] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left hf0
        exact ih R.divX (by omega) hdiv0 haf
      · exact ⟨R, hc0, hRf⟩
  obtain ⟨Q', hQ'0, hQ'f⟩ := hQ_trim
  let P : (A_d[X])[X] := Q'.map φ.toRingHom
  refine ⟨P, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (φ.map_ne_zero_iff).mpr hQ'0
  · rw [Polynomial.eval₂_map]
    have hcomp : ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom)).comp φ.toRingHom =
        (MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom.comp
          (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial (Fin (d + 1)) k →+* _) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hφC : φ.toRingHom (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
          change MvPolynomial.finSuccEquiv k d (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c)
          simp [MvPolynomial.finSuccEquiv_apply]
        rw [RingHom.comp_apply, RingHom.comp_apply, hφC, RingHom.comp_apply]
        dsimp only [A_d, B_d]
        simp [Polynomial.coeToPowerSeries.ringHom_apply, MvPowerSeries.finSuccEquiv_C]
      · intro j
        cases j using Fin.cases with
        | zero =>
          have hφX0 : φ.toRingHom (MvPolynomial.X 0) = Polynomial.X :=
            MvPolynomial.finSuccEquiv_X_zero
          rw [RingHom.comp_apply, RingHom.comp_apply, hφX0, RingHom.comp_apply]
          simp [Polynomial.coeToPowerSeries.ringHom_apply, MvPowerSeries.finSuccEquiv_X_zero]
        | succ i =>
          have hφXs : φ.toRingHom (MvPolynomial.X i.succ) = Polynomial.C (MvPolynomial.X i) :=
            MvPolynomial.finSuccEquiv_X_succ
          rw [RingHom.comp_apply, RingHom.comp_apply, hφXs, RingHom.comp_apply]
          dsimp only [A_d, B_d]
          simp [Polynomial.coeToPowerSeries.ringHom_apply, MvPowerSeries.finSuccEquiv_X_succ]
    change Polynomial.eval₂ (((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom)).comp φ.toRingHom)
      ((MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom f) Q' = 0
    rw [hcomp, ← Polynomial.hom_eval₂ Q' MvPolynomial.coeToMvPowerSeries.ringHom
      (MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom f]
    have h0 : Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f Q' = 0 := hQ'f
    rw [h0, map_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma isIntegral_root_of_distinguished_dvd {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin (d + 1)) k} (hf0 : f ≠ 0) (hf : f ∈ AlgPowSer k (d + 1))
    {F : (MvPowerSeries (Fin d) k)[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal (MvPowerSeries (Fin d) k)))
    (hdvd : (F : PowerSeries (MvPowerSeries (Fin d) k)) ∣ MvPowerSeries.finSuccEquiv k d f) :
    let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
      (algKToAlgCl k d).toAlgebra
    ∀ α : AlgCl k d, (F.map (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
      IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α := by
  intro _ α hα
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  have _ : IsAdicComplete (maximalIdeal B_d) B_d := mvPowerSeries_isAdicComplete k d
  have _ : IsIntegrallyClosed B_d := mv_normal k d
  have hinj_BM : Function.Injective (algebraMap B_d M) :=
    (FaithfulSMul.algebraMap_injective (FractionRing B_d) M).comp
      (IsFractionRing.injective B_d (FractionRing B_d))
  have _ : Module.IsTorsionFree B_d M := Module.IsTorsionFree.of_smul_eq_zero fun {r x} h ↦ by
    rwa [Algebra.smul_def, mul_eq_zero, map_eq_zero_iff _ hinj_BM] at h
  have hF_int : IsIntegral B_d α := by
    refine ⟨F, hF.monic, ?_⟩
    simpa [Polynomial.eval₂_eq_eval_map] using hα
  let Q : B_d[X] := minpoly B_d α
  have hQ_monic : Q.Monic := minpoly.monic hF_int
  have hQ_dvd_F : Q ∣ F := minpoly.isIntegrallyClosed_dvd hF_int
    (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hα)
  have hQ_dist : Q.IsDistinguishedAt (maximalIdeal B_d) :=
    isDistinguishedAt_of_monic_dvd hF hQ_monic hQ_dvd_F
  obtain ⟨P, hP0, hPf⟩ := exists_polyX0_annihilating hf0 hf
  let g := MvPowerSeries.finSuccEquiv k d f
  let emb : (MvPolynomial (Fin d) k)[X] →+* B_d[X] :=
    Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom
  let A₀ : B_d[X] := emb (P.coeff 0)
  have hA₀_mem_PS : (A₀ : PowerSeries B_d) ∈ Ideal.span {(Q : PowerSeries B_d)} := by
    have hQ_dvd_g : (Q : PowerSeries B_d) ∣ g :=
      dvd_trans (map_dvd (Polynomial.coeToPowerSeries.ringHom (R := B_d)) hQ_dvd_F) hdvd
    have hg_mem : g ∈ Ideal.span {(Q : PowerSeries B_d)} :=
      Ideal.mem_span_singleton.mpr hQ_dvd_g
    have hsum : (A₀ : PowerSeries B_d) +
        ∑ i ∈ P.support.erase 0, (emb (P.coeff i) : PowerSeries B_d) * g ^ i = 0 := by
      have hpe : Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
          g P = 0 := hPf
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpe
      have h0in : 0 ∈ P.support := Polynomial.mem_support_iff.mpr hP0
      rw [← Finset.add_sum_erase _ _ h0in] at hpe
      simpa only [pow_zero, mul_one, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        A₀] using hpe
    have htail : ∑ i ∈ P.support.erase 0, (emb (P.coeff i) : PowerSeries B_d) * g ^ i ∈
        Ideal.span {(Q : PowerSeries B_d)} := by
      refine Ideal.sum_mem _ fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hi0), pow_succ']
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hg_mem)
    have hneg : -(A₀ : PowerSeries B_d) ∈ Ideal.span {(Q : PowerSeries B_d)} := by
      have heq : -(A₀ : PowerSeries B_d) =
          ∑ i ∈ P.support.erase 0, (emb (P.coeff i) : PowerSeries B_d) * g ^ i :=
        neg_eq_of_add_eq_zero_right hsum
      rw [heq]
      exact htail
    exact (Ideal.neg_mem_iff _).mp hneg
  have hA₀_mem_Poly : A₀ ∈ Ideal.span {Q} := by
    have hmk : hQ_dist.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {Q}) A₀) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(Q : PowerSeries B_d)}) (A₀ : PowerSeries B_d) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hA₀_mem_PS
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hQ_dist.algEquivQuotient.injective
      (hmk.trans (map_zero _).symm))
  obtain ⟨C, hC⟩ := Ideal.mem_span_singleton.mp hA₀_mem_Poly
  have hA₀_eval_M : Polynomial.eval₂ (algebraMap B_d M) α A₀ = 0 := by
    rw [hC, Polynomial.eval₂_mul,
      show Polynomial.eval₂ (algebraMap B_d M) α Q = 0 from minpoly.aeval B_d α, zero_mul]
  let P₀ : (MvPolynomial (Fin d) k)[X] := P.coeff 0
  let R₀ : K_d[X] := P₀.map (algebraMap (MvPolynomial (Fin d) k) K_d)
  have hR₀_ne : R₀ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ K_d)).mpr hP0
  have hR₀_eval : Polynomial.aeval α R₀ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap K_d M).comp (algebraMap (MvPolynomial (Fin d) k) K_d) =
        (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from algKToAlgCl_comp k d,
      ← Polynomial.eval₂_map]
    exact hA₀_eval_M
  exact IsAlgebraic.isIntegral ⟨R₀, hR₀_ne, hR₀_eval⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem monic_dvd_mem_algPowSer {k : Type*} [Field k] {d : ℕ}
    {F : (AlgPowSer k d)[X]} (hF : F.Monic)
    {G : (MvPowerSeries (Fin d) k)[X]} (hG : G.Monic)
    (hdvd : G ∣ F.map (AlgPowSer k d).val.toRingHom) :
    ∀ i : ℕ, G.coeff i ∈ AlgPowSer k d := by
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  refine mem_algPowSer_of_forall_root_isIntegral hG fun α hα ↦ ?_
  have hFα : (F.map ((AlgPowSer k d).val.toRingHom)).map (algebraMap B_d M) |>.IsRoot α := by
    obtain ⟨C, hC⟩ := hdvd
    rw [hC, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hα, zero_mul]
  let I : Subalgebra K_d M := integralClosure K_d M
  have hF_coeff : ∀ j : ℕ, algebraMap B_d M (F.coeff j : B_d) ∈ I := fun j ↦ by
    have hj : (F.coeff j : B_d) ∈ AlgPowSer k d := (F.coeff j).2
    rw [mem_algPowSer_iff] at hj
    obtain ⟨Q, hQ0, hQj⟩ := hj
    refine IsAlgebraic.isIntegral ⟨Q.map (algebraMap (MvPolynomial (Fin d) k) K_d),
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ K_d)).mpr hQ0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap K_d M).comp (algebraMap (MvPolynomial (Fin d) k) K_d) =
        (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from algKToAlgCl_comp k d,
      ← Polynomial.hom_eval₂ Q MvPolynomial.coeToMvPowerSeries.ringHom
        (algebraMap B_d M) (F.coeff j : B_d)]
    have h0 : Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom (F.coeff j : B_d) Q = 0 :=
      hQj
    rw [h0, map_zero]
  let FI : I[X] := ∑ j ∈ F.support, Polynomial.monomial j
    (⟨algebraMap B_d M (F.coeff j : B_d), hF_coeff j⟩ : I)
  have hFI_map : FI.map I.val.toRingHom =
      (F.map (AlgPowSer k d).val.toRingHom).map (algebraMap B_d M) := by
    ext j
    simp only [FI, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Subalgebra.coe_val]
    by_cases hj : j ∈ F.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hj'; exact (hj' hj).elim
    · rw [Finset.sum_eq_zero]
      · symm; simp [Polynomial.notMem_support_iff.mp hj]
      · intro x hx; simp [ne_of_mem_of_not_mem hx hj]
  have hFI_monic : FI.Monic :=
    Polynomial.monic_of_injective Subtype.coe_injective (hFI_map ▸ (hF.map _).map _)
  have hFI_eval : Polynomial.eval₂ I.val.toRingHom α FI = 0 := by
    rw [← Polynomial.eval_map, hFI_map]
    exact hFα
  have hint_I : IsIntegral I α := ⟨FI, hFI_monic, hFI_eval⟩
  have _ : Algebra.IsIntegral K_d I :=
    ⟨fun x ↦ (isIntegral_algebraMap_iff (R := K_d) (A := I) (B := M) (x := x) Subtype.coe_injective).mp x.2⟩
  exact isIntegral_trans (R := K_d) (A := I) α hint_I

end RootsAlgebraic

section WeierstrassPrep

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem weierstrassPrep_algPowSer {k : Type*} [Field k] {d : ℕ}
    (f : AlgPowSer k (d + 1))
    (hf_reg : (MvPowerSeries.finSuccEquiv k d
      (f : MvPowerSeries (Fin (d + 1)) k)).map (residue (MvPowerSeries (Fin d) k)) ≠ 0) :
    ∃ (F : (AlgPowSer k d)[X]) (u : (AlgPowSer k (d + 1))ˣ),
      F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) ∧
      F.natDegree = ((MvPowerSeries.finSuccEquiv k d
        (f : MvPowerSeries (Fin (d + 1)) k)).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat ∧
      f = evalX0Alg k d F * (u : AlgPowSer k (d + 1)) := by
  let B_d := MvPowerSeries (Fin d) k
  let _ : IsAdicComplete (maximalIdeal B_d) B_d := mvPowerSeries_isAdicComplete k d
  let g := MvPowerSeries.finSuccEquiv k d (f : MvPowerSeries (Fin (d + 1)) k)
  let F_B : B_d[X] := g.weierstrassDistinguished hf_reg
  let U_B : PowerSeries B_d := g.weierstrassUnit hf_reg
  have hfac := g.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hf_reg
  have hf0 : (f : MvPowerSeries (Fin (d + 1)) k) ≠ 0 := fun h0 ↦ by
    apply hf_reg
    simp [h0]
  have hdvd : (F_B : PowerSeries B_d) ∣ g := ⟨U_B, hfac.eq_mul⟩
  have hF_coeff : ∀ i : ℕ, F_B.coeff i ∈ AlgPowSer k d :=
    mem_algPowSer_of_forall_root_isIntegral hfac.isDistinguishedAt.monic
      (isIntegral_root_of_distinguished_dvd hf0 f.2 hfac.isDistinguishedAt hdvd)
  let F : (AlgPowSer k d)[X] := liftPolyAlg F_B hF_coeff
  have hF_map : F.map (AlgPowSer k d).val.toRingHom = F_B := liftPolyAlg_map F_B hF_coeff
  have hF_dist : F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) :=
    isDistinguishedAt_algPowSer_of_coe (hF_map ▸ hfac.isDistinguishedAt)
  let u_PS : MvPowerSeries (Fin (d + 1)) k := (MvPowerSeries.finSuccEquiv k d).symm U_B
  have hu_mul : ((evalX0Alg k d F : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) * u_PS =
      (f : MvPowerSeries (Fin (d + 1)) k) := by
    apply (MvPowerSeries.finSuccEquiv k d).injective
    rw [map_mul, coe_evalX0Alg, hF_map]
    simpa [g, u_PS] using hfac.eq_mul.symm
  have hu_alg : u_PS ∈ AlgPowSer k (d + 1) := by
    let P : (AlgPowSer k (d + 1))[X] :=
      Polynomial.C (evalX0Alg k d F) * Polynomial.X - Polynomial.C f
    refine mem_algPowSer_of_isAlgebraic_root (P := P) ?_ ?_
    · intro hP0
      have h1 := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
        Polynomial.coeff_zero] at h1
      have hcoe := congrArg (fun x : AlgPowSer k (d + 1) ↦
        MvPowerSeries.finSuccEquiv k d (x : MvPowerSeries (Fin (d + 1)) k)) h1
      rw [coe_evalX0Alg, hF_map, Subalgebra.coe_zero, map_zero] at hcoe
      apply hfac.isDistinguishedAt.monic.ne_zero
      apply Polynomial.coe_injective
      exact hcoe
    · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
      rw [hu_mul, sub_self]
  let u_alg : AlgPowSer k (d + 1) := ⟨u_PS, hu_alg⟩
  have hu_unit : IsUnit u_alg := by
    rw [isUnit_algPowSer_iff]
    change constantCoeff u_PS ≠ 0
    have hconst : constantCoeff u_PS =
        constantCoeff (PowerSeries.constantCoeff U_B) := by
      have h0eq : (0 : Fin (d + 1) →₀ ℕ) = Finsupp.cons 0 (0 : Fin d →₀ ℕ) := by
        ext i; cases i using Fin.cases <;> simp
      rw [← coeff_zero_eq_constantCoeff_apply, h0eq, ← MvPowerSeries.coeff_coeff_finSuccEquiv]
      simp [u_PS, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply]
    rw [hconst, ← isUnit_iff_ne_zero, ← MvPowerSeries.isUnit_iff_constantCoeff]
    exact hfac.isUnit.map PowerSeries.constantCoeff
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨F, u, hF_dist, ?_, Subtype.ext ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
      Subtype.coe_injective (p := F), hF_map]
    exact hfac.natDegree_eq_toNat_order_map
  · rw [hu, Subalgebra.coe_mul]
    exact hu_mul.symm

end WeierstrassPrep

section WeierstrassDiv

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma exists_polyX0_not_dvd_root {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin (d + 1)) k} (hf0 : f ≠ 0) (hf : f ∈ AlgPowSer k (d + 1))
    {α : AlgCl k d}
    (hα_int :
      let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) :
    let B_d := MvPowerSeries (Fin d) k
    ∃ P : ((MvPolynomial (Fin d) k)[X])[X],
      Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom))
        (MvPowerSeries.finSuccEquiv k d f) P = 0 ∧
      ∃ i : ℕ, Polynomial.eval₂
        ((algebraMap B_d (AlgCl k d)).comp MvPolynomial.coeToMvPowerSeries.ringHom)
        α (P.coeff i) ≠ 0 := by
  let A_d := MvPolynomial (Fin d) k
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing A_d
  let L_d := FractionRing B_d
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  let emb : A_d[X] →+* B_d[X] := Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom
  let embK : A_d[X] →+* K_d[X] := Polynomial.mapRingHom (algebraMap A_d K_d)
  let m_α : K_d[X] := minpoly K_d α
  have hm_ne : m_α ≠ 0 := minpoly.ne_zero hα_int
  have hm_deg : 1 ≤ m_α.natDegree := minpoly.natDegree_pos hα_int
  let PS := PowerSeries B_d
  let LPS := FractionRing PS
  let bToLPS : B_d →+* LPS := (algebraMap PS LPS).comp PowerSeries.C
  have hbToLPS_inj : Function.Injective bToLPS :=
    (IsFractionRing.injective PS LPS).comp PowerSeries.C_injective
  let lToLPS : L_d →+* LPS :=
    IsFractionRing.lift (g := bToLPS) hbToLPS_inj
  let kToLPS : K_d →+* LPS := lToLPS.comp (polyFracToPSFracW k d)
  let kxToLPS : K_d[X] →+* LPS :=
    Polynomial.eval₂RingHom kToLPS (algebraMap PS LPS PowerSeries.X)
  have hkx_inj : Function.Injective kxToLPS := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨D, q, hq_eq⟩ := clearPolyDenom p
    have hcomm : kToLPS.comp (algebraMap A_d K_d) =
        bToLPS.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
      refine RingHom.ext fun x ↦ ?_
      dsimp only [kToLPS, lToLPS, bToLPS]
      rw [RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply (polyFracToPSFracW k d),
        polyFracToPSFracW_comp k d, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
    have hkx_q : kxToLPS (q.map (algebraMap A_d K_d)) =
        algebraMap PS LPS (emb q : PS) := by
      have hring : kxToLPS.comp (Polynomial.mapRingHom (algebraMap A_d K_d)) =
          (algebraMap PS LPS).comp
            ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) := by
        apply Polynomial.ringHom_ext'
        · refine RingHom.ext fun c ↦ ?_
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
            kxToLPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, emb]
          exact congrFun (congrArg DFunLike.coe hcomm) c
        · simp [kxToLPS, emb]
      exact congrFun (congrArg DFunLike.coe hring) q
    have hq_lps : algebraMap PS LPS (emb q : PS) = 0 := by
      rw [← hkx_q, ← hq_eq, Polynomial.smul_eq_C_mul, map_mul]
      dsimp only [kxToLPS]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change kToLPS (algebraMap A_d K_d (D : A_d)) * kxToLPS p = 0
      rw [hp, mul_zero]
    have hq0 : q = 0 := by
      apply Polynomial.map_injective
        (MvPolynomial.coeToMvPowerSeries.ringHom : A_d →+* B_d)
        (MvPolynomial.coe_injective (σ := Fin d) (R := k))
      apply Polynomial.coe_injective
      exact IsFractionRing.injective PS LPS (by simpa [emb] using hq_lps)
    have hdne : algebraMap A_d K_d (D : A_d) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.2
    have hsmul : algebraMap A_d K_d (D : A_d) • p = 0 := by
      rw [hq_eq, hq0, Polynomial.map_zero]
    exact (smul_eq_zero.mp hsmul).resolve_left hdne
  obtain ⟨P₀, hP₀_coeff, hP₀_eval⟩ := exists_polyX0_annihilating hf0 hf
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hP₀_coeff (by simp [h0])
  let Q₀ : (K_d[X])[X] := P₀.map embK
  have hQ₀_ne : Q₀ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (IsFractionRing.injective _ _))).mpr
      hP₀_ne
  let gLPS : LPS := algebraMap PS LPS (MvPowerSeries.finSuccEquiv k d f)
  have hQ₀_eval : Polynomial.eval₂ kxToLPS gLPS Q₀ = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomm : kxToLPS.comp embK =
        (algebraMap PS LPS).comp ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) := by
      apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun c ↦ ?_
        dsimp only [kxToLPS, embK, kToLPS, lToLPS, bToLPS, emb]
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
        change lToLPS (polyFracToPSFracW k d (algebraMap A_d K_d c)) =
          (algebraMap PS LPS) (PowerSeries.C (MvPolynomial.coeToMvPowerSeries.ringHom c))
        rw [← RingHom.comp_apply (polyFracToPSFracW k d), polyFracToPSFracW_comp k d,
          RingHom.comp_apply, IsFractionRing.lift_algebraMap]
        rfl
      · simp [kxToLPS, embK, emb]
    rw [hcomm, ← Polynomial.hom_eval₂ P₀
      ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) (algebraMap PS LPS)
      (MvPowerSeries.finSuccEquiv k d f), hP₀_eval, map_zero]
  have hreduce : ∀ (n : ℕ) (Q : (K_d[X])[X]),
      (∑ i ∈ Q.support, (Q.coeff i).natDegree) ≤ n →
      Q ≠ 0 → Polynomial.eval₂ kxToLPS gLPS Q = 0 →
      ∃ Q' : (K_d[X])[X], Q' ≠ 0 ∧ Polynomial.eval₂ kxToLPS gLPS Q' = 0 ∧
        ∃ i : ℕ, ¬ (m_α ∣ Q'.coeff i) := by
    intro n
    induction n with
    | zero =>
      intro Q hsum hQ0 hQeval
      refine ⟨Q, hQ0, hQeval, ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
        by_contra hall; push Not at hall; exact hQ0 (Polynomial.ext hall)
      refine ⟨i, fun hdvd ↦ ?_⟩
      have hi_supp : i ∈ Q.support := Polynomial.mem_support_iff.mpr hi
      have hdeg0 : (Q.coeff i).natDegree = 0 := by
        have hle := Finset.single_le_sum (f := fun j ↦ (Q.coeff j).natDegree)
          (fun _ _ ↦ Nat.zero_le _) hi_supp
        omega
      have hm_le : m_α.natDegree ≤ (Q.coeff i).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hi
      omega
    | succ n ih =>
      intro Q hsum hQ0 hQeval
      by_cases hall : ∀ i : ℕ, m_α ∣ Q.coeff i
      · let Q1 : (K_d[X])[X] :=
          ∑ i ∈ Q.support, Polynomial.monomial i (Q.coeff i / m_α)
        have hQ_eq : Q = Polynomial.C m_α * Q1 := by
          refine Polynomial.ext fun i ↦ ?_
          rw [Polynomial.coeff_C_mul]
          by_cases hi : i ∈ Q.support
          · dsimp only [Q1]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
            · simp only [Polynomial.coeff_monomial, if_true]
              exact (EuclideanDomain.mul_div_cancel' hm_ne (hall i)).symm
            · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
            · intro hi'; exact (hi' hi).elim
          · have hi0 : Q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
            dsimp only [Q1]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, mul_zero, hi0]
            intro j hj
            simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hj hi]
        have hQ1_ne : Q1 ≠ 0 := fun h0 ↦ hQ0 (by rw [hQ_eq, h0, mul_zero])
        have hQ1_eval : Polynomial.eval₂ kxToLPS gLPS Q1 = 0 := by
          have h1 : kxToLPS m_α * Polynomial.eval₂ kxToLPS gLPS Q1 = 0 := by
            rw [← Polynomial.eval₂_C (f := kxToLPS) (x := gLPS), ← Polynomial.eval₂_mul,
              ← hQ_eq, hQeval]
          exact (mul_eq_zero.mp h1).resolve_left
            (fun h0 ↦ hm_ne ((injective_iff_map_eq_zero _).mp hkx_inj m_α h0))
        have hsum_lt : (∑ i ∈ Q1.support, (Q1.coeff i).natDegree) ≤ n := by
          have hsupp_sub : Q1.support ⊆ Q.support := fun i hi ↦ by
            rw [Polynomial.mem_support_iff] at hi ⊢
            intro h0
            apply hi
            have := congrArg (fun p : (K_d[X])[X] ↦ p.coeff i) hQ_eq
            rw [h0, Polynomial.coeff_C_mul] at this
            exact (mul_eq_zero.mp this.symm).resolve_left hm_ne
          have hQ1_le : ∀ i ∈ Q1.support,
              (Q1.coeff i).natDegree + 1 ≤ (Q.coeff i).natDegree := by
            intro i hi
            have hi0 : Q1.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
            have hcoeff_eq : Q.coeff i = m_α * Q1.coeff i := by
              simpa [Polynomial.coeff_C_mul] using
                congrArg (fun p : (K_d[X])[X] ↦ p.coeff i) hQ_eq
            rw [hcoeff_eq, Polynomial.natDegree_mul hm_ne hi0]
            omega
          obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hQ1_ne
          have hle_sum : ∑ i ∈ Q1.support, (Q1.coeff i).natDegree <
              ∑ i ∈ Q.support, (Q.coeff i).natDegree := by
            calc ∑ i ∈ Q1.support, (Q1.coeff i).natDegree
                < ∑ i ∈ Q1.support, (Q.coeff i).natDegree := by
                  refine Finset.sum_lt_sum (fun i hi ↦ by have := hQ1_le i hi; omega)
                    ⟨i₀, hi₀, by have := hQ1_le i₀ hi₀; omega⟩
              _ ≤ ∑ i ∈ Q.support, (Q.coeff i).natDegree :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub (fun _ _ _ ↦ Nat.zero_le _)
          exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hle_sum hsum)
        exact ih Q1 hsum_lt hQ1_ne hQ1_eval
      · push Not at hall
        exact ⟨Q, hQ0, hQeval, hall⟩
  obtain ⟨Q1, hQ1_ne, hQ1_eval, i₀, hi₀_ndvd⟩ :=
    hreduce (∑ i ∈ Q₀.support, (Q₀.coeff i).natDegree) Q₀ le_rfl hQ₀_ne hQ₀_eval
  let pairs := Q1.support.sigma fun i ↦ (Q1.coeff i).support
  have hsurj : ∀ p : pairs, ∃ (num : A_d) (den : A_d⁰),
      (Q1.coeff p.1.1).coeff p.1.2 = algebraMap A_d K_d num * (algebraMap A_d K_d den)⁻¹ := by
    intro p
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj A_d⁰ ((Q1.coeff p.1.1).coeff p.1.2)
    have hdne : algebraMap A_d K_d (den : A_d) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    exact ⟨num, den, by rw [← div_eq_mul_inv, (eq_div_iff hdne).mpr hnd]⟩
  choose num den hnd using hsurj
  let D : A_d⁰ := ∏ p : pairs, den p
  let P1_coeff (i : ℕ) : A_d[X] :=
    if hi : i ∈ Q1.support then
      ∑ j : (Q1.coeff i).support,
        Polynomial.monomial j.1
          (num ⟨⟨i, j.1⟩, Finset.mem_sigma.mpr ⟨hi, j.2⟩⟩ *
            ∏ q ∈ Finset.univ.erase ⟨⟨i, j.1⟩, Finset.mem_sigma.mpr ⟨hi, j.2⟩⟩,
              (den q : A_d))
    else 0
  let P1 : (A_d[X])[X] := ∑ i ∈ Q1.support, Polynomial.monomial i (P1_coeff i)
  have hP1_coeff_map : ∀ i : ℕ,
      embK (P1.coeff i) = Polynomial.C (algebraMap A_d K_d (D : A_d)) * Q1.coeff i := by
    intro i
    have hP1i : P1.coeff i = P1_coeff i := by
      dsimp only [P1]
      rw [Polynomial.finsetSum_coeff]
      by_cases hi : i ∈ Q1.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Polynomial.coeff_monomial, hxi]
        · intro hi'; exact (hi' hi).elim
      · rw [Finset.sum_eq_zero]
        · simp [P1_coeff, hi]
        · intro x hx; simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hx hi]
    rw [hP1i]
    ext j
    simp only [embK, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ Q1.support
    · dsimp only [P1_coeff]
      split_ifs
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ∈ (Q1.coeff i).support
      · let j₀ : (Q1.coeff i).support := ⟨j, hj⟩
        let p₀ : pairs := ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩⟩
        rw [Finset.sum_eq_single j₀]
        · rw [Polynomial.coeff_monomial, if_pos (show j₀.val = j from rfl), map_mul, map_prod]
          rw [show (D : A_d) = ∏ q : pairs, (den q : A_d) from
              map_prod (Submonoid.subtype A_d⁰) den Finset.univ, map_prod,
            ← Finset.mul_prod_erase Finset.univ (fun q ↦ algebraMap A_d K_d (den q : A_d))
              (Finset.mem_univ p₀), hnd p₀]
          have hdne : algebraMap A_d K_d (den p₀ : A_d) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den p₀).2
          have he (a b c : K_d) (hb : b ≠ 0) : a*c = b*c*(a*b⁻¹) := by
            rw [mul_comm b c, mul_mul_mul_comm c b a, mul_inv_cancel₀ hb, mul_one, mul_comm]
          exact he (algebraMap A_d K_d (num p₀)) _ _ hdne
        · intro x _ hxj
          have hne : x.1 ≠ j := fun h ↦ hxj (Subtype.ext h)
          simp [Polynomial.coeff_monomial, hne]
        · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
      · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hj, mul_zero]
        intro x _
        simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem x.2 hj]
    · simp [P1_coeff, hi, Polynomial.notMem_support_iff.mp hi]
  have hP1_eq : P1.map embK = Polynomial.C (Polynomial.C (algebraMap A_d K_d (D : A_d))) * Q1 :=
    Polynomial.ext fun i ↦ by
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      exact hP1_coeff_map i
  refine ⟨P1, ?_, i₀, ?_⟩
  · apply IsFractionRing.injective PS LPS
    rw [map_zero]
    have hcomm : (algebraMap PS LPS).comp
        ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) = kxToLPS.comp embK := by
      apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun c ↦ ?_
        dsimp only [kxToLPS, embK, kToLPS, lToLPS, bToLPS, emb]
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
        change (algebraMap PS LPS)
            (PowerSeries.C (MvPolynomial.coeToMvPowerSeries.ringHom c)) =
          lToLPS (polyFracToPSFracW k d (algebraMap A_d K_d c))
        rw [← RingHom.comp_apply (polyFracToPSFracW k d), polyFracToPSFracW_comp k d,
          RingHom.comp_apply, IsFractionRing.lift_algebraMap]
        rfl
      · simp [kxToLPS, embK, emb]
    rw [Polynomial.hom_eval₂ P1 ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
        (algebraMap PS LPS) (MvPowerSeries.finSuccEquiv k d f), hcomm, ← Polynomial.eval₂_map,
      hP1_eq, Polynomial.eval₂_mul, hQ1_eval, mul_zero]
  · intro hev0
    apply hi₀_ndvd
    have hev_K : Polynomial.aeval α (embK (P1.coeff i₀)) = 0 := by
      dsimp only [embK]
      rw [Polynomial.aeval_def, Polynomial.coe_mapRingHom, Polynomial.eval₂_map,
        show (algebraMap K_d M).comp (algebraMap A_d K_d) =
          (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from algKToAlgCl_comp k d]
      exact hev0
    have hdvd_P1 : m_α ∣ embK (P1.coeff i₀) := minpoly.dvd K_d α hev_K
    rw [hP1_coeff_map i₀] at hdvd_P1
    have hunit : IsUnit (Polynomial.C (algebraMap A_d K_d (D : A_d))) :=
      Polynomial.isUnit_C.mpr
        (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.2))
    exact hunit.dvd_mul_left.mp hdvd_P1

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma weierstrassDiv_irred_algPowSer {k : Type*} [Field k] [CharZero k] {d : ℕ}
    (f : AlgPowSer k (d + 1)) (Q : (AlgPowSer k d)[X])
    (hQ_dist : Q.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)))
    (hQ_irred : Irreducible ((Q.map (AlgPowSer k d).val.toRingHom).map
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)))))
    (hQ_alg_roots :
      let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      ∀ α : AlgCl k d, ((Q.map (AlgPowSer k d).val.toRingHom).map
          (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
        IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) :
    ∃ (q : AlgPowSer k (d + 1)) (r : (AlgPowSer k d)[X]),
      r.degree < Q.natDegree ∧ f = evalX0Alg k d Q * q + evalX0Alg k d r := by
  let A_d := MvPolynomial (Fin d) k
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing A_d
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  have _ : IsAdicComplete (maximalIdeal B_d) B_d := mvPowerSeries_isAdicComplete k d
  let Q_B : B_d[X] := Q.map (AlgPowSer k d).val.toRingHom
  have hQ_B_dist : Q_B.IsDistinguishedAt (maximalIdeal B_d) :=
    isDistinguishedAt_coe_of_algPowSer hQ_dist
  have hQ_B_reg : ((Q_B : PowerSeries B_d)).map (residue B_d) ≠ 0 := by
    intro h0
    have hm := congrArg (PowerSeries.coeff Q_B.natDegree) h0
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, hQ_B_dist.monic.coeff_natDegree,
      map_one, map_zero] at hm
    exact one_ne_zero hm
  have hQ_order : ((Q_B : PowerSeries B_d).map (residue B_d)).order.toNat = Q.natDegree := by
    have hpow : ((Q_B : PowerSeries B_d).map (residue B_d)) =
        (PowerSeries.X : PowerSeries (ResidueField B_d)) ^ Q_B.natDegree := by
      ext m
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_X_pow]
      rcases lt_trichotomy m Q_B.natDegree with hlt | rfl | hgt
      · simp only [hlt.ne, ↓reduceIte]
        rw [IsLocalRing.residue_eq_zero_iff]
        exact hQ_B_dist.mem hlt
      · simp only [↓reduceIte, hQ_B_dist.monic.coeff_natDegree, map_one]
      · simp only [hgt.ne', ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [hpow, PowerSeries.order_X_pow, ENat.toNat_natCast,
      Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
        Subtype.coe_injective]
  let g : PowerSeries B_d := MvPowerSeries.finSuccEquiv k d (f : MvPowerSeries (Fin (d + 1)) k)
  let q_B : PowerSeries B_d := g /ʷ (Q_B : PowerSeries B_d)
  let r_B : B_d[X] := g %ʷ (Q_B : PowerSeries B_d)
  have hdiv_B := g.isWeierstrassDivision_weierstrassDiv_weierstrassMod hQ_B_reg
  have hr_deg : r_B.degree < Q.natDegree := hQ_order ▸ hdiv_B.degree_lt
  have hr_coeff : ∀ j : ℕ, r_B.coeff j ∈ AlgPowSer k d := by
    classical
    by_cases hf0 : (f : MvPowerSeries (Fin (d + 1)) k) = 0
    · have hg0 : g = 0 := by simp [g, hf0]
      have hr0 : r_B = 0 := by simp [r_B, hg0]
      intro j; simp [hr0]
    · let QM : M[X] := Q_B.map (algebraMap B_d M)
      have hQM_monic : QM.Monic := hQ_B_dist.monic.map _
      have hQM_sep : QM.Separable := by
        let L_d := FractionRing B_d
        have hchar : CharZero L_d := charZero_of_inj_zero fun n hn ↦ by
          have h1 : (algebraMap B_d L_d) (MvPowerSeries.C (n : k)) = 0 := by simpa using hn
          have h2 : MvPowerSeries.C (σ := Fin d) (n : k) = 0 :=
            IsFractionRing.injective B_d L_d (h1.trans (map_zero _).symm)
          have h3 : (n : k) = 0 := by
            simpa using congrArg MvPowerSeries.constantCoeff h2
          exact (by simpa using h3 : n = 0)
        have hsep_L : (Q_B.map (algebraMap B_d L_d)).Separable := hQ_irred.separable
        rw [show QM = (Q_B.map (algebraMap B_d L_d)).map (algebraMap L_d M) by
          simp [QM, Polynomial.map_map, IsScalarTower.algebraMap_eq B_d L_d M]]
        exact hsep_L.map
      have hQM_splits : QM.Splits := IsAlgClosed.splits QM
      have hr_eval_int : ∀ α ∈ QM.roots,
          IsIntegral K_d (Polynomial.eval₂ (algebraMap B_d M) α r_B) := by
        intro α hα
        have hα_root : QM.IsRoot α := (Polynomial.mem_roots hQM_monic.ne_zero).mp hα
        have hα_int : IsIntegral K_d α := hQ_alg_roots α hα_root
        obtain ⟨P1, hP1_eval, i₀, hi₀⟩ := exists_polyX0_not_dvd_root hf0 f.2 hα_int
        let emb : A_d[X] →+* B_d[X] :=
          Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom
        have hP1r_ps :
            Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
              (r_B : PowerSeries B_d) P1 ∈ Ideal.span {(Q_B : PowerSeries B_d)} := by
          have hg_sub : g - (r_B : PowerSeries B_d) = (Q_B : PowerSeries B_d) * q_B :=
            sub_eq_iff_eq_add.mpr hdiv_B.eq_mul_add
          have hsub_mem : g - (r_B : PowerSeries B_d) ∈ Ideal.span {(Q_B : PowerSeries B_d)} :=
            Ideal.mem_span_singleton.mpr ⟨q_B, hg_sub⟩
          let mkPS := Ideal.Quotient.mk (Ideal.span {(Q_B : PowerSeries B_d)})
          have hgr : mkPS g = mkPS (r_B : PowerSeries B_d) :=
            Ideal.Quotient.eq.mpr hsub_mem
          have hmk_eval :
              mkPS (Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
                (r_B : PowerSeries B_d) P1) = 0 := by
            rw [Polynomial.hom_eval₂ P1 _ mkPS _, ← hgr,
              ← Polynomial.hom_eval₂ P1 _ mkPS g, hP1_eval, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk_eval
        have hP1r_poly : Polynomial.eval₂ emb r_B P1 ∈ Ideal.span {Q_B} := by
          have hmk : hQ_B_dist.algEquivQuotient
              (Ideal.Quotient.mk (Ideal.span {Q_B}) (Polynomial.eval₂ emb r_B P1)) = 0 := by
            change Ideal.Quotient.mk (Ideal.span {(Q_B : PowerSeries B_d)})
              ((Polynomial.coeToPowerSeries.ringHom (R := B_d)) (Polynomial.eval₂ emb r_B P1)) = 0
            rw [Polynomial.hom_eval₂ P1 emb (Polynomial.coeToPowerSeries.ringHom (R := B_d)) r_B]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hP1r_ps
          exact Ideal.Quotient.eq_zero_iff_mem.mp (hQ_B_dist.algEquivQuotient.injective
            (hmk.trans (map_zero _).symm))
        obtain ⟨C, hC⟩ := Ideal.mem_span_singleton.mp hP1r_poly
        have hM_eval : Polynomial.eval₂ (algebraMap B_d M) α (Polynomial.eval₂ emb r_B P1) =
            0 := by
          rw [hC, Polynomial.eval₂_mul,
            show Polynomial.eval₂ (algebraMap B_d M) α Q_B = 0 from by
              simpa [QM, Polynomial.eval_map] using hα_root, zero_mul]
        let E := K_d⟮α⟯
        have _ : FiniteDimensional K_d E := IntermediateField.adjoin.finiteDimensional hα_int
        have _ : Algebra.IsAlgebraic K_d E := Algebra.IsAlgebraic.of_finite K_d E
        have hcoeff_E : ∀ i : ℕ, ∃ cE : E,
            (cE : M) = Polynomial.eval₂ ((algebraMap B_d M).comp
              MvPolynomial.coeToMvPowerSeries.ringHom) α (P1.coeff i) := by
          intro i
          let S_i : K_d[X] := (P1.coeff i).map (algebraMap A_d K_d)
          refine ⟨Polynomial.aeval (IntermediateField.AdjoinSimple.gen K_d α) S_i, ?_⟩
          change algebraMap E M (Polynomial.aeval (IntermediateField.AdjoinSimple.gen K_d α) S_i) =
            _
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
          have hcomp_E : (algebraMap E M).comp (algebraMap K_d E) = algebraMap K_d M := rfl
          rw [hcomp_E, ← Polynomial.eval₂_map, Polynomial.eval₂_map,
            show (algebraMap K_d M).comp (algebraMap A_d K_d) =
              (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from
              algKToAlgCl_comp k d]
          rfl
        choose cE hcE using hcoeff_E
        let PE : E[X] := ∑ i ∈ P1.support, Polynomial.monomial i (cE i)
        have hPE_ne : PE ≠ 0 := by
          intro h0
          have hci := congrArg (fun p : E[X] ↦ p.coeff i₀) h0
          rw [Polynomial.coeff_zero] at hci
          have hcE0 : cE i₀ = 0 := by
            by_cases hi : i₀ ∈ P1.support
            · dsimp only [PE] at hci
              rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀] at hci
              · simpa using hci
              · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
              · intro hi'; exact (hi' hi).elim
            · apply Subtype.ext
              rw [hcE i₀, Polynomial.notMem_support_iff.mp hi]
              simp
          apply hi₀
          rw [← hcE i₀, hcE0]
          rfl
        have hPE_eval : Polynomial.aeval (Polynomial.eval₂ (algebraMap B_d M) α r_B) PE = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
          have heq : (∑ i ∈ PE.support, algebraMap E M (PE.coeff i) *
              (Polynomial.eval₂ (algebraMap B_d M) α r_B) ^ i) =
              Polynomial.eval₂ (algebraMap B_d M) α (Polynomial.eval₂ emb r_B P1) := by
            have hP1_sum : Polynomial.eval₂ emb r_B P1 =
                ∑ i ∈ P1.support, emb (P1.coeff i) * r_B ^ i := by
              rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
            rw [hP1_sum, ← Polynomial.coe_eval₂RingHom, map_sum]
            have hsupp_sub : PE.support ⊆ P1.support := fun i hi ↦ by
              by_contra hnot
              have hPEi : PE.coeff i = 0 := by
                dsimp only [PE]
                rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
                intro j hj; simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hj hnot]
              exact (Polynomial.mem_support_iff.mp hi) hPEi
            rw [Finset.sum_subset hsupp_sub (fun i _ hi_nmem ↦ by
              have hPEi : PE.coeff i = 0 := Polynomial.notMem_support_iff.mp hi_nmem
              rw [hPEi, map_zero, zero_mul])]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hPEi : PE.coeff i = cE i := by
              dsimp only [PE]
              rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
              · intro hi'; exact (hi' hi).elim
            rw [hPEi, show algebraMap E M (cE i) = (cE i : M) from rfl, hcE i]
            simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
              Polynomial.eval₂_pow, emb, Polynomial.coe_mapRingHom, Polynomial.eval₂_map]
          rw [heq, hM_eval]
        have halg_E : IsAlgebraic E (Polynomial.eval₂ (algebraMap B_d M) α r_B) :=
          ⟨PE, hPE_ne, hPE_eval⟩
        have halg_K : IsAlgebraic K_d (Polynomial.eval₂ (algebraMap B_d M) α r_B) :=
          (Algebra.IsAlgebraic.isAlgebraic_iff K_d E).mpr halg_E
        exact halg_K.isIntegral
      let r_M : M[X] := r_B.map (algebraMap B_d M)
      let s : Finset M := QM.roots.toFinset
      have hs_card : s.card = Q.natDegree := by
        dsimp only [s]
        have hinj_BM : Function.Injective (algebraMap B_d M) :=
          (FaithfulSMul.algebraMap_injective (FractionRing B_d) M).comp
            (IsFractionRing.injective B_d (FractionRing B_d))
        rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hQM_sep),
          ← hQM_splits.natDegree_eq_card_roots,
          Polynomial.natDegree_map_eq_of_injective hinj_BM,
          Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
            Subtype.coe_injective]
      have hrM_deg : r_M.degree < s.card := by
        rw [hs_card]
        exact Polynomial.degree_map_le.trans_lt hr_deg
      have hrM_interp : r_M = Lagrange.interpolate s id (fun α ↦ r_M.eval α) :=
        Lagrange.eq_interpolate (Set.injOn_id (s : Set M)) hrM_deg
      let I : Subalgebra K_d M := integralClosure K_d M
      have hrM_coeff_mem : ∀ j : ℕ, r_M.coeff j ∈ I := fun j ↦ by
        rw [hrM_interp, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
        refine I.sum_mem fun α hα ↦ ?_
        have hα_roots : α ∈ QM.roots := Multiset.mem_toFinset.mp hα
        have hrα : r_M.eval α ∈ I := by
          change IsIntegral K_d (r_M.eval α)
          simpa [r_M, Polynomial.eval_map] using hr_eval_int α hα_roots
        have hα_int : α ∈ I :=
          hQ_alg_roots α ((Polynomial.mem_roots hQM_monic.ne_zero).mp hα_roots)
        rw [Polynomial.coeff_C_mul]
        refine I.mul_mem hrα ?_
        have hbasis : ∀ (t : Finset M), (∀ β ∈ t, β ∈ I) →
            ∀ l : ℕ, ((∏ β ∈ t, Polynomial.C ((α - β)⁻¹) *
              (Polynomial.X - Polynomial.C β)).coeff l) ∈ I := by
          intro t ht l
          induction t using Finset.induction_on generalizing l with
          | empty =>
            simp only [Finset.prod_empty, Polynomial.coeff_one]
            split_ifs <;> [exact I.one_mem; exact I.zero_mem]
          | @insert β t hβ ih =>
            rw [Finset.prod_insert hβ, Polynomial.coeff_mul]
            refine I.sum_mem fun x hx ↦
              I.mul_mem ?_ (ih (fun γ hγ ↦ ht γ (Finset.mem_insert_of_mem hγ)) x.2)
            have hβ_mem : β ∈ I := ht β (Finset.mem_insert_self β t)
            have hinv_mem : (α - β)⁻¹ ∈ I := by
              by_cases hab : α - β = 0
              · rw [hab, inv_zero]; exact I.zero_mem
              · have hdiff_int : IsIntegral K_d (α - β) := I.sub_mem hα_int hβ_mem
                let E := K_d⟮α - β⟯
                have _ : FiniteDimensional K_d E :=
                  IntermediateField.adjoin.finiteDimensional hdiff_int
                have _ : Algebra.IsAlgebraic K_d E := Algebra.IsAlgebraic.of_finite K_d E
                let z : E := (IntermediateField.AdjoinSimple.gen K_d (α - β))⁻¹
                have hz_int : IsIntegral K_d z :=
                  (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
                change IsIntegral K_d (algebraMap E M z)
                exact (isIntegral_algebraMap_iff (R := K_d) (A := E) (B := M) Subtype.coe_injective).mpr hz_int
            rw [Polynomial.coeff_C_mul]
            refine I.mul_mem hinv_mem ?_
            rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
            refine I.sub_mem ?_ ?_
            · split_ifs <;> [exact I.one_mem; exact I.zero_mem]
            · split_ifs <;> [exact hβ_mem; exact I.zero_mem]
        exact hbasis (s.erase α) (fun β hβ ↦ hQ_alg_roots β
          ((Polynomial.mem_roots hQM_monic.ne_zero).mp
            (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hβ).2))) j
      intro j
      refine mem_algPowSer_of_isIntegral_algClosure ?_
      change algebraMap B_d M (r_B.coeff j) ∈ I
      simpa [r_M, Polynomial.coeff_map] using hrM_coeff_mem j
  let r : (AlgPowSer k d)[X] := liftPolyAlg r_B hr_coeff
  have hr_map : r.map (AlgPowSer k d).val.toRingHom = r_B := liftPolyAlg_map r_B hr_coeff
  have hr_deg_alg : r.degree < Q.natDegree := by
    rwa [← Polynomial.degree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
      Subtype.coe_injective (p := r), hr_map]
  let q_PS : MvPowerSeries (Fin (d + 1)) k := (MvPowerSeries.finSuccEquiv k d).symm q_B
  have hq_mul : ((evalX0Alg k d Q : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) *
      q_PS = ((f - evalX0Alg k d r : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) := by
    apply (MvPowerSeries.finSuccEquiv k d).injective
    rw [map_mul, Subalgebra.coe_sub, map_sub, coe_evalX0Alg, coe_evalX0Alg, hr_map]
    have hq_apply : MvPowerSeries.finSuccEquiv k d q_PS = q_B :=
      (MvPowerSeries.finSuccEquiv k d).apply_symm_apply q_B
    rw [hq_apply]
    change (Q_B : PowerSeries B_d) * q_B = g - (r_B : PowerSeries B_d)
    exact (sub_eq_iff_eq_add.mpr hdiv_B.eq_mul_add).symm
  have hq_alg : q_PS ∈ AlgPowSer k (d + 1) := by
    let P : (AlgPowSer k (d + 1))[X] :=
      Polynomial.C (evalX0Alg k d Q) * Polynomial.X - Polynomial.C (f - evalX0Alg k d r)
    refine mem_algPowSer_of_isAlgebraic_root (P := P) ?_ ?_
    · intro hP0
      have h1 := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
        Polynomial.coeff_zero] at h1
      have hcoe := congrArg (fun x : AlgPowSer k (d + 1) ↦
        MvPowerSeries.finSuccEquiv k d (x : MvPowerSeries (Fin (d + 1)) k)) h1
      rw [coe_evalX0Alg, Subalgebra.coe_zero, map_zero] at hcoe
      apply hQ_B_dist.monic.ne_zero
      exact Polynomial.ext fun n ↦ by
        simpa [Q_B] using congrArg (PowerSeries.coeff n) hcoe
    · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
      rw [hq_mul, sub_self]
  refine ⟨⟨q_PS, hq_alg⟩, r, hr_deg_alg, Subtype.ext ?_⟩
  rw [Subalgebra.coe_add, Subalgebra.coe_mul, hq_mul, Subalgebra.coe_sub]
  ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma weierstrassDiv_distinguished_algPowSer {k : Type*} [Field k] [CharZero k] {d : ℕ} :
    ∀ (n : ℕ) (f : AlgPowSer k (d + 1)) (F : (AlgPowSer k d)[X]),
      F.natDegree = n →
      F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) →
      (let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      ∀ α : AlgCl k d, ((F.map (AlgPowSer k d).val.toRingHom).map
          (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
        IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) →
      ∃ (q : AlgPowSer k (d + 1)) (r : (AlgPowSer k d)[X]),
        r.degree < F.natDegree ∧ f = evalX0Alg k d F * q + evalX0Alg k d r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f F hdeg hF_dist hF_roots
    let B_d := MvPowerSeries (Fin d) k
    let K_d := FractionRing (MvPolynomial (Fin d) k)
    let L_d := FractionRing B_d
    let M := AlgCl k d
    let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
    have hinj_BM : Function.Injective (algebraMap B_d M) :=
      (FaithfulSMul.algebraMap_injective (FractionRing B_d) M).comp
        (IsFractionRing.injective B_d (FractionRing B_d))
    have _ : Module.IsTorsionFree B_d M :=
      Module.IsTorsionFree.of_smul_eq_zero fun {r x} h ↦ by
        rwa [Algebra.smul_def, mul_eq_zero, map_eq_zero_iff _ hinj_BM] at h
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF_dist.monic hdeg
      refine ⟨f, 0, by simp, by simp [hF1]⟩
    · have _ : IsIntegrallyClosed B_d := mv_normal k d
      let F_B : B_d[X] := F.map (AlgPowSer k d).val.toRingHom
      let F_L : L_d[X] := F_B.map (algebraMap B_d L_d)
      have hF_B_monic : F_B.Monic := hF_dist.monic.map _
      have hF_B_dist : F_B.IsDistinguishedAt (maximalIdeal B_d) :=
        isDistinguishedAt_coe_of_algPowSer hF_dist
      have hF_L_deg : F_L.natDegree = n := by
        dsimp only [F_L, F_B]
        rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective B_d L_d),
          Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
            Subtype.coe_injective, hdeg]
      have hF_L_splits : (F_L.map (algebraMap L_d M)).Splits := IsAlgClosed.splits _
      have hF_L_roots_ne : (F_L.map (algebraMap L_d M)).roots ≠ 0 := by
        intro h0
        have hc := hF_L_splits.natDegree_eq_card_roots
        rw [h0, Multiset.card_zero, Polynomial.natDegree_map_eq_of_injective
          (FaithfulSMul.algebraMap_injective L_d M), hF_L_deg] at hc
        omega
      obtain ⟨α, hα_mem⟩ := Multiset.exists_mem_of_ne_zero hF_L_roots_ne
      have hα_root_L : (F_L.map (algebraMap L_d M)).IsRoot α :=
        (Polynomial.mem_roots ((hF_B_monic.map _).map _).ne_zero).mp hα_mem
      have hα_root_B : (F_B.map (algebraMap B_d M)).IsRoot α := by
        rw [show algebraMap B_d M = (algebraMap L_d M).comp (algebraMap B_d L_d) from rfl,
          ← Polynomial.map_map]
        exact hα_root_L
      have hα_int_B : IsIntegral B_d α := ⟨F_B, hF_B_monic, by
        simpa [Polynomial.eval₂_eq_eval_map] using hα_root_B⟩
      let Q_B : B_d[X] := minpoly B_d α
      have hQ_B_monic : Q_B.Monic := minpoly.monic hα_int_B
      have hQ_B_dvd : Q_B ∣ F_B := minpoly.isIntegrallyClosed_dvd hα_int_B
        (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hα_root_B)
      have hQ_coeff : ∀ i : ℕ, Q_B.coeff i ∈ AlgPowSer k d :=
        monic_dvd_mem_algPowSer hF_dist.monic hQ_B_monic hQ_B_dvd
      let Q : (AlgPowSer k d)[X] := liftPolyAlg Q_B hQ_coeff
      have hQ_map : Q.map (AlgPowSer k d).val.toRingHom = Q_B := liftPolyAlg_map Q_B hQ_coeff
      have hQ_dist : Q.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) :=
        isDistinguishedAt_algPowSer_of_coe (hQ_map ▸ isDistinguishedAt_of_monic_dvd hF_B_dist
          hQ_B_monic hQ_B_dvd)
      have hQ_irred : Irreducible (Q_B.map (algebraMap B_d L_d)) := by
        have heq : Q_B.map (algebraMap B_d L_d) = minpoly L_d α := by
          change (minpoly B_d α).map (algebraMap B_d L_d) = minpoly L_d α
          exact (minpoly.isIntegrallyClosed_eq_field_fractions L_d M hα_int_B).symm
        rw [heq]
        exact minpoly.irreducible (hα_int_B.tower_top)
      have hQ_roots : ∀ β : M, (Q_B.map (algebraMap B_d M)).IsRoot β → IsIntegral K_d β := by
        intro β hβ
        apply hF_roots β
        change (F_B.map (algebraMap B_d M)).IsRoot β
        obtain ⟨C, hC⟩ := hQ_B_dvd
        rw [hC, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hβ, zero_mul]
      obtain ⟨F'_B, hF'_eq⟩ := hQ_B_dvd
      have hF'_monic : F'_B.Monic :=
        hQ_B_monic.of_mul_monic_left (hF'_eq ▸ hF_B_monic)
      have hF'_coeff : ∀ i : ℕ, F'_B.coeff i ∈ AlgPowSer k d :=
        monic_dvd_mem_algPowSer hF_dist.monic hF'_monic ⟨Q_B, hF'_eq.trans (mul_comm _ _)⟩
      let F' : (AlgPowSer k d)[X] := liftPolyAlg F'_B hF'_coeff
      have hF'_map : F'.map (AlgPowSer k d).val.toRingHom = F'_B :=
        liftPolyAlg_map F'_B hF'_coeff
      have hF_factor : F = Q * F' := by
        apply Polynomial.map_injective (AlgPowSer k d).val.toRingHom Subtype.coe_injective
        rw [Polynomial.map_mul, hQ_map, hF'_map]
        exact hF'_eq
      have hF'_dist : F'.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) :=
        isDistinguishedAt_algPowSer_of_coe (hF'_map ▸ isDistinguishedAt_of_monic_dvd hF_B_dist
          hF'_monic ⟨Q_B, hF'_eq.trans (mul_comm _ _)⟩)
      have hQ_pos : 1 ≤ Q.natDegree := by
        have h1 := minpoly.natDegree_pos (hα_int_B.tower_top (A := L_d))
        have h2 : (Q_B.map (algebraMap B_d L_d)).natDegree = Q.natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective B_d L_d),
            ← hQ_map, Polynomial.natDegree_map_eq_of_injective
              (f := (AlgPowSer k d).val.toRingHom) Subtype.coe_injective]
        have heq : Q_B.map (algebraMap B_d L_d) = minpoly L_d α :=
          (minpoly.isIntegrallyClosed_eq_field_fractions L_d M hα_int_B).symm
        rw [heq] at h2
        omega
      have hF'_deg : F'.natDegree < n := by
        have hsum : F.natDegree = Q.natDegree + F'.natDegree := by
          rw [hF_factor, hQ_dist.monic.natDegree_mul' hF'_dist.monic.ne_zero]
        omega
      have hF'_roots : ∀ β : M,
          (F'_B.map (algebraMap B_d M)).IsRoot β → IsIntegral K_d β := by
        intro β hβ
        apply hF_roots β
        change (F_B.map (algebraMap B_d M)).IsRoot β
        rw [hF'_eq, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hβ, mul_zero]
      obtain ⟨q₀, r₀, hr₀_deg, hf_eq⟩ :=
        weierstrassDiv_irred_algPowSer f Q hQ_dist (hQ_map ▸ hQ_irred) (hQ_map ▸ hQ_roots)
      obtain ⟨q₁, r₁, hr₁_deg, hq₀_eq⟩ :=
        ih F'.natDegree hF'_deg q₀ F' rfl hF'_dist (hF'_map ▸ hF'_roots)
      refine ⟨q₁, Q * r₁ + r₀, ?_, ?_⟩
      · have hdeg1 : (Q * r₁).degree < F.natDegree := by
          calc (Q * r₁).degree ≤ Q.degree + r₁.degree := Polynomial.degree_mul_le Q r₁
            _ = (Q.natDegree : WithBot ℕ) + r₁.degree := by
                rw [Polynomial.degree_eq_natDegree hQ_dist.monic.ne_zero]
            _ < (Q.natDegree : WithBot ℕ) + (F'.natDegree : WithBot ℕ) :=
                WithBot.add_lt_add_left WithBot.coe_ne_bot hr₁_deg
            _ = ((Q.natDegree + F'.natDegree : ℕ) : WithBot ℕ) := by push_cast; rfl
            _ = F.natDegree := by
                rw [← hQ_dist.monic.natDegree_mul' hF'_dist.monic.ne_zero, ← hF_factor]
        have hdeg0 : r₀.degree < F.natDegree := by
          refine hr₀_deg.trans_le ?_
          rw [Nat.cast_le, hF_factor, hQ_dist.monic.natDegree_mul' hF'_dist.monic.ne_zero]
          omega
        exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hdeg1 hdeg0)
      · rw [hf_eq, hq₀_eq, hF_factor, map_mul, map_add, map_mul]
        ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem weierstrassDiv_algPowSer {k : Type*} [Field k] [CharZero k] {d : ℕ}
    (f g : AlgPowSer k (d + 1))
    (hg_reg : (MvPowerSeries.finSuccEquiv k d
      (g : MvPowerSeries (Fin (d + 1)) k)).map (residue (MvPowerSeries (Fin d) k)) ≠ 0) :
    ∃ (q : AlgPowSer k (d + 1)) (r : (AlgPowSer k d)[X]),
      r.degree < ((MvPowerSeries.finSuccEquiv k d
        (g : MvPowerSeries (Fin (d + 1)) k)).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat ∧
      f = g * q + evalX0Alg k d r := by
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  obtain ⟨F, u, hF_dist, hF_deg, hg_eq⟩ := weierstrassPrep_algPowSer g hg_reg
  have hg0 : (g : MvPowerSeries (Fin (d + 1)) k) ≠ 0 := fun h0 ↦ hg_reg (by simp [h0])
  have hF_roots : ∀ α : M, ((F.map (AlgPowSer k d).val.toRingHom).map
      (algebraMap B_d M)).IsRoot α → IsIntegral K_d α := by
    have hF_B_dist :
        (F.map (AlgPowSer k d).val.toRingHom).IsDistinguishedAt (maximalIdeal B_d) :=
      isDistinguishedAt_coe_of_algPowSer hF_dist
    have hdvd : ((F.map (AlgPowSer k d).val.toRingHom : B_d[X]) : PowerSeries B_d) ∣
        MvPowerSeries.finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k) := by
      refine ⟨MvPowerSeries.finSuccEquiv k d (u.val : MvPowerSeries (Fin (d + 1)) k), ?_⟩
      have h1 := congrArg (fun x : AlgPowSer k (d + 1) ↦
        MvPowerSeries.finSuccEquiv k d (x : MvPowerSeries (Fin (d + 1)) k)) hg_eq
      rw [Subalgebra.coe_mul, map_mul, coe_evalX0Alg] at h1
      exact h1
    exact isIntegral_root_of_distinguished_dvd hg0 g.2 hF_B_dist hdvd
  obtain ⟨q₁, r, hr_deg, hf_eq⟩ :=
    weierstrassDiv_distinguished_algPowSer F.natDegree f F rfl hF_dist hF_roots
  refine ⟨(u⁻¹ : (AlgPowSer k (d + 1))ˣ) * q₁, r, hF_deg ▸ hr_deg, ?_⟩
  rw [hf_eq, hg_eq]
  congr 1
  calc evalX0Alg k d F * q₁
      = evalX0Alg k d F *
          ((u : AlgPowSer k (d + 1)) * (u⁻¹ : (AlgPowSer k (d + 1))ˣ)) * q₁ := by simp
    _ = (evalX0Alg k d F * (u : AlgPowSer k (d + 1))) *
          ((u⁻¹ : (AlgPowSer k (d + 1))ˣ) * q₁) := by ring

end WeierstrassDiv

end BigCohenMacaulay
end

section
-- AlgNoetherian
namespace BigCohenMacaulay

section Noetherian

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem isNoetherianRing_algPowSer (k : Type*) [Field k] [CharZero k] :
    ∀ d : ℕ, IsNoetherianRing (AlgPowSer k d)
  | 0 => by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases hbot : I = ⊥
    · rw [hbot]; exact Submodule.fg_bot
    · obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hau : IsUnit a := by
        rw [← IsLocalRing.notMem_maximalIdeal, maximalIdeal_algPowSer_eq_span_X k 0,
          Ideal.span_eq_bot.mpr (by rintro _ ⟨i, rfl⟩; exact Fin.elim0 i), Ideal.mem_bot]
        exact ha0
      have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I haI hau
      rw [htop]
      exact ⟨{1}, by simp⟩
  | d + 1 => by
    classical
    have _ : IsNoetherianRing (AlgPowSer k d) := isNoetherianRing_algPowSer k d
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases hbot : I = ⊥
    · rw [hbot]; exact Submodule.fg_bot
    obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hg_ps0 : (g : MvPowerSeries (Fin (d + 1)) k) ≠ 0 :=
      fun h0 ↦ hg0 (Subtype.ext h0)
    have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    obtain ⟨c, m, hm⟩ :=
      exists_shear_constantCoeff_finSuccEquiv_ne_zero (k := k) (d := d) hg_ps0
    let e := algShear k d c
    let g' := e g
    let I' := I.map e.toRingHom
    have hg'I' : g' ∈ I' := Ideal.mem_map_of_mem e.toRingHom hgI
    have hg'_reg : (MvPowerSeries.finSuccEquiv k d
        (g' : MvPowerSeries (Fin (d + 1)) k)).map
          (IsLocalRing.residue (MvPowerSeries (Fin d) k)) ≠ 0 := by
      intro h0
      have hcm := congrArg (PowerSeries.coeff m) h0
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff,
        MvPowerSeries.mem_maximalIdeal_iff_constantCoeff] at hcm
      exact hcm (Ne.isUnit (by
        dsimp only [g', e]
        rw [coe_algShear]
        exact hm))
    let n : ℕ := ((MvPowerSeries.finSuccEquiv k d
      (g' : MvPowerSeries (Fin (d + 1)) k)).map
        (IsLocalRing.residue (MvPowerSeries (Fin d) k))).order.toNat
    let Q := AlgPowSer k (d + 1) ⧸ Ideal.span {g'}
    let _ : Algebra (AlgPowSer k d) (AlgPowSer k (d + 1)) := (algShift k d).toAlgebra
    let _ : Algebra (AlgPowSer k d) Q :=
      Algebra.compHom Q (algShift k d)
    have hQ_fin : Module.Finite (AlgPowSer k d) Q := by
      rw [Module.finite_def]
      refine ⟨(Finset.range n).image
        (fun i ↦ Ideal.Quotient.mk (Ideal.span {g'}) (algX k (d + 1) 0 ^ i)), ?_⟩
      rw [eq_top_iff]
      intro q _
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨qf, r, hr_deg, hf_eq⟩ := weierstrassDiv_algPowSer f g' hg'_reg
      have hmk_eq : Ideal.Quotient.mk (Ideal.span {g'}) f =
          Ideal.Quotient.mk (Ideal.span {g'}) (evalX0Alg k d r) := by
        rw [hf_eq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr ⟨qf, rfl⟩), zero_add]
      rw [hmk_eq]
      have hr_nat : ∀ i ∈ r.support, i < n := fun i hi ↦ by
        have hi0 : r.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
        have hr0 : r ≠ 0 := fun h0 ↦ hi0 (by simp [h0])
        have hle : i ≤ r.natDegree := Polynomial.le_natDegree_of_ne_zero hi0
        have hlt : (r.natDegree : WithBot ℕ) < n := by
          rwa [← Polynomial.degree_eq_natDegree hr0]
        exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mp hlt)
      have heval_sum : evalX0Alg k d r = ∑ i ∈ r.support,
          algShift k d (r.coeff i) * (algX k (d + 1) 0) ^ i :=
        evalX0Alg_eq_sum r
      rw [heval_sum, map_sum]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [map_mul]
      have hsmul : Ideal.Quotient.mk (Ideal.span {g'}) (algShift k d (r.coeff i)) *
          Ideal.Quotient.mk (Ideal.span {g'}) (algX k (d + 1) 0 ^ i) =
          r.coeff i • Ideal.Quotient.mk (Ideal.span {g'}) (algX k (d + 1) 0 ^ i) := by
        rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hr_nat i hi), rfl⟩))
    have _ : IsNoetherian (AlgPowSer k d) Q := inferInstance
    let mkQ : AlgPowSer k (d + 1) →ₗ[AlgPowSer k d] Q :=
      (Ideal.Quotient.mkₐ (AlgPowSer k d) (Ideal.span {g'})).toLinearMap
    let I'_sub : Submodule (AlgPowSer k d) (AlgPowSer k (d + 1)) :=
      I'.restrictScalars (AlgPowSer k d)
    let I'_img : Submodule (AlgPowSer k d) Q := I'_sub.map mkQ
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian I'_img
    have hS_lift : ∀ s ∈ S, ∃ a ∈ I', mkQ a = s := by
      intro s hs
      have hs_mem : s ∈ I'_img := by rw [← hS]; exact Submodule.subset_span hs
      obtain ⟨a, ha, rfl⟩ := hs_mem
      exact ⟨a, ha, rfl⟩
    choose lift hlift_mem hlift_eq using fun s : S ↦ hS_lift s.1 s.2
    let T : Finset (AlgPowSer k (d + 1)) := insert g' (Finset.univ.image lift)
    have hI'_fg : I'.FG := by
      refine ⟨T, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hg'I'
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht'
          exact hlift_mem s
      · intro x hx
        have hmkx : mkQ x ∈ I'_img := ⟨x, hx, rfl⟩
        rw [← hS] at hmkx
        have hpre : ∀ y ∈ Submodule.span (AlgPowSer k d) (S : Set Q),
            ∃ t ∈ Ideal.span (T : Set (AlgPowSer k (d + 1))), mkQ t = y := by
          intro y hy
          refine Submodule.span_induction ?_ ⟨0, Ideal.zero_mem _, map_zero _⟩
            (fun _ _ _ _ ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩ ↦
              ⟨t₁ + t₂, Ideal.add_mem _ ht₁ ht₂, by rw [map_add, h1, h2]⟩)
            (fun c _ _ ⟨t, ht, h1⟩ ↦
              ⟨algShift k d c * t, Ideal.mul_mem_left _ _ ht, by
                have hsm : algShift k d c * t = c • t := rfl
                rw [hsm, map_smul, h1]⟩) hy
          intro s hs
          exact ⟨lift ⟨s, hs⟩, Ideal.subset_span (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hlift_eq ⟨s, hs⟩⟩
        obtain ⟨t, ht, hmt⟩ := hpre (mkQ x) hmkx
        have hsub : x - t ∈ Ideal.span {g'} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          have hx_mk : Ideal.Quotient.mk (Ideal.span {g'}) x = mkQ x := rfl
          have ht_mk : Ideal.Quotient.mk (Ideal.span {g'}) t = mkQ t := rfl
          rw [hx_mk, ht_mk, hmt, sub_self]
        have hsub_T : x - t ∈ Ideal.span (T : Set (AlgPowSer k (d + 1))) :=
          Ideal.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hsub
        have hadd : x = (x - t) + t := (sub_add_cancel x t).symm
        rw [hadd]
        exact Ideal.add_mem _ hsub_T ht
    have hI_eq : I = I'.map e.symm.toRingHom := by
      dsimp only [I']
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom = RingHom.id _ :=
        RingHom.ext fun x ↦ e.symm_apply_apply x
      rw [hcomp, Ideal.map_id]
    rw [hI_eq]
    exact hI'_fg.map _

end Noetherian

end BigCohenMacaulay
end

section
-- ArtinDiv
namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial PowerSeries

section TruncationAndOrder

variable {k : Type*} [Field k]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f - (f.truncTotal N : MvPowerSeries (Fin d) k) ∈
      maximalIdeal (MvPowerSeries (Fin d) k) ^ N := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)]
  exact MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow f N

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem sub_truncTotal_mem_maximalIdeal_pow_algPowSer {d : ℕ}
    (f : AlgPowSer k d) (N : ℕ) :
    f - algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)
        ((f : MvPowerSeries (Fin d) k).truncTotal N) ∈
      maximalIdeal (AlgPowSer k d) ^ N := by
  rw [mem_maximalIdeal_pow_iff_mvPowerSeries]
  exact sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries (f : MvPowerSeries (Fin d) k) N

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma finsupp_degree_add {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  classical
  change (a + b).sum (fun _ (n : ℕ) ↦ n) =
    a.sum (fun _ (n : ℕ) ↦ n) + b.sum (fun _ (n : ℕ) ↦ n)
  exact Finsupp.sum_add_index' (h := fun _ (n : ℕ) ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma coeff_eq_zero_of_mem_varsIdeal_pow {σ R : Type*} [CommRing R]
    {N : ℕ} {f : MvPowerSeries σ R} (hf : f ∈ varsIdeal σ R ^ N) :
    ∀ m : σ →₀ ℕ, m.degree < N → MvPowerSeries.coeff m f = 0 := by
  classical
  induction N generalizing f with
  | zero => intro m hm; exact (Nat.not_lt_zero _ hm).elim
  | succ N ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      have key : ∀ a ∈ varsIdeal σ R,
          ∀ m : σ →₀ ℕ, m.degree < N + 1 → MvPowerSeries.coeff m (a * b) = 0 := by
        intro a ha
        rw [varsIdeal_def] at ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨i, rfl⟩ m hm
          rw [MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 = Finsupp.single i 1
          · have hdeg1 : p.1.degree = 1 := by rw [hp1, Finsupp.degree_single]
            have hdeg_m : m.degree = p.1.degree + p.2.degree := by
              rw [← hp_sum, finsupp_degree_add]
            rw [ih hb p.2 (by omega), mul_zero]
          · rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
        · intro m _; rw [zero_mul, map_zero]
        · intro x y _ _ hx hy m hm; rw [add_mul, map_add, hx m hm, hy m hm, add_zero]
        · intro c x _ hx m hm
          rw [smul_eq_mul, mul_assoc, MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hdeg_m : m.degree = p.1.degree + p.2.degree := by
            rw [← hp_sum, finsupp_degree_add]
          rw [hx p.2 (by omega), mul_zero]
      exact key a ha
    · intro x y hx hy m hm
      rw [map_add, hx m hm, hy m hm, add_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N ↔ f.truncTotal N = 0 := by
  constructor
  · intro hf
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)] at hf
    ext m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    change (if m.degree < N then MvPowerSeries.coeff m f else 0) =
      (0 : MvPolynomial (Fin d) k).coeff m
    rw [show (0 : MvPolynomial (Fin d) k).coeff m = 0 from by simp]
    split_ifs with hm
    · exact coeff_eq_zero_of_mem_varsIdeal_pow hf m hm
    · rfl
  · intro h0
    have hsub := sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries f N
    rwa [h0, MvPolynomial.coe_zero, sub_zero] at hsub

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem mem_maximalIdeal_pow_mvPowerSeries_iff_coeff {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N ↔
      ∀ m : Fin d →₀ ℕ, m.degree < N → MvPowerSeries.coeff m f = 0 := by
  rw [mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal, MvPolynomial.ext_iff]
  constructor
  · intro h m hm
    have := h m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_left_iff.mpr (fun hn ↦ (hn hm).elim)]
      at this
    simpa using this
  · intro h m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    change (if m.degree < N then MvPowerSeries.coeff m f else 0) =
      (0 : MvPolynomial (Fin d) k).coeff m
    rw [show (0 : MvPolynomial (Fin d) k).coeff m = 0 from by simp]
    split_ifs with hm
    · exact h m hm
    · rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem exists_notMem_maximalIdeal_pow_of_ne_zero {d : ℕ}
    {g : MvPowerSeries (Fin d) k} (hg : g ≠ 0) :
    ∃ M : ℕ, g ∉ maximalIdeal (MvPowerSeries (Fin d) k) ^ M := by
  have hex : ∃ m : Fin d →₀ ℕ, MvPowerSeries.coeff m g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (MvPowerSeries.ext h)
  obtain ⟨m, hm⟩ := hex
  refine ⟨m.degree + 1, fun hmem ↦ hm ?_⟩
  exact (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff g (m.degree + 1)).mp hmem m
    (Nat.lt_succ_self _)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma coeff_mul_eq_sum_homogeneousComponent {d : ℕ}
    (f g : MvPowerSeries (Fin d) k) {d₁ d₂ : ℕ}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < d₁ → MvPowerSeries.coeff m f = 0)
    (hg : ∀ m : Fin d →₀ ℕ, m.degree < d₂ → MvPowerSeries.coeff m g = 0)
    {m : Fin d →₀ ℕ} (hm : m.degree = d₁ + d₂) :
    MvPowerSeries.coeff m (f * g) =
      MvPowerSeries.coeff m (f.homogeneousComponent d₁ * g.homogeneousComponent d₂) := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg_sum : p.1.degree + p.2.degree = d₁ + d₂ := by
    rw [← finsupp_degree_add, hp_sum, hm]
  by_cases hp1 : p.1.degree = d₁
  · have hp2 : p.2.degree = d₂ := by omega
    have h1 : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) =
        MvPowerSeries.coeff p.1 f := by
      rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h hp1).elim)]
    have h2 : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) =
        MvPowerSeries.coeff p.2 g := by
      rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h hp2).elim)]
    rw [h1, h2]
  · rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · have h1 : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]
      rw [hf p.1 hlt, h1, zero_mul, zero_mul]
    · have hp2 : p.2.degree < d₂ := by omega
      have h2 : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent,
          ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_lt hp2 h).elim)]
      rw [hg p.2 hp2, h2, mul_zero, mul_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries {d : ℕ}
    {f g : MvPowerSeries (Fin d) k} {c e : ℕ}
    (hf : f ∉ maximalIdeal (MvPowerSeries (Fin d) k) ^ (e + 1))
    (hfg : f * g ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ (c + e)) :
    g ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c := by
  by_contra hg
  have h1 : (f.truncTotal (e + 1)).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    exact fun h0 ↦ hf ((mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal f (e + 1)).mpr h0)
  have h2 : (g.truncTotal c).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    exact fun h0 ↦ hg ((mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal g c).mpr h0)
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := (f.truncTotal (e + 1)).support.exists_min_image
    Finsupp.degree h1
  obtain ⟨m₂, hm₂_mem, hm₂_min⟩ := (g.truncTotal c).support.exists_min_image
    Finsupp.degree h2
  set d₁ := m₁.degree
  set d₂ := m₂.degree
  have hd₁_le : d₁ ≤ e := by
    have hmem' := MvPolynomial.mem_support_iff.mp hm₁_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite] at hmem'
    by_contra hgt
    exact hmem' (ite_eq_right_iff.mpr fun h ↦ (hgt (by omega)).elim)
  have hd₂_lt : d₂ < c := by
    have hmem' := MvPolynomial.mem_support_iff.mp hm₂_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite] at hmem'
    by_contra hge
    exact hmem' (ite_eq_right_iff.mpr fun h ↦ (hge h).elim)
  have hf_below : ∀ m : Fin d →₀ ℕ, m.degree < d₁ → MvPowerSeries.coeff m f = 0 := by
    intro m hm
    by_contra hnz
    have hmem : m ∈ (f.truncTotal (e + 1)).support := by
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (by omega)).elim)]
      exact hnz
    have := hm₁_min m hmem
    omega
  have hg_below : ∀ m : Fin d →₀ ℕ, m.degree < d₂ → MvPowerSeries.coeff m g = 0 := by
    intro m hm
    by_contra hnz
    have hmem : m ∈ (g.truncTotal c).support := by
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (by omega)).elim)]
      exact hnz
    have := hm₂_min m hmem
    omega
  have hfc : f.homogeneousComponent d₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPowerSeries.coeff m₁) h0
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      map_zero] at h1
    have hmem' := MvPolynomial.mem_support_iff.mp hm₁_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)] at hmem'
    exact hmem' h1
  have hgc : g.homogeneousComponent d₂ ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPowerSeries.coeff m₂) h0
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      map_zero] at h1
    have hmem' := MvPolynomial.mem_support_iff.mp hm₂_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ (h hd₂_lt).elim)] at hmem'
    exact hmem' h1
  have hprod_ne : f.homogeneousComponent d₁ * g.homogeneousComponent d₂ ≠ 0 :=
    mul_ne_zero hfc hgc
  have hex : ∃ m : Fin d →₀ ℕ,
      MvPowerSeries.coeff m (f.homogeneousComponent d₁ * g.homogeneousComponent d₂) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod_ne (MvPowerSeries.ext h)
  obtain ⟨m, hm_ne⟩ := hex
  have hm_deg : m.degree = d₁ + d₂ := by
    by_contra hne
    apply hm_ne
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp1 : p.1.degree = d₁
    · have hp2 : p.2.degree ≠ d₂ := by
        intro h2
        apply hne
        rw [← hp_sum, finsupp_degree_add, hp1, h2]
      have hz : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)]
      rw [hz, mul_zero]
    · have hz : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]
      rw [hz, zero_mul]
  have hfg_m := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff (f * g) (c + e)).mp hfg m
    (by omega)
  rw [coeff_mul_eq_sum_homogeneousComponent f g hf_below hg_below hm_deg] at hfg_m
  exact hm_ne hfg_m

end TruncationAndOrder

section EvalCongruence

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem eval₂_sub_eval₂_mem_of_sub_mem {R A σ : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) (I : Ideal A) {x y : σ → A} (hxy : ∀ i, x i - y i ∈ I)
    (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ x P - MvPolynomial.eval₂ φ y P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, sub_self]; exact I.zero_mem
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X]
    have heq : MvPolynomial.eval₂ φ x p * x i - MvPolynomial.eval₂ φ y p * y i =
        (MvPolynomial.eval₂ φ x p - MvPolynomial.eval₂ φ y p) * x i +
          MvPolynomial.eval₂ φ y p * (x i - y i) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hxy i))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algShift_mem_maximalIdeal_pow {k : Type*} [Field k] {d N : ℕ}
    {f : AlgPowSer k d} (hf : f ∈ maximalIdeal (AlgPowSer k d) ^ N) :
    algShift k d f ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ N := by
  have hle : Ideal.map (algShift k d) (maximalIdeal (AlgPowSer k d)) ≤
      maximalIdeal (AlgPowSer k (d + 1)) := by
    rw [maximalIdeal_algPowSer_eq_span_X k d, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [algShift_algX, maximalIdeal_algPowSer_eq_span_X k (d + 1)]
    exact Ideal.subset_span ⟨i.succ, rfl⟩
  have hpow := Ideal.pow_right_mono hle N
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hf)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem shiftPS_mem_maximalIdeal_pow {k : Type*} [Field k] {d N : ℕ}
    {f : MvPowerSeries (Fin d) k} (hf : f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N) :
    shiftPS k d f ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ N := by
  have hle : Ideal.map (shiftPS k d) (maximalIdeal (MvPowerSeries (Fin d) k)) ≤
      maximalIdeal (MvPowerSeries (Fin (d + 1)) k) := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d), Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [shiftPS_X]
    exact MvPowerSeries.X_mem_maximalIdeal k i.succ
  have hpow := Ideal.pow_right_mono hle N
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hf)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem evalX0Alg_map_finSuccEquiv {k : Type*} [Field k] (d : ℕ)
    (u : MvPolynomial (Fin (d + 1)) k) :
    evalX0Alg k d ((MvPolynomial.finSuccEquiv k d u).map
        (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d))) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) u := by
  apply Subtype.ext
  apply (MvPowerSeries.finSuccEquiv k d).injective
  rw [coe_evalX0Alg, Polynomial.map_map]
  change ((Polynomial.map ((AlgPowSer k d).val.toRingHom.comp
      (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)))
      (MvPolynomial.finSuccEquiv k d u) : (MvPowerSeries (Fin d) k)[X]) :
      PowerSeries (MvPowerSeries (Fin d) k)) =
    MvPowerSeries.finSuccEquiv k d (u : MvPowerSeries (Fin (d + 1)) k)
  induction u using MvPolynomial.induction_on with
  | C c =>
    have hc₁ : (AlgPowSer k d).val.toRingHom
        ((algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) (MvPolynomial.C c)) =
        MvPowerSeries.C c := by
      change ((MvPolynomial.C c : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) =
        MvPowerSeries.C c
      exact MvPolynomial.coe_C c
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (MvPolynomial (Fin d) k)[X],
      Polynomial.algebraMap_eq, Polynomial.map_C, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
      hc₁, Polynomial.coe_C]
    change PowerSeries.C (MvPowerSeries.C c) =
      MvPowerSeries.finSuccEquiv k d
        ((MvPolynomial.C c : MvPolynomial (Fin (d + 1)) k) : MvPowerSeries (Fin (d + 1)) k)
    rw [MvPolynomial.coe_C, MvPowerSeries.finSuccEquiv_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.coe_add, MvPolynomial.coe_add]
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.coe_mul, MvPolynomial.coe_mul, hp]
    congr 1
    cases j using Fin.cases with
    | zero =>
      simp [MvPolynomial.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_zero]
    | succ i =>
      have hx₁ : (AlgPowSer k d).val.toRingHom
          ((algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) (MvPolynomial.X i)) =
          MvPowerSeries.X i := by
        change ((MvPolynomial.X i : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) =
          MvPowerSeries.X i
        exact MvPolynomial.coe_X i
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, RingHom.comp_apply, hx₁,
        Polynomial.coe_C, MvPolynomial.coe_X, MvPowerSeries.finSuccEquiv_X_succ]

end EvalCongruence

section DistinguishedModAndJacobian

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem polynomial_dvd_of_coe_dvd_powerSeries {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {p g : A[X]}
    (hp : p.IsDistinguishedAt (IsLocalRing.maximalIdeal A))
    (hdvd : (p : A⟦X⟧) ∣ (g : A⟦X⟧)) :
    p ∣ g := by
  have heq : Ideal.Quotient.mk (Ideal.span {p}) g = 0 := by
    apply hp.algEquivQuotient.injective
    rw [map_zero, Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    change Ideal.Quotient.mk (Ideal.span {(p : A⟦X⟧)}) (g : A⟦X⟧) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp heq)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem eq_zero_of_degree_lt_of_distinguished_dvd {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {Q f : A[X]}
    (hQ : Q.IsDistinguishedAt (IsLocalRing.maximalIdeal A))
    (hdeg : f.degree < Q.natDegree)
    (hdvd : (Q : A⟦X⟧) ∣ (f : A⟦X⟧)) :
    f = 0 := by
  by_contra hf0
  obtain ⟨q, hq⟩ := polynomial_dvd_of_coe_dvd_powerSeries hQ hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hf0 hq
  have hle : Q.natDegree ≤ f.natDegree := by
    rw [hq, hQ.monic.natDegree_mul' hq0]
    exact Nat.le_add_right _ _
  have hlt : f.natDegree < Q.natDegree := by
    rw [Polynomial.degree_eq_natDegree hf0] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg
  omega

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin r) R := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n ↦
    if h : ∃ j : Fin r, μ j = i then MvPolynomial.X (Classical.choose h)
    else MvPolynomial.C (a₀ i))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem restrictVarsHom_C {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (c : R) :
    restrictVarsHom μ a₀ (MvPolynomial.C c) = MvPolynomial.C c := by
  classical
  simp [restrictVarsHom]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem restrictVarsHom_X_apply {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (j : Fin r) :
    restrictVarsHom μ a₀ (MvPolynomial.X (μ j)) = MvPolynomial.X j := by
  classical
  dsimp only [restrictVarsHom]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  split_ifs with h
  · congr 1
    exact μ.injective (Classical.choose_spec h)
  · exact (h ⟨j, rfl⟩).elim

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem restrictVarsHom_X_of_notMem {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) {i : Fin n} (hi : i ∉ Set.range μ) :
    restrictVarsHom μ a₀ (MvPolynomial.X i) = MvPolynomial.C (a₀ i) := by
  classical
  dsimp only [restrictVarsHom]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (hi ⟨j, hj⟩).elim
  · rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem eval_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (b : Fin r → R) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval b (restrictVarsHom μ a₀ p) =
      MvPolynomial.eval (fun i ↦
        if h : ∃ j : Fin r, μ j = i then b (Classical.choose h) else a₀ i) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    by_cases h : ∃ j : Fin r, μ j = i
    · obtain ⟨j, rfl⟩ := h
      rw [restrictVarsHom_X_apply, MvPolynomial.eval_X, MvPolynomial.eval_X]
      split_ifs with h'
      · rw [μ.injective (Classical.choose_spec h')]
      · exact (h' ⟨j, rfl⟩).elim
    · rw [restrictVarsHom_X_of_notMem _ _ h, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp [h]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem pderiv_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (j : Fin r) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (restrictVarsHom μ a₀ p) =
      restrictVarsHom μ a₀ (MvPolynomial.pderiv (μ j) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hp, map_add, map_mul, map_mul]
    have hX : MvPolynomial.pderiv j (restrictVarsHom μ a₀ (MvPolynomial.X i)) =
        restrictVarsHom μ a₀ (MvPolynomial.pderiv (μ j) (MvPolynomial.X i)) := by
      by_cases h : ∃ j' : Fin r, μ j' = i
      · obtain ⟨j', rfl⟩ := h
        rw [restrictVarsHom_X_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
        by_cases hjj : j = j'
        · subst hjj; simp
        · have hne : μ j' ≠ μ j := fun heq ↦ hjj (μ.injective heq).symm
          simp [hjj, hne]
      · rw [restrictVarsHom_X_of_notMem _ _ h, MvPolynomial.pderiv_C]
        have hne : i ≠ μ j := fun heq ↦ h ⟨j, heq.symm⟩
        rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, map_zero]
    rw [hX]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem det_jacobiMatrixAt_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (h : Fin r → MvPolynomial (Fin n) R)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0) :
    (TauCeti.jacobiMatrixAt (fun j ↦ restrictVarsHom μ a₀ (h j)) (fun j ↦ a₀ (μ j))).det =
      ∏ j : Fin r, MvPolynomial.eval a₀ (MvPolynomial.pderiv (μ j) (h j)) := by
  classical
  let M := TauCeti.jacobiMatrixAt (fun j ↦ restrictVarsHom μ a₀ (h j)) (fun j ↦ a₀ (μ j))
  have hlower : M.IsLowerTriangular := by
    intro j j' hlt
    simp only [M, TauCeti.jacobiMatrixAt_apply, pderiv_restrictVarsHom, htri j j' hlt, map_zero]
  rw [Matrix.det_of_isLowerTriangular M hlower]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [M, TauCeti.jacobiMatrixAt_apply, pderiv_restrictVarsHom, eval_restrictVarsHom]
  have heq : (fun i : Fin n ↦
      if h : ∃ j' : Fin r, μ j' = i then a₀ (μ (Classical.choose h)) else a₀ i) = a₀ := by
    funext i
    split_ifs with h
    · rw [Classical.choose_spec h]
    · rfl
  rw [heq]

end DistinguishedModAndJacobian

end BigCohenMacaulay
end

section
-- ArtinJacobian
namespace BigCohenMacaulay

section JacobianReduction

open MvPolynomial
open scoped IntermediateField

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma pderiv_rename_eq_zero_of_notMem {R σ τ : Type*} [CommRing R]
    {f : σ → τ} (v : τ) (hv : v ∉ Set.range f) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv v (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, smul_zero, add_zero,
      MvPolynomial.pderiv_X, Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd ⟨i, h⟩ hv),
      smul_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma pderiv_eval₂_poly_of_pderiv_eq_zero {R σ : Type*} [CommRing R]
    (v : σ) (Q : Polynomial (MvPolynomial σ R))
    (hQ : ∀ i : ℕ, MvPolynomial.pderiv v (Q.coeff i) = 0) :
    MvPolynomial.pderiv v (Q.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v)) =
      Q.derivative.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v) := by
  classical
  have hQsum : Q = ∑ i ∈ Q.support, Polynomial.C (Q.coeff i) * Polynomial.X ^ i :=
    Q.as_sum_support_C_mul_X_pow
  have hL : MvPolynomial.pderiv v
      (Q.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v)) =
      ∑ i ∈ Q.support,
        Q.coeff i * ((i : MvPolynomial σ R) * (MvPolynomial.X v) ^ (i - 1)) := by
    conv_lhs =>
      rw [hQsum, ← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.coe_eval₂RingHom]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, Derivation.leibniz, hQ i, smul_zero, add_zero, smul_eq_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  have hR : Q.derivative.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v) =
      ∑ i ∈ Q.support,
        Q.coeff i * ((i : MvPolynomial σ R) * (MvPolynomial.X v) ^ (i - 1)) := by
    conv_lhs =>
      rw [hQsum, Polynomial.derivative_sum, ← Polynomial.coe_eval₂RingHom, map_sum,
        Polynomial.coe_eval₂RingHom]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, map_natCast]
  exact hL.trans hR.symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma clearDenom_mvPolynomial {A K σ : Type*} [CommRing A]
    [Field K] (ι : A →+* K)
    (hsurj : ∀ c : K, ∃ u v : A, ι v ≠ 0 ∧ c = ι u / ι v)
    (p : MvPolynomial σ K) :
    ∃ (v : A) (q : MvPolynomial σ A),
      ι v ≠ 0 ∧ MvPolynomial.map ι q = MvPolynomial.C (ι v) * p := by
  classical
  have hcoef : ∀ α : p.support, ∃ u v : A, ι v ≠ 0 ∧ p.coeff α.1 = ι u / ι v :=
    fun α ↦ hsurj (p.coeff α.1)
  choose u den hden_ne hcoeff_eq using hcoef
  let V : A := ∏ α : p.support, den α
  have hV_ne : ι V ≠ 0 := by
    dsimp only [V]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro α _
    exact hden_ne α
  let q : MvPolynomial σ A := ∑ α : p.support,
    MvPolynomial.monomial α.1 (u α * ∏ β ∈ Finset.univ.erase α, den β)
  refine ⟨V, q, hV_ne, ?_⟩
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  by_cases hα : α ∈ p.support
  · let α₀ : p.support := ⟨α, hα⟩
    dsimp only [q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α₀]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod, α₀]
      dsimp only [V]
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ (fun β ↦ ι (den β))
        (Finset.mem_univ ⟨α, hα⟩), hcoeff_eq ⟨α, hα⟩]
      have hd : ι (den ⟨α, hα⟩) ≠ 0 := hden_ne ⟨α, hα⟩
      field_simp [hd]
    · intro β _ hβα
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hβα (Subtype.ext h))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α₀))
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
    dsimp only [q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero, map_zero]
    intro β _
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ False.elim (hα (h ▸ β.2))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma clearDenom_poly_mvPolynomial {A K σ : Type*} [CommRing A]
    [Field K] (ι : A →+* K)
    (hsurj : ∀ c : K, ∃ u v : A, ι v ≠ 0 ∧ c = ι u / ι v)
    (Q : Polynomial (MvPolynomial σ K)) :
    ∃ (v : A) (Q₀ : Polynomial (MvPolynomial σ A)),
      ι v ≠ 0 ∧
      Q₀.map (MvPolynomial.map ι) = Polynomial.C (MvPolynomial.C (ι v)) * Q := by
  classical
  have hterm : ∀ i : Q.support, ∃ (v : A) (q : MvPolynomial σ A),
      ι v ≠ 0 ∧ MvPolynomial.map ι q = MvPolynomial.C (ι v) * Q.coeff i.1 :=
    fun i ↦ clearDenom_mvPolynomial ι hsurj (Q.coeff i.1)
  choose den q_coeff hden_ne hq_eq using hterm
  let V : A := ∏ i : Q.support, den i
  have hV_ne : ι V ≠ 0 := by
    dsimp only [V]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro i _
    exact hden_ne i
  let Q₀ : Polynomial (MvPolynomial σ A) := ∑ i : Q.support,
    Polynomial.monomial i.1
      (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, den j) * q_coeff i)
  refine ⟨V, Q₀, hV_ne, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hi : i ∈ Q.support
  · let i₀ : Q.support := ⟨i, hi⟩
    dsimp only [Q₀]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, map_mul,
        MvPolynomial.map_C, hq_eq i₀, i₀]
      dsimp only [V]
      rw [← mul_assoc, ← MvPolynomial.C_mul, map_prod, map_prod,
        Finset.prod_erase_mul Finset.univ (fun j ↦ ι (den j)) (Finset.mem_univ ⟨i, hi⟩)]
    · intro j _ hji
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hji (Subtype.ext h))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
    dsimp only [Q₀]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
    intro j _
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ False.elim (hi (h ▸ j.2))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma exists_poly_lift_to_fin_mvPolynomial {K L : Type*} [Field K] [Field L]
    [Algebra K L] {r : ℕ} (α : Fin r → L) (hAlg : ∀ j : Fin r, IsAlgebraic K (α j))
    (k : ℕ) (hk : k ≤ r) :
    let F := IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < k})
    let ev : MvPolynomial (Fin k) K →ₐ[K] L :=
      MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)
    ∀ x : F, ∃ p : MvPolynomial (Fin k) K, ev p = x.1 := by
  intro F ev x
  have hSub : F.toSubalgebra = Algebra.adjoin K (Set.image α {a : Fin r | a.1 < k}) := by
    refine IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ?_
    rintro _ ⟨a, _, rfl⟩
    exact hAlg a
  have hrange : Set.image α {a : Fin r | a.1 < k} =
      Set.range (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a.1, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, lt_of_lt_of_le a.isLt hk⟩, a.isLt, rfl⟩
  have hx_mem : x.1 ∈ ev.range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, ← hrange, ← hSub]
    exact x.2
  exact hx_mem

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma finPoly_eq_range_embed_eval {K : Type*} [CommRing K] (j : ℕ) :
    ∀ p : MvPolynomial (Fin (j + 1)) K,
      ∃ P : Polynomial (MvPolynomial (Fin j) K),
        p = P.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom
          (MvPolynomial.X (Fin.last j)) := by
  intro p
  let e : MvPolynomial (Fin (j + 1)) K →+* Polynomial (MvPolynomial (Fin j) K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (Fin.lastCases Polynomial.X (fun k ↦ Polynomial.C (MvPolynomial.X k)))
  refine ⟨e p, ?_⟩
  have hcomp :
      (Polynomial.eval₂RingHom (MvPolynomial.rename Fin.castSucc).toRingHom
        (MvPolynomial.X (Fin.last j))).comp e =
      RingHom.id (MvPolynomial (Fin (j + 1)) K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e]
    · intro i
      cases i using Fin.lastCases with
      | last => simp [e]
      | cast k => simp [e]
  exact (congrFun (congrArg DFunLike.coe hcomp) p).symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma extract_max_alg_basis
    {R₀ L : Type*} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [Field L] {n : ℕ}
    (toL : MvPolynomial (Fin n) R₀ →+* L)
    (hC_inj : Function.Injective
      (toL.comp (MvPolynomial.C : R₀ →+* MvPolynomial (Fin n) R₀))) :
    ∃ (S : Finset (Fin n)) (r : ℕ) (μ : Fin r ↪ Fin n) (K_S : Subfield L)
      (ιS : MvPolynomial S R₀ →+* K_S),
      (∀ j : Fin r, μ j ∉ S) ∧
      (∀ u : MvPolynomial S R₀, (ιS u : L) = toL (MvPolynomial.rename Subtype.val u)) ∧
      Function.Injective ιS ∧
      (∀ c : K_S, ∃ u v : MvPolynomial S R₀, ιS v ≠ 0 ∧ c = ιS u / ιS v) ∧
      (∀ j : Fin r, IsAlgebraic K_S (toL (MvPolynomial.X (μ j)))) ∧
      (∀ i : Fin n, i ∉ S → ∃ j : Fin r, μ j = i) := by
  classical
  let K₀ := FractionRing R₀
  let toK : K₀ →+* L := IsFractionRing.lift hC_inj
  have htoK_inj : Function.Injective toK := toK.injective
  let φK (S' : Finset (Fin n)) : MvPolynomial S' K₀ →+* L :=
    MvPolynomial.eval₂Hom toK (fun i ↦ toL (MvPolynomial.X i.1))
  let cands : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun S' ↦ Function.Injective (φK S'))
  have h_empty_mem : (∅ : Finset (Fin n)) ∈ cands := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcomp : φK ∅ =
        toK.comp (MvPolynomial.isEmptyRingEquiv K₀ (∅ : Finset (Fin n))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [φK, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        let e := MvPolynomial.isEmptyRingEquiv K₀ (∅ : Finset (Fin n))
        change toK c = toK (e (MvPolynomial.C c))
        exact congrArg toK ((e.apply_symm_apply c).symm.trans
          (congrArg e (MvPolynomial.isEmptyRingEquiv_symm_apply _ _ _)))
      · intro i; exact (Finset.notMem_empty i.1 i.2).elim
    rw [hcomp]
    exact htoK_inj.comp (RingEquiv.injective _)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, h_empty_mem⟩
  have hS_inj : Function.Injective (φK S) := (Finset.mem_filter.mp hS_mem).2
  let φS : MvPolynomial S R₀ →+* L :=
    toL.comp (MvPolynomial.rename (Subtype.val : S → Fin n)).toRingHom
  have hφS_factor : φS = (φK S).comp (MvPolynomial.map (algebraMap R₀ K₀)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φS, φK, toK, IsFractionRing.lift_algebraMap]
    · intro i; simp [φS, φK]
  have hφS_inj : Function.Injective φS := by
    rw [hφS_factor]
    exact hS_inj.comp (MvPolynomial.map_injective _ (IsFractionRing.injective R₀ K₀))
  let K_S : Subfield L :=
    { carrier := {x : L | ∃ u v : MvPolynomial S R₀, φS v ≠ 0 ∧ x = φS u / φS v}
      one_mem' := ⟨1, 1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * u₂, v₁ * v₂, by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂,
          by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hv₁ hv₂,
          mul_comm (φS v₁) (φS u₂)]
      neg_mem' := by
        rintro _ ⟨u, v, hv, rfl⟩
        exact ⟨-u, v, hv, by rw [map_neg, neg_div]⟩
      inv_mem' := by
        rintro x ⟨u, v, hv, rfl⟩
        by_cases hu : φS u = 0
        · refine ⟨0, 1, by simp, ?_⟩; simp [hu]
        · exact ⟨v, u, hu, by rw [inv_div]⟩ }
  let ιS : MvPolynomial S R₀ →+* K_S :=
    RingHom.codRestrict φS K_S (fun u ↦ ⟨u, 1, by simp, by simp⟩)
  have hιS_inj : Function.Injective ιS := fun x y hxy ↦ hφS_inj (congrArg Subtype.val hxy)
  have hιS_surj :
      ∀ c : K_S, ∃ u v : MvPolynomial S R₀, ιS v ≠ 0 ∧ c = ιS u / ιS v := by
    rintro ⟨x, u, v, hv, rfl⟩
    refine ⟨u, v, fun h0 ↦ hv (congrArg Subtype.val h0), Subtype.ext rfl⟩
  have htoK_mem : ∀ c : K₀, toK c ∈ K_S := fun c ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors R₀) c
    have hd_ne : algebraMap R₀ K₀ (den : R₀) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    have hden_L : φS (MvPolynomial.C (den : R₀)) ≠ 0 := by
      rw [hφS_factor, RingHom.comp_apply, MvPolynomial.map_C]
      change φK S (MvPolynomial.C (algebraMap R₀ K₀ (den : R₀))) ≠ 0
      simp only [φK, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact (map_ne_zero_iff toK htoK_inj).mpr hd_ne
    refine ⟨MvPolynomial.C num, MvPolynomial.C (den : R₀), hden_L, ?_⟩
    rw [eq_div_iff hden_L]
    have h1 := congrArg toK hnd
    rw [map_mul] at h1
    simp only [φS, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, toK, IsFractionRing.lift_algebraMap] at h1 ⊢
    exact h1
  let toKS : K₀ →+* K_S := RingHom.codRestrict toK K_S htoK_mem
  let φKS : MvPolynomial S K₀ →+* K_S :=
    MvPolynomial.eval₂Hom toKS (fun i ↦ ιS (MvPolynomial.X i))
  have hφKS_sub : K_S.subtype.comp φKS = φK S := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φKS, toKS, φK]
    · intro i; simp [φKS, ιS, φS, φK]
  have hφKS_inj : Function.Injective φKS := fun a b hab ↦
    hS_inj (by
      have := congrArg K_S.subtype hab
      change (K_S.subtype.comp φKS) a = (K_S.subtype.comp φKS) b at this
      rwa [hφKS_sub] at this)
  let T : Finset (Fin n) := Finset.univ \ S
  let eT : T ≃ Fin T.card := T.equivFin
  let μ : Fin T.card ↪ Fin n :=
    ⟨fun j ↦ (eT.symm j).1, Subtype.coe_injective.comp eT.symm.injective⟩
  have hμ_notMem : ∀ j : Fin T.card, μ j ∉ S :=
    fun j ↦ (Finset.mem_sdiff.mp (eT.symm j).2).2
  refine ⟨S, T.card, μ, K_S, ιS, hμ_notMem, fun u ↦ rfl, hιS_inj, hιS_surj, ?_, ?_⟩
  · intro j
    let S' : Finset (Fin n) := insert (μ j) S
    have hcard : S.card < S'.card := by
      rw [Finset.card_insert_of_notMem (hμ_notMem j)]; exact Nat.lt_succ_self _
    have hnot_inj : ¬ Function.Injective (φK S') := fun hinj ↦ by
      have hle := hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩)
      omega
    obtain ⟨p, hp0, hp_eval⟩ : ∃ p : MvPolynomial S' K₀, p ≠ 0 ∧ φK S' p = 0 := by
      by_contra hnone; push Not at hnone
      exact hnot_inj ((injective_iff_map_eq_zero _).mpr fun a ha ↦
        by_contra fun ha0 ↦ hnone a ha0 ha)
    let eOpt : Option S ≃ S' :=
      { toFun := fun o ↦ match o with
          | none => ⟨μ j, Finset.mem_insert_self _ _⟩
          | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        invFun := fun i ↦ if h : i.1 = μ j then none
          else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some i =>
            have hne : i.1 ≠ μ j := fun h ↦ hμ_notMem j (h ▸ i.2)
            simp [hne]
        right_inv := fun i ↦ by
          by_cases h : i.1 = μ j
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte] }
    let ePoly : MvPolynomial S' K₀ ≃ₐ[K₀] Polynomial (MvPolynomial S K₀) :=
      (MvPolynomial.renameEquiv K₀ eOpt.symm).trans (MvPolynomial.optionEquivLeft K₀ S)
    let q : Polynomial K_S := (ePoly p).map φKS
    have hq0 : q ≠ 0 :=
      (Polynomial.map_ne_zero_iff hφKS_inj).mpr ((ePoly.map_ne_zero_iff).mpr hp0)
    refine ⟨q, hq0, ?_⟩
    have hcomp : (Polynomial.aeval (toL (MvPolynomial.X (μ j)))).toRingHom.comp
        ((Polynomial.mapRingHom φKS).comp ePoly.toRingHom) = φK S' := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom]
        change Polynomial.aeval (toL (MvPolynomial.X (μ j)))
          (Polynomial.map φKS (ePoly (MvPolynomial.C c))) = φK S' (MvPolynomial.C c)
        dsimp only [ePoly]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
          MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
        have hc_eq : (K_S.subtype.comp φKS) (MvPolynomial.C c) = φK S (MvPolynomial.C c) :=
          congrFun (congrArg DFunLike.coe hφKS_sub) (MvPolynomial.C c)
        change K_S.subtype (φKS (MvPolynomial.C c)) = φK S' (MvPolynomial.C c)
        exact hc_eq.trans (by simp [φK])
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom]
        change Polynomial.aeval (toL (MvPolynomial.X (μ j)))
          (Polynomial.map φKS (ePoly (MvPolynomial.X i))) = φK S' (MvPolynomial.X i)
        dsimp only [ePoly]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        by_cases hi : i.1 = μ j
        · have he : eOpt.symm i = none := by dsimp [eOpt]; simp [hi]
          rw [he, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X]
          simp [φK, hi]
        · have he : eOpt.symm i = some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩ := by
            dsimp [eOpt]; simp [hi]
          rw [he, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
          let si : S := ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
          have hxi : (K_S.subtype.comp φKS) (MvPolynomial.X si) = φK S (MvPolynomial.X si) :=
            congrFun (congrArg DFunLike.coe hφKS_sub) _
          exact hxi.trans (by simp [φK, si])
    exact (congrFun (congrArg DFunLike.coe hcomp) p).trans hp_eval
  · intro i hi
    have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    exact ⟨eT ⟨i, hiT⟩, by simp [μ]⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma triangular_system_generates_in_field
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r : ℕ} (α : Fin r → L) (hAlg : ∀ j : Fin r, IsAlgebraic K (α j)) :
    ∃ (q : (j : Fin r) → Polynomial (MvPolynomial (Fin j.1) K)),
      (∀ j : Fin r, (q j).Monic) ∧
      (∀ j : Fin r,
        (q j).map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom =
          (minpoly (IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < j.1})) (α j)).map
            (IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom) ∧
      (∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K),
        MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩) p = 0 →
        p ∈ Ideal.span (Set.range (fun a : Fin k ↦
          let j : Fin r := ⟨a.1, lt_of_lt_of_le a.isLt hk⟩
          let inj : Fin (a.1 + 1) ↪ Fin k :=
            ⟨fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩,
              fun _ _ hb ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) hb)⟩
          MvPolynomial.rename inj
            ((q j).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom
              (MvPolynomial.X (Fin.last a.1)))))) := by
  classical
  let F : ℕ → IntermediateField K L := fun k ↦
    IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < k})
  let ev : (k : ℕ) → k ≤ r → MvPolynomial (Fin k) K →ₐ[K] L := fun k hk ↦
    MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)
  have hev_mem : ∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K), ev k hk p ∈ F k := by
    intro k hk p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact (F k).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact (F k).add_mem hp hq
    | mul_X p a hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact (F k).mul_mem hp (IntermediateField.subset_adjoin _ _
        ⟨⟨a.1, lt_of_lt_of_le a.isLt hk⟩, a.isLt, rfl⟩)
  let evSub (k : ℕ) (hk : k ≤ r) : MvPolynomial (Fin k) K →ₐ[K] (F k).toSubalgebra :=
    (ev k hk).codRestrict (F k).toSubalgebra (hev_mem k hk)
  have hevSub_surj : ∀ (k : ℕ) (hk : k ≤ r), Function.Surjective (evSub k hk) := by
    intro k hk x
    obtain ⟨p, hp⟩ := exists_poly_lift_to_fin_mvPolynomial α hAlg k hk x
    exact ⟨p, Subtype.ext hp⟩
  have hlift_poly : ∀ j : Fin r, ∃ (q : Polynomial (MvPolynomial (Fin j.1) K)),
      q.Monic ∧
      q.map (evSub j.1 (le_of_lt j.2)).toRingHom = minpoly (F j.1) (α j) := by
    intro j
    let m := minpoly (F j.1) (α j)
    have hm_monic : m.Monic := minpoly.monic (hAlg j).isIntegral.tower_top
    choose c hc using fun i : ℕ ↦ hevSub_surj j.1 (le_of_lt j.2) (m.coeff i)
    let d := m.natDegree
    let q : Polynomial (MvPolynomial (Fin j.1) K) :=
      Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (c i)
    have hq_monic : q.Monic := by
      have hdeg_sum : (∑ i ∈ Finset.range d, Polynomial.monomial i (c i)).degree <
          (d : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro i hi
        rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun t ht ↦
          Polynomial.coeff_monomial_of_ne _ (by have := Finset.mem_range.mp ht; omega)
      exact Polynomial.monic_X_pow_add hdeg_sum
    refine ⟨q, hq_monic, ?_⟩
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    dsimp only [q]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hid : i = d
    · subst hid
      simp only [↓reduceIte, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero, add_zero, map_one, ← Polynomial.leadingCoeff, hm_monic.leadingCoeff]
      intro t ht
      simp [(Finset.mem_range.mp ht).ne]
    · have hlt_or : i < d ∨ d < i := lt_or_gt_of_ne hid
      rcases hlt_or with hlt | hgt
      · simp only [hid, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_monomial_same]; exact hc i
        · intro t _ hti; simp [Polynomial.coeff_monomial, hti]
        · intro hi'; exact False.elim (hi' (Finset.mem_range.mpr hlt))
      · simp only [hid, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_zero, map_zero]
        · dsimp only [m, d] at hgt ⊢
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
        · intro t ht
          have hti : t ≠ i := fun h ↦ by have := Finset.mem_range.mp ht; omega
          simp [Polynomial.coeff_monomial, hti]
  choose q hq_monic hq_map using hlift_poly
  have hq_map' : ∀ j : Fin r, (q j).map (ev j.1 (le_of_lt j.2)).toRingHom =
      (minpoly (F j.1) (α j)).map (F j.1).val.toRingHom := fun j ↦ by
    have hcomp : (ev j.1 (le_of_lt j.2)).toRingHom =
        (F j.1).val.toRingHom.comp (evSub j.1 (le_of_lt j.2)).toRingHom := rfl
    rw [hcomp, ← Polynomial.map_map, hq_map j]
  let H_q (k : ℕ) (hk : k ≤ r) (a : Fin k) : MvPolynomial (Fin k) K :=
    let j : Fin r := ⟨a.1, lt_of_lt_of_le a.isLt hk⟩
    let inj : Fin (a.1 + 1) → Fin k :=
      fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩
    MvPolynomial.rename inj
      ((q j).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last a.1)))
  have hH_ideal : ∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K),
      ev k hk p = 0 → p ∈ Ideal.span (Set.range (H_q k hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk p hp
      have hp_const : p = MvPolynomial.C (p.coeff 0) := by
        ext α; have hα : α = 0 := Subsingleton.elim α 0; subst hα; simp
      rw [hp_const, MvPolynomial.aeval_C] at hp
      have hc0 : p.coeff 0 = 0 := (algebraMap K L).injective (by simpa using hp)
      rw [hp_const, hc0, map_zero]
      exact Ideal.zero_mem _
    | succ k ih =>
      intro hk p hp
      let j : Fin r := ⟨k, hk⟩
      let castEmb : MvPolynomial (Fin k) K →+* MvPolynomial (Fin (k + 1)) K :=
        (MvPolynomial.rename Fin.castSucc).toRingHom
      let Xk : MvPolynomial (Fin (k + 1)) K := MvPolynomial.X (Fin.last k)
      obtain ⟨P, hP_eq⟩ := finPoly_eq_range_embed_eval (K := K) k p
      let qk : Polynomial (MvPolynomial (Fin k) K) := q j
      let qm : Polynomial (MvPolynomial (Fin k) K) := P %ₘ qk
      let qq : Polynomial (MvPolynomial (Fin k) K) := P /ₘ qk
      have hdiv := Polynomial.modByMonic_add_div P qk
      have hp_decomp :
          p = qk.eval₂ castEmb Xk * qq.eval₂ castEmb Xk + qm.eval₂ castEmb Xk := by
        have h1 : p = (qm + qk * qq).eval₂ castEmb Xk := by rw [hdiv]; exact hP_eq
        rw [h1, Polynomial.eval₂_add, Polynomial.eval₂_mul, add_comm (qm.eval₂ castEmb Xk)]
      have hqm_deg : qm.degree < (minpoly (F k) (α j)).degree := by
        have h1 : qm.degree < qk.degree := Polynomial.degree_modByMonic_lt P (hq_monic j)
        have h2 : qk.degree = (minpoly (F k) (α j)).degree := by
          change (q j).degree = (minpoly (F j.1) (α j)).degree
          rw [← hq_map j, (hq_monic j).degree_map]
        exact h2 ▸ h1
      let toF : MvPolynomial (Fin k) K →+* F k := (evSub k (Nat.le_of_lt hk)).toRingHom
      have hcomp_eval : (ev (k + 1) hk : MvPolynomial (Fin (k + 1)) K →+* L).comp castEmb =
          (F k).val.toRingHom.comp toF := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [castEmb, toF, ev, evSub]
        · intro a
          rw [RingHom.comp_apply, RingHom.comp_apply]
          change ev (k + 1) hk (MvPolynomial.rename Fin.castSucc (MvPolynomial.X a)) =
            (F k).val (evSub k (Nat.le_of_lt hk) (MvPolynomial.X a))
          rw [MvPolynomial.rename_X]
          have hL : ev (k + 1) hk (MvPolynomial.X a.castSucc) =
              α ⟨a.1, lt_of_lt_of_le a.isLt (Nat.le_of_lt hk)⟩ := by
            dsimp only [ev]; rw [MvPolynomial.aeval_X]; simp
          have hR : (F k).val (evSub k (Nat.le_of_lt hk) (MvPolynomial.X a)) =
              α ⟨a.1, lt_of_lt_of_le a.isLt (Nat.le_of_lt hk)⟩ := by
            change ev k (Nat.le_of_lt hk) (MvPolynomial.X a) = _
            dsimp only [ev]; rw [MvPolynomial.aeval_X]
          exact hL.trans hR.symm
      have heval_poly : ∀ Q : Polynomial (MvPolynomial (Fin k) K),
          ev (k + 1) hk (Q.eval₂ castEmb Xk) =
            Polynomial.eval₂ (F k).val.toRingHom (α j) (Q.map toF) := fun Q ↦ by
        rw [← AlgHom.coe_toRingHom (ev (k + 1) hk), Polynomial.hom_eval₂,
          AlgHom.coe_toRingHom, hcomp_eval, Polynomial.eval₂_map]
        simp [Xk, ev, j]
      have hqm_ev : Polynomial.eval₂ (F k).val.toRingHom (α j) (qm.map toF) = 0 := by
        have hp_ev : ev (k + 1) hk p = 0 := hp
        rw [hp_decomp, map_add, map_mul, heval_poly qk, heval_poly qm] at hp_ev
        have hqk_zero : Polynomial.eval₂ (F k).val.toRingHom (α j) (qk.map toF) = 0 := by
          change Polynomial.eval₂ (algebraMap (↥(F j.1)) L) (α j)
            ((q j).map (evSub j.1 (le_of_lt j.2)).toRingHom) = 0
          rw [hq_map j, ← Polynomial.aeval_def]
          exact minpoly.aeval (F j.1) (α j)
        rw [hqk_zero, zero_mul, zero_add] at hp_ev
        exact hp_ev
      have hqm_zero : qm.map toF = 0 := by
        by_contra hnz
        have hqm_ev' : Polynomial.eval₂ (algebraMap (↥(F k)) L) (α j) (qm.map toF) = 0 :=
          hqm_ev
        have hdvd : minpoly (F k) (α j) ∣ qm.map toF :=
          minpoly.dvd (F k) (α j) (by simpa [Polynomial.aeval_def] using hqm_ev')
        have hle := Polynomial.degree_le_of_dvd hdvd hnz
        have hlt : (qm.map toF).degree < (minpoly (F k) (α j)).degree :=
          (Polynomial.degree_map_le (f := toF) (p := qm)).trans_lt hqm_deg
        exact absurd hle (not_le_of_gt hlt)
      have hqm_coeffs :
          ∀ i : ℕ, qm.coeff i ∈ Ideal.span (Set.range (H_q k (Nat.le_of_lt hk))) :=
        fun i ↦ ih (Nat.le_of_lt hk) (qm.coeff i) (by
          have := congrArg (fun r : Polynomial (F k) ↦ (r.coeff i).1) hqm_zero
          rw [Polynomial.coeff_map, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at this
          exact this)
      have hqm_mem : qm.eval₂ castEmb Xk ∈ Ideal.span (Set.range (H_q (k + 1) hk)) := by
        have hsum : qm = ∑ i ∈ qm.support, Polynomial.C (qm.coeff i) * Polynomial.X ^ i :=
          qm.as_sum_support_C_mul_X_pow
        rw [hsum, ← Polynomial.coe_eval₂RingHom, map_sum]
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        refine Ideal.mul_mem_right _ _ ?_
        have hsub : Ideal.map castEmb (Ideal.span (Set.range (H_q k (Nat.le_of_lt hk)))) ≤
            Ideal.span (Set.range (H_q (k + 1) hk)) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
          have ha_eq : castEmb (H_q k (Nat.le_of_lt hk) a) =
              H_q (k + 1) hk ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := by
            dsimp only [castEmb, H_q]
            change MvPolynomial.rename Fin.castSucc (MvPolynomial.rename _ _) =
              MvPolynomial.rename _ _
            rw [MvPolynomial.rename_rename]
            rfl
          rw [ha_eq]
          exact Ideal.subset_span ⟨⟨a.1, Nat.lt_succ_of_lt a.2⟩, rfl⟩
        exact hsub (Ideal.mem_map_of_mem castEmb (hqm_coeffs i))
      have hqk_mem : qk.eval₂ castEmb Xk ∈ Ideal.span (Set.range (H_q (k + 1) hk)) := by
        have hlast : H_q (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ = qk.eval₂ castEmb Xk := by
          dsimp only [H_q]
          have hid : (fun b : Fin (k + 1) ↦ (⟨b.1,
              lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt (Nat.lt_succ_self k))⟩ : Fin (k + 1))) =
              id := funext fun _ ↦ Fin.ext rfl
          rw [hid, MvPolynomial.rename_id]
          rfl
        rw [← hlast]
        exact Ideal.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
      rw [hp_decomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hqk_mem) hqm_mem
  exact ⟨q, hq_monic, hq_map', hH_ideal⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem exists_triangular_jacobian_of_prime
    {R₀ B : Type*} [CommRing R₀] [IsDomain R₀] [IsNoetherianRing R₀] [CharZero R₀]
    [CommRing B] [IsDomain B] (val : R₀ →+* B) (hval : Function.Injective val)
    {n : ℕ} (y : Fin n → B) :
    let P := RingHom.ker (MvPolynomial.eval₂Hom val y)
    ∃ (r : ℕ) (μ : Fin r ↪ Fin n) (h : Fin r → MvPolynomial (Fin n) R₀)
      (s : MvPolynomial (Fin n) R₀),
      (∀ j : Fin r, h j ∈ P) ∧
      (∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0) ∧
      (∀ j : Fin r, MvPolynomial.pderiv (μ j) (h j) ∉ P) ∧
      s ∉ P ∧
      ∀ g ∈ P, s * g ∈ Ideal.span (Set.range h) := by
  classical
  intro P
  let Q := MvPolynomial (Fin n) R₀ ⧸ P
  have _ : P.IsPrime := RingHom.ker_isPrime _
  let L := FractionRing Q
  let toL : MvPolynomial (Fin n) R₀ →+* L := (algebraMap Q L).comp (Ideal.Quotient.mk P)
  have htoL_zero : ∀ p, toL p = 0 ↔ p ∈ P := fun p ↦ by
    dsimp only [toL]
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective Q L),
      Ideal.Quotient.eq_zero_iff_mem]
  have hC_inj : Function.Injective
      (toL.comp (MvPolynomial.C : R₀ →+* MvPolynomial (Fin n) R₀)) :=
    (injective_iff_map_eq_zero _).mpr fun r hr ↦ by
      rw [RingHom.comp_apply, htoL_zero, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C] at hr
      exact hval (hr.trans (map_zero val).symm)
  obtain ⟨S, r, μ, K_S, ιS, hμ_notMem, hιS_val, hιS_inj, hιS_surj, hAlg, hS_compl⟩ :=
    extract_max_alg_basis toL hC_inj
  have hchar0_L : CharZero L := charZero_of_injective_ringHom hC_inj
  have _ : CharZero K_S := ⟨fun m n h ↦
    @Nat.cast_injective L _ hchar0_L m n (by simpa using congrArg K_S.subtype h)⟩
  let α : Fin r → L := fun j ↦ toL (MvPolynomial.X (μ j))
  obtain ⟨q, hq_monic, hq_map, hH_ideal⟩ :=
    triangular_system_generates_in_field (K := K_S) (L := L) α hAlg
  have hclear : ∀ j : Fin r, ∃ (den : MvPolynomial S R₀)
      (Q₀ : Polynomial (MvPolynomial (Fin j.1) (MvPolynomial S R₀))),
      ιS den ≠ 0 ∧
      Q₀.map (MvPolynomial.map ιS) = Polynomial.C (MvPolynomial.C (ιS den)) * q j := fun j ↦
    clearDenom_poly_mvPolynomial ιS hιS_surj (q j)
  choose denQ Q₀ hdenQ_ne hQ₀_eq using hclear
  let embedStep (k : ℕ) (hk : k ≤ r) :
      MvPolynomial (Fin k) (MvPolynomial S R₀) →+* MvPolynomial (Fin n) R₀ :=
    MvPolynomial.eval₂Hom (MvPolynomial.rename Subtype.val).toRingHom
      (fun a : Fin k ↦ MvPolynomial.X (μ ⟨a.1, lt_of_lt_of_le a.isLt hk⟩))
  let h : Fin r → MvPolynomial (Fin n) R₀ := fun j ↦
    ((Q₀ j).map (embedStep j.1 (le_of_lt j.2))).eval₂
      (RingHom.id (MvPolynomial (Fin n) R₀)) (MvPolynomial.X (μ j))
  have hembed_comp_toL : ∀ (k : ℕ) (hk : k ≤ r),
      toL.comp (embedStep k hk) =
      (MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)).toRingHom.comp
        (MvPolynomial.map ιS) := by
    intro k hk
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [embedStep, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact (hιS_val p).symm
    · intro a
      simp [embedStep, α]
  have hh_mem : ∀ j : Fin r, h j ∈ P := fun j ↦ by
    rw [← htoL_zero]
    dsimp only [h]
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval₂_map]
    rw [hembed_comp_toL j.1 (le_of_lt j.2), ← Polynomial.eval₂_map, hQ₀_eq j,
      Polynomial.eval₂_mul, Polynomial.eval₂_eq_eval_map (p := q j),
      show Polynomial.map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom (q j) =
        Polynomial.map (IntermediateField.adjoin K_S
          (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom
          (minpoly (IntermediateField.adjoin K_S
            (Set.image α {a : Fin r | a.1 < j.1})) (α j))
        from hq_map j,
      ← Polynomial.eval₂_eq_eval_map]
    change _ * Polynomial.eval₂
      (algebraMap (IntermediateField.adjoin K_S (Set.image α {a : Fin r | a.1 < j.1})) L)
      (α j) (minpoly _ (α j)) = 0
    rw [← Polynomial.aeval_def, minpoly.aeval _ (α j), mul_zero]
  have hembed_notMem_vars : ∀ (k : ℕ) (hk : k ≤ r) (j' : Fin r) (hkj : k ≤ j'.1)
      (p : MvPolynomial (Fin k) (MvPolynomial S R₀)),
      MvPolynomial.pderiv (μ j') (embedStep k hk p) = 0 := by
    intro k hk j' hkj p
    induction p using MvPolynomial.induction_on with
    | C u =>
      simp only [embedStep, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      refine pderiv_rename_eq_zero_of_notMem (μ j') ?_ u
      rintro ⟨i, hi⟩
      exact hμ_notMem j' (hi ▸ i.2)
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, add_zero]
    | mul_X p₁ a hp₁ =>
      simp only [embedStep, MvPolynomial.coe_eval₂Hom, map_mul,
        MvPolynomial.eval₂_X] at hp₁ ⊢
      rw [Derivation.leibniz, hp₁, smul_zero, add_zero, MvPolynomial.pderiv_X, Pi.single_apply,
        ite_eq_right_iff.mpr (fun heq ↦ by
          have ha : (⟨a.1, lt_of_lt_of_le a.isLt hk⟩ : Fin r) = j' := μ.injective heq
          have hval : a.1 = j'.1 := congrArg Fin.val ha
          omega), smul_zero]
  have hh_pderiv_zero : ∀ j j' : Fin r, j.1 < j'.1 →
      MvPolynomial.pderiv (μ j') (h j) = 0 := fun j j' hjj' ↦ by
    dsimp only [h]
    let Q₁ := (Q₀ j).map (embedStep j.1 (le_of_lt j.2))
    change MvPolynomial.pderiv (μ j')
      (Q₁.eval₂ (RingHom.id (MvPolynomial (Fin n) R₀)) (MvPolynomial.X (μ j))) = 0
    have hQsum : Q₁ = ∑ i ∈ Q₁.support, Polynomial.C (Q₁.coeff i) * Polynomial.X ^ i :=
      Q₁.as_sum_support_C_mul_X_pow
    conv_lhs =>
      rw [hQsum, ← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.coe_eval₂RingHom]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, Derivation.leibniz]
    have hc0 : MvPolynomial.pderiv (μ j') (Q₁.coeff i) = 0 := by
      dsimp only [Q₁]; rw [Polynomial.coeff_map]
      exact hembed_notMem_vars j.1 (le_of_lt j.2) j' (le_of_lt hjj') _
    have hX0 : MvPolynomial.pderiv (μ j')
        ((MvPolynomial.X (μ j) : MvPolynomial (Fin n) R₀) ^ i) = 0 := by
      rw [MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (μ.injective.ne (Fin.ne_of_lt hjj')), mul_zero]
    rw [hc0, hX0, smul_zero, smul_zero, add_zero]
  have hh_pderiv_diag : ∀ j : Fin r, MvPolynomial.pderiv (μ j) (h j) ∉ P := fun j hmem ↦ by
    rw [← htoL_zero] at hmem
    dsimp only [h] at hmem
    let Q₁ := (Q₀ j).map (embedStep j.1 (le_of_lt j.2))
    have hQ₁_zero : ∀ i : ℕ, MvPolynomial.pderiv (μ j) (Q₁.coeff i) = 0 := fun i ↦ by
      dsimp only [Q₁]; rw [Polynomial.coeff_map]
      exact hembed_notMem_vars j.1 (le_of_lt j.2) j le_rfl _
    rw [pderiv_eval₂_poly_of_pderiv_eq_zero (μ j) Q₁ hQ₁_zero] at hmem
    dsimp only [Q₁] at hmem
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.derivative_map, Polynomial.eval₂_map,
      hembed_comp_toL j.1 (le_of_lt j.2), ← Polynomial.eval₂_map, ← Polynomial.derivative_map,
      hQ₀_eq j, Polynomial.derivative_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_eq_eval_map (p := (q j).derivative), ← Polynomial.derivative_map,
      show Polynomial.map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom (q j) =
        Polynomial.map (IntermediateField.adjoin K_S
          (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom
          (minpoly (IntermediateField.adjoin K_S
            (Set.image α {a : Fin r | a.1 < j.1})) (α j))
        from hq_map j,
      Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map] at hmem
    have hden_ne : (K_S.subtype (ιS (denQ j))) ≠ 0 :=
      fun h0 ↦ hdenQ_ne j (K_S.subtype_injective h0)
    have hden_unit : ((MvPolynomial.aeval (fun a : Fin j.1 ↦
        α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom
          (MvPolynomial.C (ιS (denQ j)))) ≠ 0 := by
      simpa using hden_ne
    let F_j := IntermediateField.adjoin K_S (Set.image α {a : Fin r | a.1 < j.1})
    have hderiv_ne : Polynomial.eval₂ (algebraMap F_j L) (α j)
        (minpoly F_j (α j)).derivative ≠ 0 := by
      have hsep : (minpoly F_j (α j)).Separable :=
        (minpoly.irreducible (hAlg j).isIntegral.tower_top).separable
      simpa only [Polynomial.aeval_def] using
        hsep.aeval_derivative_ne_zero (minpoly.aeval F_j (α j))
    exact mul_ne_zero hden_unit hderiv_ne hmem
  let splitEquiv : Fin n ≃ S ⊕ Fin r :=
    { toFun := fun i ↦ if hi : i ∈ S then Sum.inl ⟨i, hi⟩
        else Sum.inr (Classical.choose (hS_compl i hi))
      invFun := fun s ↦ match s with
        | Sum.inl i => i.1
        | Sum.inr j => μ j
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, Classical.choose_spec (hS_compl i hi)]
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · simp only [hμ_notMem j, ↓reduceDIte]
          exact congrArg Sum.inr
            (μ.injective (Classical.choose_spec (hS_compl (μ j) (hμ_notMem j)))) }
  let embedR : MvPolynomial (Fin r) (MvPolynomial S R₀) →+* MvPolynomial (Fin n) R₀ :=
    embedStep r le_rfl
  let projR : MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin r) (MvPolynomial S R₀) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (fun i ↦ match splitEquiv i with
        | Sum.inl s => MvPolynomial.C (MvPolynomial.X s)
        | Sum.inr j => MvPolynomial.X j)
  have hembed_proj : embedR.comp projR = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [embedR, projR, embedStep]
    · intro i
      simp only [RingHom.comp_apply]
      cases hsp : splitEquiv i with
      | inl s =>
        have hi : i = s.1 := (splitEquiv.left_inv i).symm.trans (congrArg splitEquiv.symm hsp)
        dsimp only [projR]
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rw [hsp, hi]
        simp [embedR, embedStep]
      | inr j =>
        have hi : i = μ j := (splitEquiv.left_inv i).symm.trans (congrArg splitEquiv.symm hsp)
        dsimp only [projR]
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rw [hsp, hi]
        simp [embedR, embedStep]
  let H_in (a : Fin r) : MvPolynomial (Fin r) K_S :=
    let inj : Fin (a.1 + 1) → Fin r :=
      fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩
    MvPolynomial.rename inj
      ((q a).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last a.1)))
  have hH_in_proj : ∀ a : Fin r,
      MvPolynomial.map ιS (projR (h a)) = MvPolynomial.C (ιS (denQ a)) * H_in a := fun a ↦ by
    have hcomp_inj : projR.comp (embedStep a.1 (le_of_lt a.2)) = (MvPolynomial.rename
        (fun b : Fin a.1 ↦ (⟨b.1, lt_trans b.isLt a.2⟩ : Fin r))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro u
        simp only [RingHom.comp_apply, embedStep, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C]
        induction u using MvPolynomial.induction_on with
        | C c => simp [projR]
        | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
        | mul_X p s hp =>
          rw [map_mul, map_mul, MvPolynomial.rename_X, hp]
          simp only [projR, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
          have hsp : splitEquiv s.1 = Sum.inl s := by simp [splitEquiv, s.2]
          rw [hsp]
          exact (map_mul MvPolynomial.C p (MvPolynomial.X s)).symm
      · intro b
        simp only [RingHom.comp_apply, embedStep, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, projR]
        have hsp : splitEquiv (μ ⟨b.1, lt_of_lt_of_le b.isLt (le_of_lt a.2)⟩) =
            Sum.inr ⟨b.1, lt_trans b.isLt a.2⟩ :=
          splitEquiv.apply_symm_apply (Sum.inr ⟨b.1, lt_trans b.isLt a.2⟩)
        rw [hsp]
    have hproj_X : projR (MvPolynomial.X (μ a)) = MvPolynomial.X a := by
      have hsp : splitEquiv (μ a) = Sum.inr a :=
        splitEquiv.apply_symm_apply (Sum.inr a)
      simp [projR, hsp]
    dsimp only [h, H_in]
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval₂_map, hcomp_inj, hproj_X,
      Polynomial.hom_eval₂, MvPolynomial.map_X]
    let renA : MvPolynomial (Fin a.1) (MvPolynomial S R₀) →+*
        MvPolynomial (Fin r) (MvPolynomial S R₀) :=
      (MvPolynomial.rename (fun b : Fin a.1 ↦ (⟨b.1, lt_trans b.isLt a.2⟩ : Fin r))).toRingHom
    let renB : MvPolynomial (Fin (a.1 + 1)) K_S →+* MvPolynomial (Fin r) K_S :=
      (MvPolynomial.rename (fun b : Fin (a.1 + 1) ↦
        (⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩ : Fin r))).toRingHom
    have hcomm : (MvPolynomial.map ιS).comp renA =
        (renB.comp (MvPolynomial.rename Fin.castSucc).toRingHom).comp
          (MvPolynomial.map ιS) := by
      apply MvPolynomial.ringHom_ext
      · intro u; simp [renA, renB]
      · intro b; simp [renA, renB, Fin.castSucc]
    rw [show (Q₀ a).eval₂ ((MvPolynomial.map ιS).comp renA) (MvPolynomial.X a) =
        ((Q₀ a).map (MvPolynomial.map ιS)).eval₂
          (renB.comp (MvPolynomial.rename Fin.castSucc).toRingHom)
          (renB (MvPolynomial.X (Fin.last a.1))) from by
        rw [hcomm, ← Polynomial.eval₂_map]; congr 1; simp [renB, Fin.last],
      ← Polynomial.hom_eval₂, hQ₀_eq a, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, renB]
  have hgen_mul : ∀ g ∈ P, ∃ s_g : MvPolynomial S R₀,
      ιS s_g ≠ 0 ∧ (MvPolynomial.rename Subtype.val s_g) * g ∈ Ideal.span (Set.range h) := by
    intro g hg
    have hev_g : (MvPolynomial.aeval fun a : Fin r ↦ α ⟨a.1, lt_of_lt_of_le a.isLt le_rfl⟩)
        (MvPolynomial.map ιS (projR g)) = 0 := by
      change (MvPolynomial.aeval
          fun a : Fin r ↦ α ⟨a.1, lt_of_lt_of_le a.isLt le_rfl⟩).toRingHom
        (MvPolynomial.map ιS (projR g)) = 0
      rw [← RingHom.comp_apply, ← hembed_comp_toL r le_rfl, RingHom.comp_apply,
        show embedStep r le_rfl (projR g) = g from by
          change (embedR.comp projR) g = g; rw [hembed_proj]; rfl,
        htoL_zero]
      exact hg
    have hmem_span := hH_ideal r le_rfl (MvPolynomial.map ιS (projR g)) hev_g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem_span
    choose v_c c₀ hv_c hc₀ using fun a : Fin r ↦
      clearDenom_mvPolynomial ιS hιS_surj (c a)
    let V : MvPolynomial S R₀ := (∏ a : Fin r, v_c a) * (∏ a : Fin r, denQ a)
    have hV_ne : ιS V ≠ 0 := by
      dsimp only [V]
      rw [map_mul, map_prod, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hv_c a)
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hdenQ_ne a)
    let c₁ : Fin r → MvPolynomial (Fin r) (MvPolynomial S R₀) := fun a ↦
      MvPolynomial.C ((∏ b ∈ Finset.univ.erase a, v_c b) *
        (∏ b ∈ Finset.univ.erase a, denQ b)) * c₀ a
    have hmap_eq : MvPolynomial.map ιS (MvPolynomial.C V * projR g) =
        MvPolynomial.map ιS (∑ a : Fin r, c₁ a * projR (h a)) := by
      rw [map_mul, MvPolynomial.map_C, ← hc, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_eq_mul]
      change MvPolynomial.C (ιS V) * (c a * H_in a) =
        (MvPolynomial.map ιS) (c₁ a * projR (h a))
      rw [map_mul (MvPolynomial.map ιS), hH_in_proj a]
      dsimp only [c₁]
      rw [map_mul (MvPolynomial.map ιS), MvPolynomial.map_C, hc₀ a]
      dsimp only [V]
      simp only [map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ MvPolynomial.C (ιS (v_c b)))
          (Finset.mem_univ a),
        ← Finset.mul_prod_erase Finset.univ (fun b ↦ MvPolynomial.C (ιS (denQ b)))
          (Finset.mem_univ a)]
      ring
    have hproj_eq : MvPolynomial.C V * projR g = ∑ a : Fin r, c₁ a * projR (h a) :=
      (MvPolynomial.map_injective ιS hιS_inj) hmap_eq
    have happly := congrArg embedR hproj_eq
    rw [map_mul,
      show embedR (MvPolynomial.C V) = MvPolynomial.rename Subtype.val V from
        MvPolynomial.eval₂_C _ _ V,
      show embedR (projR g) = g from by
        change (embedR.comp projR) g = g; rw [hembed_proj]; rfl,
      map_sum] at happly
    refine ⟨V, hV_ne, ?_⟩
    rw [happly]
    refine Ideal.sum_mem _ fun a _ ↦ ?_
    rw [map_mul, show embedR (projR (h a)) = h a from by
      change (embedR.comp projR) (h a) = h a; rw [hembed_proj]; rfl]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
  have hP_fg : P.FG := IsNoetherian.noetherian P
  obtain ⟨G, hG⟩ := hP_fg
  choose s_g hs_g_ne hs_g_mem using fun g : G ↦ hgen_mul g.1 (hG ▸ Ideal.subset_span g.2)
  let s_S : MvPolynomial S R₀ := ∏ g : G, s_g g
  have hs_S_ne : ιS s_S ≠ 0 := by
    dsimp only [s_S]; rw [map_prod, Finset.prod_ne_zero_iff]; exact fun g _ ↦ hs_g_ne g
  let s : MvPolynomial (Fin n) R₀ := MvPolynomial.rename Subtype.val s_S
  refine ⟨r, μ, h, s, hh_mem, hh_pderiv_zero, hh_pderiv_diag, ?_, ?_⟩
  · rw [← htoL_zero]
    intro h0
    exact hs_S_ne (Subtype.ext ((hιS_val s_S).trans h0))
  · intro g hg
    rw [← hG] at hg
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Ideal.zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha) hg
    intro g₀ hg₀
    let g_idx : G := ⟨g₀, hg₀⟩
    have hs_dvd : MvPolynomial.rename Subtype.val (s_g g_idx) ∣ s :=
      map_dvd (MvPolynomial.rename Subtype.val)
        (Finset.dvd_prod_of_mem s_g (Finset.mem_univ g_idx))
    obtain ⟨q_s, hqs⟩ := hs_dvd
    rw [hqs, mul_assoc, mul_left_comm]
    exact Ideal.mul_mem_left _ q_s (hs_g_mem g_idx)

end JacobianReduction

end BigCohenMacaulay
end

section
-- ArtinApprox

section
-- hensel
open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem henselianRing_of_le (hJI : J ≤ I) [HenselianRing R I] : HenselianRing R J where
  jac := hJI.trans HenselianRing.jac
  is_henselian f hf a₀ ha hu := by
    have := isLocalHom_of_le_jacobson_bot _ (hJI.trans HenselianRing.jac)
    have hder : IsUnit (f.derivative.eval a₀) := isUnit_of_map_unit _ _ hu
    obtain ⟨a, hfa, haa⟩ := HenselianRing.is_henselian f hf a₀ (hJI ha)
      (hder.map (Quotient.mk I))
    obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a₀ (a - a₀)
    have hunit : IsUnit (c * (a - a₀) + f.derivative.eval a₀) := by
      have := isLocalHom_of_le_jacobson_bot _ (HenselianRing.jac (I := I))
      apply isUnit_of_map_unit (Quotient.mk I)
      simpa [map_add, map_mul, Quotient.eq_zero_iff_mem.2 haa] using
        hder.map (Quotient.mk I)
    refine ⟨a, hfa, (J.unit_mul_mem_iff_mem hunit).1 ?_⟩
    have heq : (c * (a - a₀) + f.derivative.eval a₀) * (a - a₀) = -f.eval a₀ := by
      have hsum : a₀ + (a - a₀) = a := by ring
      rw [hsum, hfa.eq_zero] at hc
      linear_combination hc
    rw [heq]
    exact J.neg_mem ha

end Ideal
namespace Polynomial

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private theorem eval_mul_mul_pow_eq {R : Type*} [CommRing R] (g : R[X]) {k : ℕ}
    (hk : g.natDegree = k + 1) {U V : R} (hVU : V * U = 1) :
    g.eval (g.coeff 0 * V) * U ^ (k + 1) = g.coeff 0 * (X ^ (k + 1) +
      ∑ i ∈ Finset.range (k + 1), C (g.coeff (i + 1) * g.coeff 0 ^ i) * X ^ (k - i)).eval U := by
  rw [eval_eq_sum_range, hk, Finset.sum_range_succ']
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, pow_zero, mul_one,
    add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : U ^ (k + 1) = U ^ (k - i) * U ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hi
    omega
  rw [hik]
  calc g.coeff (i + 1) * (g.coeff 0 * V) ^ (i + 1) * (U ^ (k - i) * U ^ (i + 1))
      = g.coeff 0 * (g.coeff (i + 1) * g.coeff 0 ^ i * U ^ (k - i)) * (V * U) ^ (i + 1) := by ring
    _ = g.coeff 0 * (g.coeff (i + 1) * g.coeff 0 ^ i * U ^ (k - i)) := by
      rw [hVU, one_pow, mul_one]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private theorem exists_mem_eval_eq_zero {R : Type*} [CommRing R] {J : Ideal R}
    [HenselianRing R J] (g : R[X]) (hcJ : g.coeff 0 ∈ J)
    (hu₁ : IsUnit (g.coeff 1)) : ∃ b ∈ J, g.eval b = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, J.zero_mem, Subsingleton.elim _ _⟩
  have := _root_.isLocalHom_of_le_jacobson_bot _ (HenselianRing.jac (R := R) (I := J))
  set c := g.coeff 0
  set u := g.coeff 1 with hu

  obtain ⟨k, hk⟩ : ∃ k, g.natDegree = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ not_isUnit_zero (M₀ := R) ?_
    rwa [hu, coeff_eq_zero_of_natDegree_lt (by omega)] at hu₁

  set m : R[X] :=
    X ^ (k + 1) + ∑ i ∈ Finset.range (k + 1), C (g.coeff (i + 1) * c ^ i) * X ^ (k - i) with hm
  have hmonic : m.Monic := by
    refine monic_X_pow_add ((degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ ↦ ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : k - i < k + 1))

  have hmap : m.map (Ideal.Quotient.mk J) = X ^ k * (X + C (Ideal.Quotient.mk J u)) := by
    have hc0 : Ideal.Quotient.mk J c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hcJ
    simp [hm, Polynomial.map_sum, Finset.sum_range_succ', pow_succ, hc0, ← hu]
    ring
  obtain ⟨U, hU, hUu⟩ := HenselianRing.is_henselian (I := J) m hmonic (-u)
    (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, hmap]
      simp)
    (by
      rw [← eval_map_apply, ← derivative_map, hmap]
      simpa [derivative_mul, derivative_X_pow] using (hu₁.neg.map (Ideal.Quotient.mk J)).pow k)
  have hUunit : IsUnit U := by
    apply isUnit_of_map_unit (Ideal.Quotient.mk J)
    rw [Ideal.Quotient.eq.mpr hUu]
    exact hu₁.neg.map _
  set V := hUunit.unit⁻¹
  have hVU : (V : R) * U = 1 := hUunit.val_inv_mul
  have hkey : g.eval (c * V) * U ^ (k + 1) = c * m.eval U := eval_mul_mul_pow_eq g hk hVU
  refine ⟨c * V, J.mul_mem_right _ hcJ, ?_⟩
  rw [hU.eq_zero, mul_zero] at hkey
  exact ((hUunit.pow (k + 1)).mul_left_eq_zero).1 hkey

end Polynomial

namespace BCMHensel
open Polynomial IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [HenselianLocalRing A] {J : Ideal A}
  {r : ℕ}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma step (hJ : J ≤ maximalIdeal A) (P : A[X]) (d : A)
    (h0 : P.eval 0 ∈ Ideal.span {d ^ 2} * J)
    (h1 : P.derivative.eval 0 - d ∈ Ideal.span {d ^ 2} * J) :
    ∃ z ∈ J, P.eval z = 0 := by
  obtain ⟨w, hw, hw'⟩ := Ideal.mem_span_singleton_mul.mp h0
  obtain ⟨v, hv, hv'⟩ := Ideal.mem_span_singleton_mul.mp h1
  have h₀ : P.coeff 0 = d^2 * w := by rw [coeff_zero_eq_eval_zero, hw']
  have h₁ : P.coeff 1 = d * (d * v + 1) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one] at hv'
    rw [mul_add, mul_one, ← mul_assoc, ← sq, hv', sub_add_cancel]
  let Q : A[X] := X * (X * P.divX.divX.comp (C d * X) + C (d * v + 1)) + C w
  have hu : IsUnit (d * v + 1) := by
    rw [← notMem_maximalIdeal]
    intro h
    have he := (maximalIdeal A).sub_mem h (hJ (J.mul_mem_left d hv))
    rw [add_sub_cancel_left] at he
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr he)
  have : HenselianRing A J := Ideal.henselianRing_of_le hJ
  obtain ⟨t,ht,hq⟩ := Polynomial.exists_mem_eval_eq_zero Q
    (by simpa [Q,coeff_zero_eq_eval_zero] using hw)
    (by simpa [Q, coeff_X_mul] using hu)
  refine ⟨d * t, J.mul_mem_left d ht, ?_⟩
  have hp : P = X * (X * P.divX.divX + C (d * (d * v + 1))) + C (d^2*w) := by
    rw [← h₀, ← h₁, ← coeff_divX (p := P) (n := 0), X_mul_divX_add, X_mul_divX_add]
  calc P.eval (d*t) = d^2 * Q.eval t := by
          conv_lhs => rw [hp]
          simp only [Q,eval_add,eval_mul,eval_C,eval_X,eval_comp]
          ring
       _ = 0 := by rw [hq,mul_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def line (a : Fin r → A) (i : Fin r) :
    MvPolynomial (Fin r) A →+* A[X] :=
  MvPolynomial.eval₂Hom C fun j ↦ if j = i then X + C (a j) else C (a j)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma line_eval (a : Fin r → A) (i : Fin r) (p : MvPolynomial (Fin r) A) (z : A) :
    (line a i p).eval z = MvPolynomial.eval (fun j ↦ if j = i then z + a j else a j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [line]
  | add p q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.eval_X]
    by_cases hj : j = i <;> simp [line,hj]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma line_zero (a : Fin r → A) (i : Fin r) (p : MvPolynomial (Fin r) A) :
    (line a i p).eval 0 = MvPolynomial.eval a p := by simp [line_eval]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma line_deriv (a : Fin r → A) (i : Fin r) (p : MvPolynomial (Fin r) A) :
    derivative (line a i p) = line a i (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [line]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,derivative_mul,hp,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    have hx : derivative (line a i (MvPolynomial.X j)) =
        line a i (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      by_cases hj : j = i <;> simp [line,MvPolynomial.pderiv_X,hj]
    rw [hx]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem liftTri [CharZero A] {a : Fin r → A} {f : Fin r → MvPolynomial (Fin r) A}
    (htri : ∀ i j : Fin r, i < j → MvPolynomial.pderiv j (f i) = 0)
    (hJ : J ≤ maximalIdeal A)
    (hmem : ∀ i, MvPolynomial.eval a (f i) ∈
      Ideal.span {(TauCeti.jacobiMatrixAt f a).det ^ 2} * J) :
    ∃ b, (∀ i, MvPolynomial.eval b (f i) = 0) ∧ ∀ i, b i - a i ∈ J := by
  classical
  let d := fun i ↦ MvPolynomial.eval a (MvPolynomial.pderiv i (f i))
  let L (s : Finset (Fin r)) := Ideal.span {(∏ i ∈ s, d i)^2} * J
  have hL (s : Finset (Fin r)) : L s ≤ J := Ideal.mul_le_right
  have hdet : (TauCeti.jacobiMatrixAt f a).det = ∏ i, d i := by
    apply Matrix.det_of_isLowerTriangular
    intro i j hij
    simp [htri i j hij]
  rw [hdet] at hmem
  have aux (s : Finset (Fin r)) (hup : ∀ i ∈ s, ∀ j, i < j → j ∈ s)
      (b : Fin r → A) (hb : ∀ j, b j - a j ∈ L s)
      (hsol : ∀ i ∉ s, MvPolynomial.eval b (f i) = 0) :
      ∃ c, (∀ i, MvPolynomial.eval c (f i) = 0) ∧ ∀ i, c i - a i ∈ J := by
    induction s using Finset.strongInductionOn generalizing b with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with hs | hs
      · exact ⟨b, fun i ↦ hsol i (by simp [hs]), fun i ↦ hL s (hb i)⟩
      let i := s.min' hs
      have hi : i ∈ s := s.min'_mem hs
      have hm : L s = Ideal.span {d i ^ 2} * L (s.erase i) := by
        unfold L
        rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← mul_pow,
          Finset.mul_prod_erase _ _ hi]
      have hle : L s ≤ L (s.erase i) := hm.le.trans Ideal.mul_le_right
      have hsub : L Finset.univ ≤ L s := by
        refine Ideal.mul_mono ?_ le_rfl
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd
          (Finset.prod_dvd_prod_of_subset s _ d (Finset.subset_univ _)) _)
      have hdiff (p : MvPolynomial (Fin r) A) :
          MvPolynomial.eval b p - MvPolynomial.eval a p ∈ L s :=
        BigCohenMacaulay.eval₂_sub_eval₂_mem_of_sub_mem (RingHom.id A) _ hb p
      obtain ⟨z,hz,hz0⟩ := step ((hL (s.erase i)).trans hJ)
        (line b i (f i)) (d i) (by
          rw [line_zero, ← hm]
          exact sub_add_cancel (MvPolynomial.eval b (f i)) (MvPolynomial.eval a (f i)) ▸
            (L s).add_mem (hdiff (f i)) (hsub (hmem i))) (by
          rw [line_deriv,line_zero, ← hm]
          exact hdiff _)
      rw [line_eval] at hz0
      refine ih (s.erase i) (Finset.erase_ssubset hi) ?_
        (fun j ↦ if j = i then z + b j else b j) ?_ ?_
      · intro j hj k hjk
        have hj' := (Finset.mem_erase.mp hj).2
        exact Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (s.min'_le j hj') hjk).ne',
          hup j hj' k hjk⟩
      · intro j
        split
        · rw [add_sub_assoc]
          exact (L _).add_mem hz (hle (hb j))
        · exact hle (hb j)
      · intro j hj
        by_cases he : j = i
        · exact he.symm ▸ hz0
        have hj' : j ∉ s := fun h ↦ hj (Finset.mem_erase.mpr ⟨he,h⟩)
        have hji : j < i := lt_of_not_ge fun h ↦ hj' (hup i hi j (lt_of_le_of_ne h (Ne.symm he)))
        have hc : derivative (line b i (f j)) = 0 := by rw [line_deriv,htri j i hji,map_zero]
        rw [← line_eval, ← hsol j hj', ← line_zero b i, eq_C_of_derivative_eq_zero hc,eval_C,eval_C]
  exact aux Finset.univ (by simp) a (by intro i; rw [sub_self]; exact zero_mem _) (by simp)
end BCMHensel
end
namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial PowerSeries

section ShearTransport

variable (k : Type*) [Field k] (d : ℕ)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def shearPolyAlg (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
noncomputable def shearPolyHom (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (shearPolyAlg k d c) (shearPolyAlg k d (-c))
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPolyAlg]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPolyAlg,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPolyAlg]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPolyAlg,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
@[simp]
theorem shearPolyHom_symm (c : Fin d → k) :
    (shearPolyHom k d c).symm = shearPolyHom k d (-c) :=
  AlgEquiv.ext fun _ ↦ rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma coe_algShear_symm (c : Fin d → k) (f : AlgPowSer k (d + 1)) :
    (((algShear k d c).symm f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (shearPS k d c).symm (f : MvPowerSeries (Fin (d + 1)) k) := by
  apply (shearPS k d c).injective
  rw [← coe_algShear, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem shearPS_coe_mvPolynomial (c : Fin d → k) (p : MvPolynomial (Fin (d + 1)) k) :
    shearPS k d c (p : MvPowerSeries (Fin (d + 1)) k) =
      ((shearPolyHom k d c p : MvPolynomial (Fin (d + 1)) k) :
        MvPowerSeries (Fin (d + 1)) k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, (shearPolyHom k d c).commutes, MvPolynomial.algebraMap_eq]
    simp only [MvPolynomial.coe_C]
    change (shearPS k d c) (algebraMap k (MvPowerSeries (Fin (d + 1)) k) a) =
      algebraMap k (MvPowerSeries (Fin (d + 1)) k) a
    exact (shearPS k d c).commutes a
  | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.coe_mul, map_mul, hp]
    congr 1
    rw [MvPolynomial.coe_X, shearPS_apply, MvPowerSeries.subst_X (hasSubst_shearFamily k d c)]
    have hj : (shearPolyHom k d c (MvPolynomial.X j) : MvPolynomial (Fin (d + 1)) k) =
        shearPolyAlg k d c (MvPolynomial.X j) := rfl
    have hsf : shearFamily k d c j = Fin.cases (MvPowerSeries.X 0)
        (fun i ↦ MvPowerSeries.X i.succ + MvPowerSeries.C (c i) * MvPowerSeries.X 0) j := rfl
    rw [hj, shearPolyAlg, MvPolynomial.aeval_X, hsf]
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero, MvPolynomial.coe_X]
    | succ i =>
      simp only [Fin.cases_succ, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_C,
        MvPolynomial.coe_X]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem algShear_symm_algebraMap (c : Fin d → k) (p : MvPolynomial (Fin (d + 1)) k) :
    (algShear k d c).symm (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) p) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))
        ((shearPolyHom k d c).symm p) := by
  apply Subtype.ext
  have hcoe : ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) p :
      AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (p : MvPowerSeries (Fin (d + 1)) k) := rfl
  rw [coe_algShear_symm, shearPolyHom_symm, shearPS_symm_apply, hcoe, ← shearPS_apply]
  exact shearPS_coe_mvPolynomial k d (-c) p

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem shearPS_symm_mem_maximalIdeal_pow (c : Fin d → k) (M : ℕ)
    {g : MvPowerSeries (Fin (d + 1)) k}
    (hg : g ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ M) :
    (shearPS k d c).symm g ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ M := by
  have hle : Ideal.map (shearPS k d c).symm.toRingHom
      (maximalIdeal (MvPowerSeries (Fin (d + 1)) k)) ≤
      maximalIdeal (MvPowerSeries (Fin (d + 1)) k) := by
    conv_lhs =>
      rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin (d + 1))]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change (shearPS k d c).symm (X j) ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
    rw [shearPS_symm_apply, MvPowerSeries.subst_X (hasSubst_shearFamily k d (-c))]
    cases j using Fin.cases with
    | zero =>
      change X 0 ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
      exact MvPowerSeries.X_mem_maximalIdeal k (0 : Fin (d + 1))
    | succ i =>
      change X i.succ + C (-c i) * X 0 ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
      exact Ideal.add_mem _ (MvPowerSeries.X_mem_maximalIdeal k i.succ)
        (Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal k (0 : Fin (d + 1))))
  have hpow := Ideal.pow_right_mono hle M
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hg)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem eval₂_shearPS {n : ℕ} (c : Fin d → k)
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom (fun j ↦ shearPS k d c (y j))
        (MvPolynomial.map (shearPolyHom k d c).toRingHom p) =
      shearPS k d c (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y p) := by
  rw [MvPolynomial.eval₂_map]
  have hcomp : MvPolynomial.coeToMvPowerSeries.ringHom.comp (shearPolyHom k d c).toRingHom =
      (shearPS k d c).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply RingHom.ext
    intro r
    exact (shearPS_coe_mvPolynomial k d c r).symm
  rw [hcomp]
  exact (MvPolynomial.hom_eval₂ p MvPolynomial.coeToMvPowerSeries.ringHom
    (shearPS k d c).toRingHom y).symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem eval₂_algShear_symm {n : ℕ} (c : Fin d → k)
    (a' : Fin n → AlgPowSer k (d + 1))
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
        (fun j ↦ (algShear k d c).symm (a' j)) p =
      (algShear k d c).symm
        (MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a'
          (MvPolynomial.map (shearPolyHom k d c).toRingHom p)) := by
  rw [MvPolynomial.eval₂_map]
  have h1 : (algShear k d c).symm.toRingHom.comp
      ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))).comp
        (shearPolyHom k d c).toRingHom) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) := by
    apply RingHom.ext
    intro r
    change (algShear k d c).symm
      (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))
        ((shearPolyHom k d c) r)) = _
    rw [algShear_symm_algebraMap, AlgEquiv.symm_apply_apply]
  have hhom := MvPolynomial.hom_eval₂ p
    ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))).comp
      (shearPolyHom k d c).toRingHom)
    (algShear k d c).symm.toRingHom a'
  rw [h1] at hhom
  exact hhom.symm

end ShearTransport

section ApproxSteps

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma approx_step_unit {k : Type*} [Field k] [CharZero k] {d m n r : ℕ}
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (s : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hδ_unit : MvPowerSeries.constantCoeff
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) ≠ 0)
    (hs_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y s ≠ 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (c : ℕ) :
    ∃ a : Fin n → AlgPowSer k (d + 1),
      (∀ i : Fin m, MvPolynomial.eval₂
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a (F i) = 0) ∧
      (∀ j : Fin n,
        (a j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
          maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ c) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let valA : A →+* B := A.val.toRingHom
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  obtain ⟨M_s, hs_notMem⟩ := exists_notMem_maximalIdeal_pow_of_ne_zero hs_ne
  let K : ℕ := max (max c M_s) 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hc_le : c ≤ K := le_trans (le_max_left c M_s) (le_max_left _ 1)
  have hMs_le : M_s ≤ K := le_trans (le_max_right c M_s) (le_max_left _ 1)
  let a₀ : Fin n → A := fun j ↦ algHom ((y j).truncTotal K)
  have ha₀_sub : ∀ j : Fin n, (a₀ j : B) - y j ∈ maximalIdeal B ^ K := fun j ↦ by
    have hsub := Submodule.neg_mem _ (sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries (y j) K)
    rw [neg_sub] at hsub
    exact hsub
  let hA : Fin r → MvPolynomial (Fin n) A := fun j ↦ MvPolynomial.map algHom (h j)
  let hR : Fin r → MvPolynomial (Fin r) A := fun j ↦ restrictVarsHom μ a₀ (hA j)
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  have hval_eval : ∀ p : MvPolynomial (Fin n) R₀,
      valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom p)) =
        MvPolynomial.eval₂ coeHom (fun j ↦ (a₀ j : B)) p := by
    intro p
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
      RingHom.id_comp]
    have hhom := MvPolynomial.hom_eval₂ p algHom valA a₀
    rw [show valA.comp algHom = coeHom from rfl] at hhom
    exact hhom
  have hA_tri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (hA j) = 0 := by
    intro j j' hlt
    rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
  have hdet_eq : (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det =
      MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) := by
    rw [det_jacobiMatrixAt_restrictVarsHom μ a₀ hA hA_tri]
    rw [map_prod, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_map]
  have hdet_sub : valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
      MvPolynomial.eval₂ coeHom y δ₀ ∈ maximalIdeal B ^ K := by
    rw [hdet_eq, hval_eval]
    exact eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha₀_sub δ₀
  have hdet_mem_m : valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
      MvPolynomial.eval₂ coeHom y δ₀ ∈ maximalIdeal B :=
    Ideal.pow_le_self hK_pos.ne' hdet_sub
  have hdet_const : MvPowerSeries.constantCoeff
      (valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det) ≠ 0 := by
    have hc0 : MvPowerSeries.constantCoeff
        (valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
          MvPolynomial.eval₂ coeHom y δ₀) = 0 := by
      simpa using MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hdet_mem_m
    rw [map_sub, sub_eq_zero] at hc0
    rw [hc0]
    exact hδ_unit
  have hdet_unit : IsUnit (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det :=
    (isUnit_algPowSer_iff _).mpr hdet_const
  let J : Ideal A := maximalIdeal A ^ K
  have hJ_le : J ≤ maximalIdeal A := Ideal.pow_le_self hK_pos.ne'
  have hh_mem : ∀ k' : Fin r, MvPolynomial.eval (fun j ↦ a₀ (μ j)) (hR k') ∈ J :=
    fun k' ↦ by
      have heq : (fun i : Fin n ↦
          if h' : ∃ j : Fin r, μ j = i then a₀ (μ (Classical.choose h'))
          else a₀ i) = a₀ := by
        funext i
        split_ifs with h'
        · rw [Classical.choose_spec h']
        · rfl
      rw [eval_restrictVarsHom, heq, mem_maximalIdeal_pow_iff_mvPowerSeries]
      change valA (MvPolynomial.eval a₀ (hA k')) ∈ maximalIdeal B ^ K
      rw [hval_eval (h k')]
      have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha₀_sub (h k')
      rwa [hh_zero k', sub_zero] at hdiff
  have htriR : ∀ i j : Fin r, i < j → MvPolynomial.pderiv j (hR i) = 0 := by
    intro i j hij
    rw [pderiv_restrictVarsHom, hA_tri i j hij, map_zero]
  obtain ⟨b,hb_sol,hb_mem⟩ := BCMHensel.liftTri (a := fun j ↦ a₀ (μ j)) htriR hJ_le (by
    rw [Ideal.span_singleton_eq_top.mpr (hdet_unit.pow 2), Ideal.top_mul]
    exact hh_mem)
  let a : Fin n → A := fun i ↦
    if h' : ∃ j : Fin r, μ j = i then b (Classical.choose h') else a₀ i
  have ha_sub_a₀ : ∀ i : Fin n, a i - a₀ i ∈ J := fun i ↦ by
    dsimp only [a]
    split_ifs with h'
    · have hj := hb_mem (Classical.choose h')
      rwa [Classical.choose_spec h'] at hj
    · rw [sub_self]; exact J.zero_mem
  have ha_sub_y : ∀ i : Fin n, (a i : B) - y i ∈ maximalIdeal B ^ K := fun i ↦ by
    have h1 : (a i : B) - (a₀ i : B) ∈ maximalIdeal B ^ K :=
      (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub_a₀ i)
    have hsum := Ideal.add_mem _ h1 (ha₀_sub i)
    have hadd : (a i : B) - (a₀ i : B) + ((a₀ i : B) - y i) = (a i : B) - y i := by ring
    rwa [hadd] at hsum
  refine ⟨a, ?_, fun j ↦ Ideal.pow_le_pow_right hc_le (ha_sub_y j)⟩
  have ha_h : ∀ k' : Fin r, MvPolynomial.eval₂ algHom a (h k') = 0 := fun k' ↦ by
    have h1 : MvPolynomial.eval₂ algHom a (h k') = MvPolynomial.eval a (hA k') := by
      simp [hA, MvPolynomial.eval]
    rw [h1, ← eval_restrictVarsHom μ a₀ b (hA k')]
    exact hb_sol k'
  have has_ne : MvPolynomial.eval₂ algHom a s ≠ 0 := by
    intro h0
    have hval0 : MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s = 0 := by
      have h1 := congrArg valA h0
      rw [map_zero] at h1
      have heq : valA (MvPolynomial.eval₂ algHom a s) =
          MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s :=
        MvPolynomial.hom_eval₂ s algHom valA a
      exact heq.symm.trans h1
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha_sub_y s
    rw [hval0, zero_sub, neg_mem_iff] at hdiff
    exact hs_notMem (Ideal.pow_le_pow_right hMs_le hdiff)
  intro i
  have hmul0 : MvPolynomial.eval₂ algHom a (s * F i) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun p q _ _ hp hq ↦ by simp [hp, hq])
      (fun c' p _ hp ↦ by simp [smul_eq_mul, hp]) (hspan i)
    rintro _ ⟨k', rfl⟩
    exact ha_h k'
  rw [MvPolynomial.eval₂_mul] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left has_ne

section DistinguishedPolySetup

private abbrev RedVar (e n : ℕ) := Fin e ⊕ (Fin n × Fin (2 * e))

private abbrev RedRing (k : Type*) [Field k] (d e n : ℕ) :=
  MvPolynomial (RedVar e n) (MvPolynomial (Fin d) k)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def liftToRedPoly (k : Type*) [Field k] (d e n : ℕ) :
    MvPolynomial (Fin (d + 1)) k →+* (RedRing k d e n)[X] :=
  (Polynomial.mapRingHom MvPolynomial.C).comp (MvPolynomial.finSuccEquiv k d).toRingHom

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def redQ (k : Type*) [Field k] (d e n : ℕ) : (RedRing k d e n)[X] :=
  Polynomial.X ^ e +
    ∑ l : Fin e, Polynomial.C (MvPolynomial.X (Sum.inl l : RedVar e n)) * Polynomial.X ^ l.1

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma redQ_tail_degree_lt (k : Type*) [Field k] (d e n : ℕ) (_he : 0 < e) :
    (∑ l : Fin e, Polynomial.C (MvPolynomial.X (Sum.inl l : RedVar e n)) *
        Polynomial.X ^ l.1 : (RedRing k d e n)[X]).degree <
      (Polynomial.X ^ e : (RedRing k d e n)[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun l _ ↦ ?_
  exact (Polynomial.degree_C_mul_X_pow_le l.1 _).trans_lt (WithBot.coe_lt_coe.mpr l.isLt)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma redQ_degree (k : Type*) [Field k] (d e n : ℕ) (he : 0 < e) :
    (redQ k d e n).degree = e := by
  rw [redQ, Polynomial.degree_add_eq_left_of_degree_lt (redQ_tail_degree_lt k d e n he),
    Polynomial.degree_X_pow]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma redQ_monic (k : Type*) [Field k] (d e n : ℕ) (he : 0 < e) :
    (redQ k d e n).Monic :=
  (Polynomial.monic_X_pow e).add_of_left (redQ_tail_degree_lt k d e n he)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def redR (k : Type*) [Field k] (d e n : ℕ) (j : Fin n) :
    (RedRing k d e n)[X] :=
  ∑ t : Fin (2 * e),
    Polynomial.C (MvPolynomial.X (Sum.inr (j, t) : RedVar e n)) * Polynomial.X ^ t.1

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def redSub (k : Type*) [Field k] (d e n : ℕ)
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    (RedRing k d e n)[X] :=
  MvPolynomial.eval₂ (liftToRedPoly k d e n)
    (fun j ↦ redQ k d e n ^ 2 * liftToRedPoly k d e n (q j) + redR k d e n j) p

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma map_liftToRedPoly {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (φ : RedRing k d e n →+* A) (r : MvPolynomial (Fin (d + 1)) k) :
    (liftToRedPoly k d e n r).map φ =
      (MvPolynomial.finSuccEquiv k d r).map (φ.comp MvPolynomial.C) := by
  rw [liftToRedPoly, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma map_redQ {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (u : RedVar e n → A) (f : MvPolynomial (Fin d) k →+* A) :
    (redQ k d e n).map (MvPolynomial.eval₂Hom f u) =
      Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (u (Sum.inl l)) * Polynomial.X ^ l.1 := by
  simp only [redQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma map_redR {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (u : RedVar e n → A) (f : MvPolynomial (Fin d) k →+* A) (j : Fin n) :
    (redR k d e n j).map (MvPolynomial.eval₂Hom f u) =
      ∑ t : Fin (2 * e), Polynomial.C (u (Sum.inr (j, t))) * Polynomial.X ^ t.1 := by
  simp only [redR, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma map_redSub {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (φ : RedRing k d e n →+* A) :
    (redSub k d e n q p).map φ =
      MvPolynomial.eval₂ ((Polynomial.mapRingHom (φ.comp MvPolynomial.C)).comp
          (MvPolynomial.finSuccEquiv k d).toRingHom)
        (fun j ↦ ((redQ k d e n).map φ) ^ 2 *
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ.comp MvPolynomial.C)) +
          ((redR k d e n j).map φ)) p := by
  rw [redSub, ← Polynomial.coe_mapRingHom,
    MvPolynomial.hom_eval₂ p (liftToRedPoly k d e n) (Polynomial.mapRingHom φ)]
  congr 1
  · apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
    exact map_liftToRedPoly φ r
  · funext j
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow]
    rw [map_liftToRedPoly]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma eval_distinguished_sum {A : Type*} [CommRing A] (e : ℕ) (Q : A[X])
    (hQ_deg : Q.natDegree = e) (hQ_monic : Q.Monic) :
    Q = Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (Q.coeff l.1) * Polynomial.X ^ l.1 := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  by_cases hm : m < e
  · have hne : m ≠ e := Nat.ne_of_lt hm
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_add,
      Finset.sum_eq_single (⟨m, hm⟩ : Fin e)]
    · simp
    · intro l _ hl
      have hlm : m ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
      simp [hlm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [not_lt] at hm
    have hsum0 : (∑ l : Fin e, (Polynomial.C (Q.coeff l.1) * Polynomial.X ^ l.1).coeff m) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hlm : m ≠ l.1 := by omega
        simp [hlm]
    rw [hsum0, add_zero]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ← hQ_deg, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_gt hgt h).elim)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma eval_lt_sum {A : Type*} [CommRing A] (m : ℕ) (r : A[X]) (hr : r.degree < m) :
    r = ∑ t : Fin m, Polynomial.C (r.coeff t.1) * Polynomial.X ^ t.1 := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < m
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin m)]
    · simp
    · intro t _ ht
      have htn : n ≠ t.1 := fun h ↦ ht (Fin.ext h.symm)
      simp [htn]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [not_lt] at hn
    have hzero : r.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt <|
      hr.trans_le (WithBot.coe_le_coe.mpr hn)
    rw [hzero]
    exact (Finset.sum_eq_zero fun t _ ↦ by
      have htn : n ≠ t.1 := by omega
      simp [htn]).symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma evalX0Alg_eval_redSub {k : Type*} [Field k] {d e n : ℕ}
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (u : RedVar e n → AlgPowSer k d)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    evalX0Alg k d ((redSub k d e n q p).map
        (MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u)) =
      MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
        (fun j ↦ (evalX0Alg k d ((redQ k d e n).map
            (MvPolynomial.eval₂Hom
              (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u))) ^ 2 *
          algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) (q j) +
          evalX0Alg k d ((redR k d e n j).map
            (MvPolynomial.eval₂Hom
              (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u))) p := by
  let φ : RedRing k d e n →+* AlgPowSer k d :=
    MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u
  have hcomp : φ.comp MvPolynomial.C =
      algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d) := by
    apply RingHom.ext
    intro c
    simp [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  rw [map_redSub q p φ,
    MvPolynomial.hom_eval₂ p
      ((Polynomial.mapRingHom (φ.comp MvPolynomial.C)).comp
        (MvPolynomial.finSuccEquiv k d).toRingHom)
      (evalX0Alg k d)]
  congr 1
  · apply RingHom.ext
    intro r
    change evalX0Alg k d ((MvPolynomial.finSuccEquiv k d r).map (φ.comp MvPolynomial.C)) = _
    rw [hcomp]
    exact evalX0Alg_map_finSuccEquiv d r
  · funext j
    simp only [map_add, map_mul, map_pow, hcomp, evalX0Alg_map_finSuccEquiv]
    rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma mvPowerSeries_isAdicComplete' (k : Type*) [Field k] (d : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) k)) (MvPowerSeries (Fin d) k) := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)]
  infer_instance

end DistinguishedPolySetup

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma approx_distinguished_red_ih {k : Type*} [Field k] {d n r e : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (Q_PS : (MvPowerSeries (Fin d) k)[X])
    (u_PS : PowerSeries (MvPowerSeries (Fin d) k))
    (he_pos : 0 < e) (hQ_deg : Q_PS.natDegree = e)
    (hQ_dist : Q_PS.IsDistinguishedAt (maximalIdeal (MvPowerSeries (Fin d) k)))
    (hΔ_eq : MvPowerSeries.finSuccEquiv k d
        (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
          (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) =
      (Q_PS : PowerSeries (MvPowerSeries (Fin d) k)) * u_PS)
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (q_PS : Fin n → PowerSeries (MvPowerSeries (Fin d) k))
    (r_PS : Fin n → (MvPowerSeries (Fin d) k)[X])
    (hy_div : ∀ j : Fin n, MvPowerSeries.finSuccEquiv k d (y j) =
      ((Q_PS ^ 2 : (MvPowerSeries (Fin d) k)[X]) : PowerSeries (MvPowerSeries (Fin d) k)) *
        q_PS j +
      (r_PS j : PowerSeries (MvPowerSeries (Fin d) k)))
    (hr_deg : ∀ j : Fin n, (r_PS j).degree < (2 * e : ℕ))
    (N : ℕ) :
    ∃ u_alg : RedVar e n → AlgPowSer k d,
      let φ_alg := MvPolynomial.eval₂Hom
        (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u_alg
      (∀ v : RedVar e n, (u_alg v : MvPowerSeries (Fin d) k) -
          Sum.elim (fun l ↦ Q_PS.coeff l.1) (fun p ↦ (r_PS p.1).coeff p.2.1) v ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N) ∧
      (∀ k' : Fin r, (redQ k d e n).map φ_alg ^ 2 ∣ (redSub k d e n q (h k')).map φ_alg) ∧
      ((redQ k d e n).map φ_alg ∣
        (redSub k d e n q (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))).map φ_alg) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let Rd := MvPolynomial (Fin d) k
  let Ad := AlgPowSer k d
  let Bd := MvPowerSeries (Fin d) k
  let B := MvPowerSeries (Fin (d + 1)) k
  let _ : IsAdicComplete (maximalIdeal Bd) Bd := mvPowerSeries_isAdicComplete' k d
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let Q2_red : (RedRing k d e n)[X] := redQ k d e n ^ 2
  have hQ2_monic : Q2_red.Monic := (redQ_monic k d e n he_pos).pow 2
  have hQ2_dist : (Q_PS ^ 2).IsDistinguishedAt (maximalIdeal Bd) := by
    rw [sq]; exact hQ_dist.mul hQ_dist
  let eqH : Fin r → Fin (2 * e) → RedRing k d e n :=
    fun k' t ↦ ((redSub k d e n q (h k')) %ₘ Q2_red).coeff t.1
  let eqD : Fin e → RedRing k d e n :=
    fun l ↦ ((redSub k d e n q δ₀) %ₘ (redQ k d e n)).coeff l.1
  let u₀ : RedVar e n → Bd :=
    Sum.elim (fun l ↦ Q_PS.coeff l.1) (fun p ↦ (r_PS p.1).coeff p.2.1)
  let φ₀ : RedRing k d e n →+* Bd :=
    MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom u₀
  have hφ₀_C : φ₀.comp MvPolynomial.C = MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply RingHom.ext; intro a
    simp [φ₀, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  have hQ_φ₀ : (redQ k d e n).map φ₀ = Q_PS := by
    rw [map_redQ u₀ MvPolynomial.coeToMvPowerSeries.ringHom]
    exact (eval_distinguished_sum e Q_PS hQ_deg hQ_dist.monic).symm
  have hQ2_φ₀ : Q2_red.map φ₀ = Q_PS ^ 2 := by
    simp [Q2_red, Polynomial.map_pow, hQ_φ₀]
  have hR_φ₀ : ∀ j : Fin n, (redR k d e n j).map φ₀ = r_PS j := fun j ↦ by
    rw [map_redR u₀ MvPolynomial.coeToMvPowerSeries.ringHom j]
    exact (eval_lt_sum (2 * e) (r_PS j) (hr_deg j)).symm
  let coeSub : Fin n → PowerSeries Bd := fun j ↦
    ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) * MvPowerSeries.finSuccEquiv k d (q j : B) +
      (r_PS j : PowerSeries Bd)
  have hcoeSub_diff : ∀ j : Fin n,
      ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        coeSub j - MvPowerSeries.finSuccEquiv k d (y j) := fun j ↦ by
    refine ⟨MvPowerSeries.finSuccEquiv k d (q j : B) - q_PS j, ?_⟩
    rw [hy_div j]; dsimp only [coeSub]; ring
  have heval_redSub_φ₀ : ∀ p : MvPolynomial (Fin n) R₀,
      (((redSub k d e n q p).map φ₀ : Bd[X]) : PowerSeries Bd) =
        MvPolynomial.eval₂
          ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
            MvPolynomial.coeToMvPowerSeries.ringHom)
          coeSub p := by
    intro p
    rw [map_redSub q p φ₀]
    have h1 := MvPolynomial.hom_eval₂ p
      ((Polynomial.mapRingHom (φ₀.comp MvPolynomial.C)).comp
        (MvPolynomial.finSuccEquiv k d).toRingHom)
      Polynomial.coeToPowerSeries.ringHom
      (fun j ↦ (redQ k d e n).map φ₀ ^ 2 *
        ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) +
        (redR k d e n j).map φ₀)
    have hcoef : Polynomial.coeToPowerSeries.ringHom.comp
        ((Polynomial.mapRingHom (φ₀.comp MvPolynomial.C)).comp
          (MvPolynomial.finSuccEquiv k d).toRingHom) =
        (MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom := by
      apply RingHom.ext; intro r₀
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coeToPowerSeries.ringHom_apply]
      rw [hφ₀_C]
      change ((MvPolynomial.finSuccEquiv k d r₀ : Rd[X]).map
          MvPolynomial.coeToMvPowerSeries.ringHom : PowerSeries Bd) =
        MvPowerSeries.finSuccEquiv k d (r₀ : B)
      clear h1 p
      induction r₀ using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply k Rd Rd[X], Polynomial.algebraMap_eq,
          Polynomial.map_C, Polynomial.coe_C, MvPolynomial.algebraMap_eq]
        change PowerSeries.C ((MvPolynomial.C a : Rd) : Bd) =
          MvPowerSeries.finSuccEquiv k d ((MvPolynomial.C a : R₀) : B)
        rw [MvPolynomial.coe_C, MvPolynomial.coe_C]
        exact (MvPowerSeries.finSuccEquiv_C a).symm
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [map_add, Polynomial.map_add, Polynomial.coe_add, MvPolynomial.coe_add,
          hr₁, hr₂]
      | mul_X r₁ i hr₁ =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.coe_mul, MvPolynomial.coe_mul, hr₁]
        congr 1
        cases i using Fin.cases with
        | zero => simp [MvPolynomial.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_zero]
        | succ i' =>
          simp only [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.coe_C,
            MvPolynomial.coe_X, MvPowerSeries.finSuccEquiv_X_succ]
          change PowerSeries.C ((MvPolynomial.X i' : Rd) : Bd) =
            PowerSeries.C (MvPowerSeries.X i')
          rw [MvPolynomial.coe_X]
    have hvars : (fun j ↦ Polynomial.coeToPowerSeries.ringHom
        ((redQ k d e n).map φ₀ ^ 2 *
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) +
          (redR k d e n j).map φ₀)) = coeSub := by
      funext j
      have hqj : Polynomial.coeToPowerSeries.ringHom
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) =
          MvPowerSeries.finSuccEquiv k d (q j : B) := by
        have h := congrArg (fun f : R₀ →+* PowerSeries Bd ↦ f (q j)) hcoef
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom] at h
        exact h.trans rfl
      simp only [map_add, map_mul, map_pow, hQ_φ₀, hR_φ₀, hqj,
        Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coe_pow]
      rfl
    refine h1.trans ?_
    rw [hcoef, hvars]
  have heval_eqH_zero : ∀ k' : Fin r, ∀ t : Fin (2 * e), φ₀ (eqH k' t) = 0 := by
    intro k' t
    have hrem : (redSub k d e n q (h k') %ₘ Q2_red).map φ₀ =
        (redSub k d e n q (h k')).map φ₀ %ₘ (Q_PS ^ 2) := by
      rw [Polynomial.map_modByMonic φ₀ hQ2_monic, hQ2_φ₀]
    have hdvd_diff : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        (((redSub k d e n q (h k')).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [heval_redSub_φ₀ (h k')]
      have hy_ps : MvPolynomial.eval₂
          ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
            MvPolynomial.coeToMvPowerSeries.ringHom)
          (fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)) (h k') = 0 := by
        have hhom := MvPolynomial.hom_eval₂ (h k') MvPolynomial.coeToMvPowerSeries.ringHom
          (MvPowerSeries.finSuccEquiv k d).toRingHom y
        have hfun : (fun i ↦ (MvPowerSeries.finSuccEquiv k d).toRingHom (y i)) =
            fun j ↦ MvPowerSeries.finSuccEquiv k d (y j) := rfl
        rw [hfun] at hhom
        rw [← hhom, hh_zero k', map_zero]
      have hdiff := eval₂_sub_eval₂_mem_of_sub_mem
        ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom)
        (Ideal.span {((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)})
        (fun j ↦ Ideal.mem_span_singleton.mpr (hcoeSub_diff j)) (h k')
      rw [hy_ps, sub_zero] at hdiff
      exact Ideal.mem_span_singleton.mp hdiff
    have hdvd_rem : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        (((redSub k d e n q (h k') %ₘ Q2_red).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [hrem]
      have hmod_eq : ((redSub k d e n q (h k')).map φ₀ %ₘ (Q_PS ^ 2) : Bd[X]) =
          (redSub k d e n q (h k')).map φ₀ -
            (Q_PS ^ 2) * ((redSub k d e n q (h k')).map φ₀ /ₘ (Q_PS ^ 2)) :=
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div _ (Q_PS ^ 2))
      rw [hmod_eq, Polynomial.coe_sub, Polynomial.coe_mul]
      exact dvd_sub hdvd_diff (dvd_mul_right _ _)
    have hdeg_lt : ((redSub k d e n q (h k') %ₘ Q2_red).map φ₀).degree <
        (Q_PS ^ 2).natDegree := by
      have hnat : (Q_PS ^ 2).natDegree = 2 * e := by
        rw [hQ_dist.monic.natDegree_pow, hQ_deg, mul_comm]
      rw [hnat, hrem]
      refine (Polynomial.degree_modByMonic_lt _ (hQ_dist.monic.pow 2)).trans_eq ?_
      rw [Polynomial.degree_eq_natDegree (hQ_dist.monic.pow 2).ne_zero, hnat]
    have hrem0 := eq_zero_of_degree_lt_of_distinguished_dvd hQ2_dist hdeg_lt hdvd_rem
    have := congrArg (fun p : Bd[X] ↦ p.coeff t.1) hrem0
    simpa [eqH, Polynomial.coeff_map] using this
  have heval_eqD_zero : ∀ l : Fin e, φ₀ (eqD l) = 0 := by
    intro l
    have hrem : (redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀ =
        (redSub k d e n q δ₀).map φ₀ %ₘ Q_PS := by
      rw [Polynomial.map_modByMonic φ₀ (redQ_monic k d e n he_pos), hQ_φ₀]
    have hQ_dvd_Q2 : (Q_PS : PowerSeries Bd) ∣ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) := by
      rw [sq, Polynomial.coe_mul]; exact dvd_mul_right _ _
    have hdvd_diff : (Q_PS : PowerSeries Bd) ∣
        (((redSub k d e n q δ₀).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [heval_redSub_φ₀ δ₀]
      have hsub := eval₂_sub_eval₂_mem_of_sub_mem
        ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom)
        (Ideal.span {(Q_PS : PowerSeries Bd)})
        (fun j ↦ Ideal.mem_span_singleton.mpr (hQ_dvd_Q2.trans (hcoeSub_diff j))) δ₀
      have hhom := (MvPolynomial.hom_eval₂ δ₀ MvPolynomial.coeToMvPowerSeries.ringHom
        (MvPowerSeries.finSuccEquiv k d).toRingHom y).symm
      have hfun : (fun i ↦ (MvPowerSeries.finSuccEquiv k d).toRingHom (y i)) =
          fun j ↦ MvPowerSeries.finSuccEquiv k d (y j) := rfl
      rw [hfun] at hhom
      change MvPolynomial.eval₂ _ (fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)) δ₀ =
        MvPowerSeries.finSuccEquiv k d
          (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y δ₀) at hhom
      rw [hhom, hΔ_eq] at hsub
      have hmem := Ideal.add_mem _ hsub (Ideal.mem_span_singleton.mpr ⟨u_PS, rfl⟩)
      rw [sub_add_cancel] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    have hdvd_rem : (Q_PS : PowerSeries Bd) ∣
        (((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [hrem]
      have hmod_eq : ((redSub k d e n q δ₀).map φ₀ %ₘ Q_PS : Bd[X]) =
          (redSub k d e n q δ₀).map φ₀ -
            Q_PS * ((redSub k d e n q δ₀).map φ₀ /ₘ Q_PS) :=
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div _ Q_PS)
      rw [hmod_eq, Polynomial.coe_sub, Polynomial.coe_mul]
      exact dvd_sub hdvd_diff (dvd_mul_right _ _)
    have hdeg_lt : ((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀).degree <
        Q_PS.natDegree := by
      rw [hrem]
      refine (Polynomial.degree_modByMonic_lt _ hQ_dist.monic).trans_eq ?_
      exact Polynomial.degree_eq_natDegree hQ_dist.monic.ne_zero
    have hrem0 := eq_zero_of_degree_lt_of_distinguished_dvd hQ_dist hdeg_lt hdvd_rem
    have := congrArg (fun p : Bd[X] ↦ p.coeff l.1) hrem0
    simpa [eqD, Polynomial.coeff_map] using this
  let varEq := Fintype.equivFin (RedVar e n)
  let eqType := (Fin r × Fin (2 * e)) ⊕ Fin e
  let sysEq := Fintype.equivFin eqType
  let sysFin : Fin (Fintype.card eqType) →
      MvPolynomial (Fin (Fintype.card (RedVar e n))) Rd :=
    fun i ↦ MvPolynomial.rename varEq (Sum.elim (fun p ↦ eqH p.1 p.2) eqD (sysEq.symm i))
  let yFin : Fin (Fintype.card (RedVar e n)) → Bd := fun i ↦ u₀ (varEq.symm i)
  have hsysFin_zero : ∀ i : Fin (Fintype.card eqType),
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom yFin (sysFin i) = 0 := by
    intro i
    dsimp only [sysFin]
    rw [MvPolynomial.eval₂_rename]
    have hcomp : yFin ∘ varEq = u₀ := by funext v; simp [yFin]
    rw [hcomp]
    rcases sysEq.symm i with ⟨k', t⟩ | l
    · exact heval_eqH_zero k' t
    · exact heval_eqD_zero l
  obtain ⟨aFin, haFin_sol, haFin_sub⟩ := ih sysFin yFin hsysFin_zero N
  let u_alg : RedVar e n → Ad := fun v ↦ aFin (varEq v)
  let φ_alg : RedRing k d e n →+* Ad := MvPolynomial.eval₂Hom (algebraMap Rd Ad) u_alg
  have hQ_alg_monic : ((redQ k d e n).map φ_alg).Monic :=
    (redQ_monic k d e n he_pos).map φ_alg
  have hQ_alg_deg : ((redQ k d e n).map φ_alg).natDegree = e := by
    rw [(redQ_monic k d e n he_pos).natDegree_map φ_alg,
      Polynomial.natDegree_eq_of_degree_eq_some (redQ_degree k d e n he_pos)]
  have hQ2_alg_monic : (((redQ k d e n).map φ_alg) ^ 2).Monic := hQ_alg_monic.pow 2
  have hQ2_alg_deg : (((redQ k d e n).map φ_alg) ^ 2).natDegree = 2 * e := by
    rw [hQ_alg_monic.natDegree_pow, hQ_alg_deg, mul_comm]
  refine ⟨u_alg, fun v ↦ by simpa [u_alg, yFin] using haFin_sub (varEq v), ?_, ?_⟩
  · intro k'
    have hrem_zero :
        (redSub k d e n q (h k')).map φ_alg %ₘ ((redQ k d e n).map φ_alg ^ 2) = 0 := by
      rw [← Polynomial.map_pow, ← show Q2_red = redQ k d e n ^ 2 from rfl,
        ← Polynomial.map_modByMonic φ_alg hQ2_monic]
      refine Polynomial.ext (fun t ↦ ?_)
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases ht : t < 2 * e
      · have hi := haFin_sol (sysEq (Sum.inl (k', ⟨t, ht⟩)))
        dsimp only [sysFin] at hi
        rw [Equiv.symm_apply_apply, MvPolynomial.eval₂_rename] at hi
        exact hi
      · rw [not_lt] at ht
        have hlt : ((redSub k d e n q (h k') %ₘ Q2_red).map φ_alg).degree < (2 * e : ℕ) := by
          rw [Polynomial.map_modByMonic φ_alg hQ2_monic,
            show Q2_red.map φ_alg = (redQ k d e n).map φ_alg ^ 2 by simp [Q2_red]]
          refine (Polynomial.degree_modByMonic_lt _ hQ2_alg_monic).trans_eq ?_
          rw [Polynomial.degree_eq_natDegree hQ2_alg_monic.ne_zero, hQ2_alg_deg]
        have := Polynomial.coeff_eq_zero_of_degree_lt
          (hlt.trans_le (WithBot.coe_le_coe.mpr ht))
        simpa [Polynomial.coeff_map] using this
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ2_alg_monic).mp hrem_zero
  · have hrem_zero : (redSub k d e n q δ₀).map φ_alg %ₘ (redQ k d e n).map φ_alg = 0 := by
      rw [← Polynomial.map_modByMonic φ_alg (redQ_monic k d e n he_pos)]
      refine Polynomial.ext (fun l ↦ ?_)
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hl : l < e
      · have hi := haFin_sol (sysEq (Sum.inr ⟨l, hl⟩))
        dsimp only [sysFin] at hi
        rw [Equiv.symm_apply_apply, MvPolynomial.eval₂_rename] at hi
        exact hi
      · rw [not_lt] at hl
        have hlt : ((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ_alg).degree < (e : ℕ) := by
          rw [Polynomial.map_modByMonic φ_alg (redQ_monic k d e n he_pos)]
          refine (Polynomial.degree_modByMonic_lt _ hQ_alg_monic).trans_eq ?_
          rw [Polynomial.degree_eq_natDegree hQ_alg_monic.ne_zero, hQ_alg_deg]
        have := Polynomial.coeff_eq_zero_of_degree_lt
          (hlt.trans_le (WithBot.coe_le_coe.mpr hl))
        simpa [Polynomial.coeff_map] using this
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ_alg_monic).mp hrem_zero

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma approx_distinguished_approx_sol {k : Type*} [Field k] {d n r : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (hΔ_reg : (MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k)) ≠ 0)
    (he_pos : 0 < ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat)
    (K : ℕ) :
    let e := ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat
    ∃ (a₀ : Fin n → AlgPowSer k (d + 1)) (q_elem v : AlgPowSer k (d + 1)),
      (∀ j : Fin n, (a₀ j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (K + 2 * e)) ∧
      ((q_elem : MvPowerSeries (Fin (d + 1)) k) ∉
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (e + 1)) ∧
      ((q_elem : MvPowerSeries (Fin (d + 1)) k) ^ 2 ∉
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (2 * e + 1)) ∧
      IsUnit v ∧
      MvPolynomial.eval a₀
        (MvPolynomial.map (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
          (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) = q_elem * v ∧
      (∀ k' : Fin r, ∃ w : AlgPowSer k (d + 1),
        (w : MvPowerSeries (Fin (d + 1)) k) ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ K ∧
        MvPolynomial.eval a₀
          (MvPolynomial.map (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
            (h k')) = q_elem ^ 2 * w) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let Rd := MvPolynomial (Fin d) k
  let Ad := AlgPowSer k d
  let Bd := MvPowerSeries (Fin d) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let _ : IsAdicComplete (maximalIdeal Bd) Bd := mvPowerSeries_isAdicComplete' k d
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let Δ_y : B := MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y δ₀
  let Δ_PS : PowerSeries Bd := MvPowerSeries.finSuccEquiv k d Δ_y
  set e : ℕ := (Δ_PS.map (residue Bd)).order.toNat
  obtain ⟨Q_PS, u_PS, hWP⟩ := PowerSeries.exists_isWeierstrassFactorization hΔ_reg
  have hQ_deg : Q_PS.natDegree = e := hWP.natDegree_eq_toNat_order_map
  have hQ_dist : Q_PS.IsDistinguishedAt (maximalIdeal Bd) := hWP.isDistinguishedAt
  have hQ2_dist : (Q_PS ^ 2).IsDistinguishedAt (maximalIdeal Bd) := by
    rw [sq]; exact hQ_dist.mul hQ_dist
  have hQ2_reg : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) ≠ 0 := by
    have hmap : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) =
        (((Q_PS ^ 2).map (residue Bd) : (ResidueField Bd)[X]) :
          PowerSeries (ResidueField Bd)) := by
      rw [Polynomial.polynomial_map_coe]
    rw [hmap]
    exact mod_cast Polynomial.map_monic_ne_zero (f := residue Bd) hQ2_dist.monic
  have hQ2_ord : (((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd)).order.toNat =
      2 * e := by
    have h1 : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) =
        PowerSeries.X ^ (2 * e) := by
      erw [Polynomial.coe_pow, map_pow, ← Polynomial.polynomial_map_coe, hQ_dist.map_eq_X_pow,
        hQ_deg, Polynomial.coe_pow, Polynomial.coe_X, ← pow_mul, mul_comm e 2]
    rw [h1, PowerSeries.order_X_pow]
    simp
  let y_PS : Fin n → PowerSeries Bd := fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)
  let q_PS : Fin n → PowerSeries Bd :=
    fun j ↦ y_PS j /ʷ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
  let r_PS : Fin n → Bd[X] :=
    fun j ↦ y_PS j %ʷ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
  have hy_div : ∀ j : Fin n,
      y_PS j = ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) * q_PS j + (r_PS j : PowerSeries Bd) :=
    fun j ↦ PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod (y_PS j) hQ2_reg
  have hr_deg : ∀ j : Fin n, (r_PS j).degree < (2 * e : ℕ) := fun j ↦ by
    have hlt :=
      PowerSeries.degree_weierstrassMod_lt (y_PS j) ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
    rwa [hQ2_ord] at hlt
  let N : ℕ := K + 2 * e
  let q : Fin n → R₀ := fun j ↦ ((MvPowerSeries.finSuccEquiv k d).symm (q_PS j)).truncTotal N
  obtain ⟨u_alg, hu_sub, hQ2_dvd_H, hQ_dvd_D⟩ :=
    approx_distinguished_red_ih ih μ h y hh_zero Q_PS u_PS he_pos hQ_deg hQ_dist hWP.eq_mul
      q q_PS r_PS hy_div hr_deg N
  let φ_alg : RedRing k d e n →+* Ad := MvPolynomial.eval₂Hom (algebraMap Rd Ad) u_alg
  let Q_alg : Ad[X] := (redQ k d e n).map φ_alg
  have hQ_alg_monic : Q_alg.Monic := (redQ_monic k d e n he_pos).map φ_alg
  have hQ_alg_deg : Q_alg.natDegree = e := by
    rw [(redQ_monic k d e n he_pos).natDegree_map φ_alg,
      Polynomial.natDegree_eq_of_degree_eq_some (redQ_degree k d e n he_pos)]
  let Q2_alg : Ad[X] := Q_alg ^ 2
  have hQ2_alg_monic : Q2_alg.Monic := hQ_alg_monic.pow 2
  have hQ2_alg_deg : Q2_alg.natDegree = 2 * e := by
    rw [hQ_alg_monic.natDegree_pow, hQ_alg_deg, mul_comm]
  let q_elem : A := evalX0Alg k d Q_alg
  have heq_alg : Ad.val.toRingHom.comp φ_alg =
      MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom
        (fun v ↦ (u_alg v : Bd)) := by
    apply RingHom.ext; intro x
    exact MvPolynomial.hom_eval₂ x (algebraMap Rd Ad) Ad.val.toRingHom u_alg
  have hQ_diff : (q_elem : B) -
      (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) ∈ maximalIdeal B ^ N := by
    have hdiff_ps : (Q_alg.map Ad.val.toRingHom - Q_PS : Bd[X]) =
        ∑ l : Fin e, Polynomial.C ((u_alg (Sum.inl l) : Bd) - Q_PS.coeff l.1) *
          Polynomial.X ^ l.1 := by
      have hQ_algB : Q_alg.map Ad.val.toRingHom =
          Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (u_alg (Sum.inl l) : Bd) *
            Polynomial.X ^ l.1 := by
        dsimp only [Q_alg]
        rw [Polynomial.map_map, heq_alg, map_redQ]
      rw [hQ_algB]
      conv_lhs => rhs; rw [eval_distinguished_sum e Q_PS hQ_deg hQ_dist.monic]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← sub_mul, ← map_sub]
    have hdiff_coe : ((q_elem : B) -
        (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) =
        ∑ l : Fin e, shiftPS k d ((u_alg (Sum.inl l) : Bd) - Q_PS.coeff l.1) * X 0 ^ l.1 := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change MvPowerSeries.finSuccEquiv k d ((evalX0Alg k d Q_alg : B) - _) = _
      rw [map_sub, coe_evalX0Alg, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        ← Polynomial.coe_sub, hdiff_ps, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
        map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow,
        finSuccEquiv_shiftPS, finSuccEquiv_X_zero, Polynomial.coe_C, Polynomial.coe_X]
    rw [hdiff_coe]
    refine Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_right _ _ ?_
    exact shiftPS_mem_maximalIdeal_pow (hu_sub (Sum.inl l))
  let a₀ : Fin n → A := fun j ↦
    q_elem ^ 2 * algebraMap R₀ A (q j) + evalX0Alg k d ((redR k d e n j).map φ_alg)
  have ha₀_sub : ∀ j : Fin n, (a₀ j : B) - y j ∈ maximalIdeal B ^ N := fun j ↦ by
    have h2 : (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
        (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd) ∈
        maximalIdeal B ^ N := by
      have hdiff_ps : (((redR k d e n j).map φ_alg).map Ad.val.toRingHom - r_PS j : Bd[X]) =
          ∑ t : Fin (2 * e),
            Polynomial.C ((u_alg (Sum.inr (j, t)) : Bd) - (r_PS j).coeff t.1) *
              Polynomial.X ^ t.1 := by
        have hR_algB : ((redR k d e n j).map φ_alg).map Ad.val.toRingHom =
            ∑ t : Fin (2 * e), Polynomial.C (u_alg (Sum.inr (j, t)) : Bd) *
              Polynomial.X ^ t.1 := by
          rw [Polynomial.map_map, heq_alg, map_redR]
        rw [hR_algB]
        conv_lhs => rhs; rw [eval_lt_sum (2 * e) (r_PS j) (hr_deg j)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← sub_mul, ← map_sub]
      have hdiff_coe : ((evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
          (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)) =
          ∑ t : Fin (2 * e),
            shiftPS k d ((u_alg (Sum.inr (j, t)) : Bd) - (r_PS j).coeff t.1) * X 0 ^ t.1 := by
        apply (MvPowerSeries.finSuccEquiv k d).injective
        rw [map_sub, coe_evalX0Alg, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
          ← Polynomial.coe_sub, hdiff_ps, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
          map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow,
          finSuccEquiv_shiftPS, finSuccEquiv_X_zero, Polynomial.coe_C, Polynomial.coe_X]
      rw [hdiff_coe]
      refine Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_right _ _ ?_
      exact shiftPS_mem_maximalIdeal_pow (hu_sub (Sum.inr (j, t)))
    have h3 : ((q j : R₀) : B) - (MvPowerSeries.finSuccEquiv k d).symm (q_PS j) ∈
        maximalIdeal B ^ N := by
      have hsub := Submodule.neg_mem _
        (sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries
          ((MvPowerSeries.finSuccEquiv k d).symm (q_PS j)) N)
      rw [neg_sub] at hsub; exact hsub
    have hQ2_diff : (q_elem : B) ^ 2 -
        ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 ∈
        maximalIdeal B ^ N := by
      have heq : (q_elem : B) ^ 2 -
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 =
          ((q_elem : B) - (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) *
            ((q_elem : B) + (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) := by
        ring
      rw [heq]; exact Ideal.mul_mem_right _ _ hQ_diff
    have hy_orig : y j =
        ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 *
          (MvPowerSeries.finSuccEquiv k d).symm (q_PS j) +
          (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd) := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change y_PS j = _
      rw [map_add, map_mul, map_pow, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply, ← Polynomial.coe_pow]
      exact hy_div j
    have ha₀_val : (a₀ j : B) = (q_elem : B) ^ 2 * ((q j : R₀) : B) +
        (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) := rfl
    have hcomb : (a₀ j : B) - y j =
        ((q_elem : B) ^ 2 -
            ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2) *
          ((q j : R₀) : B) +
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 *
            (((q j : R₀) : B) - (MvPowerSeries.finSuccEquiv k d).symm (q_PS j)) +
          ((evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
            (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)) := by
      have ha₀_val' : (a₀ j : B) = (q_elem : B) ^ 2 * ((q j : R₀) : B) +
          (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) := rfl
      rw [ha₀_val', hy_orig]
      set xq : B := (q_elem : B)
      set xQ : B := (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)
      set xqj : B := ((q j : R₀) : B)
      set xqp : B := (MvPowerSeries.finSuccEquiv k d).symm (q_PS j)
      set xr : B := (evalX0Alg k d ((redR k d e n j).map φ_alg) : B)
      set xrp : B := (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)
      ring
    rw [hcomb]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hQ2_diff)
      (Ideal.mul_mem_left _ _ h3)) h2
  have hq_elem_notMem : (q_elem : B) ∉ maximalIdeal B ^ (e + 1) := by
    intro hmem
    have hce := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff (q_elem : B) (e + 1)).mp hmem
      (Finsupp.single 0 e) (by simp)
    have hcons : Finsupp.cons e (0 : Fin d →₀ ℕ) = Finsupp.single 0 e := by
      ext j; cases j using Fin.cases <;> simp
    have hc1 : MvPowerSeries.coeff (Finsupp.single 0 e) (q_elem : B) =
        MvPowerSeries.constantCoeff
          (PowerSeries.coeff e (MvPowerSeries.finSuccEquiv k d (q_elem : B))) := by
      rw [← hcons, ← MvPowerSeries.coeff_coeff_finSuccEquiv, coeff_zero_eq_constantCoeff_apply]
    rw [hc1, coe_evalX0Alg, Polynomial.coeff_coe, Polynomial.coeff_map,
      ← hQ_alg_deg, ← Polynomial.leadingCoeff, hQ_alg_monic.leadingCoeff, map_one] at hce
    simp at hce
  have hq_elem2_notMem : ((q_elem : B) ^ 2) ∉ maximalIdeal B ^ (2 * e + 1) := by
    intro hmem
    have hce := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff ((q_elem : B) ^ 2) (2 * e + 1)).mp
      hmem (Finsupp.single 0 (2 * e)) (by rw [Finsupp.degree_single]; omega)
    have hcons : Finsupp.cons (2 * e) (0 : Fin d →₀ ℕ) = Finsupp.single 0 (2 * e) := by
      ext j; cases j using Fin.cases <;> simp
    have hq2_eq : (q_elem : B) ^ 2 = (evalX0Alg k d Q2_alg : B) := by
      simp [q_elem, Q2_alg]
    have hc1 : MvPowerSeries.coeff (Finsupp.single 0 (2 * e)) ((q_elem : B) ^ 2) =
        MvPowerSeries.constantCoeff
          (PowerSeries.coeff (2 * e)
            (MvPowerSeries.finSuccEquiv k d (evalX0Alg k d Q2_alg : B))) := by
      rw [hq2_eq, ← hcons, ← MvPowerSeries.coeff_coeff_finSuccEquiv,
        coeff_zero_eq_constantCoeff_apply]
    rw [hc1, coe_evalX0Alg, Polynomial.coeff_coe, Polynomial.coeff_map,
      ← hQ2_alg_deg, ← Polynomial.leadingCoeff, hQ2_alg_monic.leadingCoeff, map_one] at hce
    simp at hce
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  let valA : A →+* B := A.val.toRingHom
  have hval_eval : ∀ p : MvPolynomial (Fin n) R₀,
      valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom p)) =
        MvPolynomial.eval₂ coeHom (fun j ↦ (a₀ j : B)) p := by
    intro p
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
      RingHom.id_comp]
    have hhom := MvPolynomial.hom_eval₂ p algHom valA a₀
    rw [show valA.comp algHom = coeHom from rfl] at hhom
    exact hhom
  obtain ⟨gD, hgD⟩ := hQ_dvd_D
  let v : A := evalX0Alg k d gD
  have hδ₀_fac : MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) = q_elem * v := by
    have h1 := congrArg (evalX0Alg k d) hgD
    rw [map_mul, evalX0Alg_eval_redSub] at h1
    simpa [MvPolynomial.eval, MvPolynomial.eval₂_map, a₀, q_elem, v, algHom, δ₀] using h1
  have hv_unit : IsUnit v := by
    have hdiff_δ : valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y ∈
        maximalIdeal B ^ N := by
      rw [hval_eval δ₀]
      exact eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ N) ha₀_sub δ₀
    let u_y : B := (MvPowerSeries.finSuccEquiv k d).symm u_PS
    have hΔ_eq : Δ_y = (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) * u_y := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change Δ_PS = _
      rw [map_mul, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply]
      exact hWP.eq_mul
    have hmul_mem : (q_elem : B) * ((v : B) - u_y) ∈ maximalIdeal B ^ (K + e + e) := by
      have hval_fac : valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) =
          (q_elem : B) * (v : B) := by
        rw [hδ₀_fac]; rfl
      have hcomb : (q_elem : B) * ((v : B) - u_y) =
          (valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y) +
            ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) - (q_elem : B)) *
              u_y := by
        rw [hval_fac, hΔ_eq]; ring
      rw [hcomb]
      have hmemN : (valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y) +
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) - (q_elem : B)) * u_y ∈
          maximalIdeal B ^ N :=
        Ideal.add_mem _ hdiff_δ (Ideal.mul_mem_right _ _ (neg_mem_iff.mp (by rwa [neg_sub])))
      exact Ideal.pow_le_pow_right (by omega : K + e + e ≤ N) hmemN
    have hv_sub : (v : B) - u_y ∈ maximalIdeal B ^ (K + e) :=
      mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries hq_elem_notMem hmul_mem
    have hv_sub1 : (v : B) - u_y ∈ maximalIdeal B :=
      Ideal.pow_le_self (by omega : K + e ≠ 0) hv_sub
    have hu_unit : IsUnit u_y :=
      hWP.isUnit.map (MvPowerSeries.finSuccEquiv k d).symm.toRingEquiv.toRingHom
    have hu_const : MvPowerSeries.constantCoeff u_y ≠ 0 :=
      (MvPowerSeries.isUnit_iff_constantCoeff.mp hu_unit).ne_zero
    have hv_const : MvPowerSeries.constantCoeff (v : B) ≠ 0 := by
      have hc0 : MvPowerSeries.constantCoeff ((v : B) - u_y) = 0 := by
        simpa using MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hv_sub1
      rw [map_sub, sub_eq_zero] at hc0
      rw [hc0]; exact hu_const
    exact (isUnit_algPowSer_iff v).mpr hv_const
  refine ⟨a₀, q_elem, v, ha₀_sub, hq_elem_notMem, hq_elem2_notMem, hv_unit, hδ₀_fac, ?_⟩
  intro k'
  obtain ⟨gH, hgH⟩ := hQ2_dvd_H k'
  let w : A := evalX0Alg k d gH
  have hh_fac : MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w := by
    have h1 := congrArg (evalX0Alg k d) hgH
    rw [map_mul, evalX0Alg_eval_redSub, map_pow] at h1
    simpa [MvPolynomial.eval, MvPolynomial.eval₂_map, a₀, algHom] using h1
  have hw_memB : (w : B) ∈ maximalIdeal B ^ K := by
    refine mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries hq_elem2_notMem ?_
    change valA (q_elem ^ 2 * w) ∈ maximalIdeal B ^ (K + 2 * e)
    rw [← hh_fac, hval_eval (h k')]
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ N) ha₀_sub (h k')
    rwa [hh_zero k', sub_zero] at hdiff
  exact ⟨w, hw_memB, hh_fac⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma approx_hensel_abstract {R₀ A : Type*} [CommRing R₀] [CommRing A] [IsDomain A]
    [HenselianLocalRing A] [CharZero A] {m n r : ℕ} (algHom : R₀ →+* A)
    (F : Fin m → MvPolynomial (Fin n) R₀) (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) R₀) (s : MvPolynomial (Fin n) R₀)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (a₀ : Fin n → A) (q_elem v : A) (hq_ne : q_elem ≠ 0) (hv_unit : IsUnit v)
    (hδ₀_fac : MvPolynomial.eval a₀
      (MvPolynomial.map algHom (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) = q_elem * v)
    {K : ℕ} (hK_pos : 0 < K)
    (hw_mem : ∀ k' : Fin r, ∃ w ∈ maximalIdeal A ^ K,
      MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w)
    (hs_ne_J : ∀ a : Fin n → A, (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal A ^ K) →
      MvPolynomial.eval₂ algHom a s ≠ 0) :
    ∃ a : Fin n → A,
      (∀ i : Fin m, MvPolynomial.eval₂ algHom a (F i) = 0) ∧
      (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal A ^ K) := by
  classical
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let hA : Fin r → MvPolynomial (Fin n) A := fun k' ↦ MvPolynomial.map algHom (h k')
  let hR : Fin r → MvPolynomial (Fin r) A := fun k' ↦ restrictVarsHom μ a₀ (hA k')
  have hA_tri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (hA j) = 0 := by
    intro j j' hlt
    rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
  have hdet_eq : (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det =
      MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) := by
    rw [det_jacobiMatrixAt_restrictVarsHom μ a₀ hA hA_tri, map_prod, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_map]
  have hdet_nzd :
      (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ∈ nonZeroDivisors A := by
    rw [hdet_eq, hδ₀_fac]
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hq_ne hv_unit.ne_zero)
  let J : Ideal A := maximalIdeal A ^ K
  have hJ_le : J ≤ maximalIdeal A := Ideal.pow_le_self hK_pos.ne'
  have hh_mem : ∀ k' : Fin r, MvPolynomial.eval (fun j ↦ a₀ (μ j)) (hR k') ∈
      Ideal.span {(TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ^ 2} * J := by
    intro k'
    have heq : (fun i : Fin n ↦
        if h' : ∃ j : Fin r, μ j = i then a₀ (μ (Classical.choose h'))
        else a₀ i) = a₀ := by
      funext i
      split_ifs with h'
      · rw [Classical.choose_spec h']
      · rfl
    rw [eval_restrictVarsHom, heq, hdet_eq, hδ₀_fac]
    obtain ⟨w, hw_memA, hh_fac⟩ := hw_mem k'
    let uinv : A := (hv_unit.unit⁻¹ : Aˣ)
    have hh_eq : MvPolynomial.eval a₀ (hA k') = (q_elem * v) ^ 2 * (uinv ^ 2 * w) := by
      dsimp only [hA]
      rw [hh_fac]
      calc q_elem ^ 2 * w = q_elem ^ 2 * ((v * uinv) ^ 2 * w) := by simp [uinv]
        _ = (q_elem * v) ^ 2 * (uinv ^ 2 * w) := by ring
    rw [hh_eq]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.mul_mem_left J _ hw_memA)
  have htriR : ∀ i j : Fin r, i < j → MvPolynomial.pderiv j (hR i) = 0 := by
    intro i j hij
    rw [pderiv_restrictVarsHom, hA_tri i j hij, map_zero]
  obtain ⟨b,hb_sol,hb_in_J⟩ := BCMHensel.liftTri (a := fun j ↦ a₀ (μ j)) htriR hJ_le hh_mem
  let a : Fin n → A := fun i ↦
    if h' : ∃ j : Fin r, μ j = i then b (Classical.choose h') else a₀ i
  have ha_sub_a₀ : ∀ i : Fin n, a i - a₀ i ∈ J := fun i ↦ by
    dsimp only [a]
    split_ifs with h'
    · have hj := hb_in_J (Classical.choose h')
      rwa [Classical.choose_spec h'] at hj
    · rw [sub_self]; exact J.zero_mem
  refine ⟨a, ?_, ha_sub_a₀⟩
  have ha_h : ∀ k' : Fin r, MvPolynomial.eval₂ algHom a (h k') = 0 := fun k' ↦ by
    have h1 : MvPolynomial.eval₂ algHom a (h k') = MvPolynomial.eval a (hA k') := by
      simp [hA, MvPolynomial.eval]
    rw [h1, ← eval_restrictVarsHom μ a₀ b (hA k')]
    exact hb_sol k'
  have has_ne : MvPolynomial.eval₂ algHom a s ≠ 0 := hs_ne_J a ha_sub_a₀
  intro i
  have hmul0 : MvPolynomial.eval₂ algHom a (s * F i) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun p q _ _ hp hq ↦ by simp [hp, hq])
      (fun c' p _ hp ↦ by simp [smul_eq_mul, hp]) (hspan i)
    rintro _ ⟨k', rfl⟩
    exact ha_h k'
  rw [MvPolynomial.eval₂_mul] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left has_ne

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma approx_step_distinguished {k : Type*} [Field k] [CharZero k] {d m n r : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (s : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hΔ_reg : (MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k)) ≠ 0)
    (he_pos : 0 < ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat)
    (hs_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y s ≠ 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (c : ℕ) :
    ∃ a : Fin n → AlgPowSer k (d + 1),
      (∀ i : Fin m, MvPolynomial.eval₂
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a (F i) = 0) ∧
      (∀ j : Fin n,
        (a j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
          maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ c) := by
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  let valA : A →+* B := A.val.toRingHom
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  set e : ℕ := ((MvPowerSeries.finSuccEquiv k d
    (MvPolynomial.eval₂ coeHom y δ₀)).map (residue (MvPowerSeries (Fin d) k))).order.toNat
  obtain ⟨M_s, hs_notMem⟩ := exists_notMem_maximalIdeal_pow_of_ne_zero hs_ne
  let K : ℕ := max (max c M_s) 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hc_le : c ≤ K := le_trans (le_max_left c M_s) (le_max_left _ 1)
  have hMs_le : M_s ≤ K := le_trans (le_max_right c M_s) (le_max_left _ 1)
  have hKN : K ≤ K + 2 * e := Nat.le_add_right K (2 * e)
  obtain ⟨a₀, q_elem, v, ha₀_sub, hq_elem_notMem, _, hv_unit, hδ₀_fac, hq2_h⟩ :=
    approx_distinguished_approx_sol ih y μ h hh_zero hΔ_reg he_pos K
  have hq_elem_ne : q_elem ≠ 0 := fun h0 ↦
    hq_elem_notMem (by rw [h0, ZeroMemClass.coe_zero]; exact Ideal.zero_mem _)
  have hw_mem : ∀ k' : Fin r, ∃ w ∈ maximalIdeal A ^ K,
      MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w := by
    intro k'
    obtain ⟨w, hw_memB, hh_fac⟩ := hq2_h k'
    exact ⟨w, (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K w).mpr hw_memB, hh_fac⟩
  have hs_ne_J : ∀ a : Fin n → A, (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal A ^ K) →
      MvPolynomial.eval₂ algHom a s ≠ 0 := by
    intro a ha_sub_a₀ h0
    have ha_sub_y : ∀ i : Fin n, (a i : B) - y i ∈ maximalIdeal B ^ K := fun i ↦ by
      have h1 : (a i : B) - (a₀ i : B) ∈ maximalIdeal B ^ K :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub_a₀ i)
      have h2 : (a₀ i : B) - y i ∈ maximalIdeal B ^ K :=
        Ideal.pow_le_pow_right hKN (ha₀_sub i)
      have hsum := Ideal.add_mem _ h1 h2
      have hadd : (a i : B) - (a₀ i : B) + ((a₀ i : B) - y i) = (a i : B) - y i := by ring
      rwa [hadd] at hsum
    have hval0 : MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s = 0 := by
      have h1 := congrArg valA h0
      rw [map_zero] at h1
      have heq := MvPolynomial.hom_eval₂ s algHom valA a
      rw [show valA.comp algHom = coeHom from rfl] at heq
      exact heq.symm.trans h1
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha_sub_y s
    rw [hval0, zero_sub, neg_mem_iff] at hdiff
    exact hs_notMem (Ideal.pow_le_pow_right hMs_le hdiff)
  obtain ⟨a, ha_sol, ha_sub⟩ := approx_hensel_abstract algHom F μ h s htri hspan a₀ q_elem v
    hq_elem_ne hv_unit hδ₀_fac hK_pos hw_mem hs_ne_J
  refine ⟨a, ha_sol, fun j ↦ ?_⟩
  have h1 : (a j : B) - (a₀ j : B) ∈ maximalIdeal B ^ K :=
    (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub j)
  have h0 : (a₀ j : B) - y j ∈ maximalIdeal B ^ K :=
    Ideal.pow_le_pow_right hKN (ha₀_sub j)
  have hsum := Ideal.add_mem _ h1 h0
  have hadd : (a j : B) - (a₀ j : B) + ((a₀ j : B) - y j) = (a j : B) - y j := by ring
  rw [hadd] at hsum
  exact Ideal.pow_le_pow_right hc_le hsum

end ApproxSteps

section MainTheorem

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem exists_algPowSer_eval_eq_zero_of_mvPowerSeries
    (k : Type*) [Field k] [CharZero k] :
    ∀ (d : ℕ) {m n : ℕ}
      (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k))
      (y : Fin n → MvPowerSeries (Fin d) k),
      (∀ i : Fin m,
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (F i) = 0) →
      ∀ c : ℕ, ∃ a : Fin n → AlgPowSer k d,
        (∀ i : Fin m,
          MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d))
            a (F i) = 0) ∧
        (∀ j : Fin n,
          (a j : MvPowerSeries (Fin d) k) - y j ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c)
  | 0, m, n, F, y, hy, c => by
    let a : Fin n → AlgPowSer k 0 := fun j ↦
      algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)
        (MvPolynomial.C (MvPowerSeries.constantCoeff (y j)))
    have ha_eq : ∀ j : Fin n, (a j : MvPowerSeries (Fin 0) k) = y j := fun j ↦ by
      ext α
      have hα : α = 0 := Subsingleton.elim α 0
      subst hα
      change MvPowerSeries.constantCoeff
          ((MvPolynomial.C (MvPowerSeries.constantCoeff (y j)) : MvPolynomial (Fin 0) k) :
            MvPowerSeries (Fin 0) k) =
        MvPowerSeries.constantCoeff (y j)
      simp [MvPolynomial.coe_C]
    refine ⟨a, fun i ↦ ?_, fun j ↦ by rw [ha_eq j, sub_self]; exact Ideal.zero_mem _⟩
    apply Subtype.ext
    change ((MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) a (F i) :
        AlgPowSer k 0) : MvPowerSeries (Fin 0) k) = 0
    have hhom := MvPolynomial.hom_eval₂ (F i)
      (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) (AlgPowSer k 0).val.toRingHom a
    rw [show (AlgPowSer k 0).val.toRingHom.comp
        (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) =
        MvPolynomial.coeToMvPowerSeries.ringHom from rfl] at hhom
    change (AlgPowSer k 0).val.toRingHom _ = 0
    rw [hhom]
    have hfun : (fun j ↦ (AlgPowSer k 0).val.toRingHom (a j)) = y := funext ha_eq
    rw [hfun]
    exact hy i
  | d + 1, m, n, F, y, hy, c => by
    let R₀ := MvPolynomial (Fin (d + 1)) k
    let B := MvPowerSeries (Fin (d + 1)) k
    let Bd := MvPowerSeries (Fin d) k
    let evY : MvPolynomial (Fin n) R₀ →+* B :=
      MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom y
    let P : Ideal (MvPolynomial (Fin n) R₀) := RingHom.ker evY
    have hP_prime : P.IsPrime := RingHom.ker_isPrime evY
    have hmemP : ∀ i : Fin m, F i ∈ P := fun i ↦ RingHom.mem_ker.mpr (hy i)
    obtain ⟨r, μ, h, s, hh_mem, htri, hdiag, hs_notMem, hspanP⟩ :=
      exists_triangular_jacobian_of_prime
        MvPolynomial.coeToMvPowerSeries.ringHom
        (MvPolynomial.coe_injective (R := k) (σ := Fin (d + 1))) y
    let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
    have hδ₀_notMem : δ₀ ∉ P := fun hmem ↦ by
      obtain ⟨j, _, hj⟩ := (hP_prime.prod_mem_iff).mp hmem
      exact hdiag j hj
    have hδ₀_ne : evY δ₀ ≠ 0 := fun h0 ↦ hδ₀_notMem (RingHom.mem_ker.mpr h0)
    have hs_ne : evY s ≠ 0 := fun h0 ↦ hs_notMem (RingHom.mem_ker.mpr h0)
    have hδ_ne : evY (s * δ₀) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs_ne hδ₀_ne
    obtain ⟨csh, m_ord, hm_ord⟩ :=
      exists_shear_constantCoeff_finSuccEquiv_ne_zero k d hδ_ne
    let shPoly := (shearPolyHom k d csh).toRingHom
    let F' : Fin m → MvPolynomial (Fin n) R₀ := fun i ↦ MvPolynomial.map shPoly (F i)
    let h' : Fin r → MvPolynomial (Fin n) R₀ := fun j ↦ MvPolynomial.map shPoly (h j)
    let s' : MvPolynomial (Fin n) R₀ := MvPolynomial.map shPoly s
    let y' : Fin n → B := fun j ↦ shearPS k d csh (y j)
    have hh'_zero : ∀ j : Fin r,
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (h' j) = 0 := fun j ↦ by
      have hj : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0 :=
        RingHom.mem_ker.mp (hh_mem j)
      rw [eval₂_shearPS, hj, map_zero]
    have htri' : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h' j) = 0 :=
      fun j j' hlt ↦ by rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
    let δ₀' : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h' j)
    have hδ₀'_eq : δ₀' = MvPolynomial.map shPoly δ₀ := by
      simp only [δ₀', δ₀, map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ MvPolynomial.pderiv_map
    have hs'_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s' ≠ 0 := by
      rw [eval₂_shearPS]
      exact fun h0 ↦ hs_ne ((shearPS k d csh).injective (h0.trans (map_zero _).symm))
    have hspan' : ∀ i : Fin m, s' * F' i ∈ Ideal.span (Set.range h') := fun i ↦ by
      have hmap : MvPolynomial.map shPoly (s * F i) ∈ Ideal.span (Set.range h') := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspanP (F i) (hmemP i))
        · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨j, rfl⟩
        · rw [map_zero]; exact Ideal.zero_mem _
        · intro p₁ p₂ _ _ hp₁ hp₂; rw [map_add]; exact Ideal.add_mem _ hp₁ hp₂
        · intro c' p _ hp; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hp
      rwa [map_mul] at hmap
    let Δ_y' : B := MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' δ₀'
    let Δ_PS' : PowerSeries Bd := MvPowerSeries.finSuccEquiv k d Δ_y'
    have hΔ_reg : Δ_PS'.map (residue Bd) ≠ 0 := by
      have hprod_ne : (MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀)))).map
          (residue Bd) ≠ 0 := by
        intro h0
        have hm := congrArg (PowerSeries.coeff m_ord) h0
        rw [PowerSeries.coeff_map, map_zero] at hm
        have hconst : MvPowerSeries.constantCoeff
            (PowerSeries.coeff m_ord
              (MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀))))) = 0 := by
          have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hm
          rwa [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot,
            Ideal.mem_bot] at hmem
        exact hm_ord hconst
      have hfac : MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀))) =
          MvPowerSeries.finSuccEquiv k d
            (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s') * Δ_PS' := by
        have h1 : shearPS k d csh (evY (s * δ₀)) =
            MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s' * Δ_y' := by
          change shearPS k d csh
              (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (s * δ₀)) = _
          rw [MvPolynomial.eval₂_mul, map_mul, ← eval₂_shearPS, ← eval₂_shearPS,
            ← hδ₀'_eq]
        rw [h1, map_mul]
      rw [hfac, map_mul] at hprod_ne
      exact right_ne_zero_of_mul hprod_ne
    have hstep' : ∃ a' : Fin n → AlgPowSer k (d + 1),
        (∀ i : Fin m,
          MvPolynomial.eval₂ (algebraMap R₀ (AlgPowSer k (d + 1))) a' (F' i) = 0) ∧
        (∀ j : Fin n, (a' j : B) - y' j ∈ maximalIdeal B ^ c) := by
      rcases Nat.eq_zero_or_pos (Δ_PS'.map (residue Bd)).order.toNat with he0 | he_pos
      · have hunit : MvPowerSeries.constantCoeff Δ_y' ≠ 0 := by
          have hcoeff0 : PowerSeries.coeff 0 (Δ_PS'.map (residue Bd)) ≠ 0 :=
            he0 ▸ PowerSeries.coeff_order hΔ_reg
          rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hcoeff0
          intro hconst
          apply hcoeff0
          rw [IsLocalRing.residue_eq_zero_iff, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff]
          have heq : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff Δ_PS') =
              MvPowerSeries.constantCoeff Δ_y' := by
            rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
              MvPowerSeries.coeff_coeff_finSuccEquiv,
              Finsupp.cons_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
          rw [heq, hconst]
          exact Ideal.zero_mem _
        exact approx_step_unit F' y' μ h' s' hh'_zero htri' hunit hs'_ne hspan' c
      · exact approx_step_distinguished
          (exists_algPowSer_eval_eq_zero_of_mvPowerSeries k d)
          F' y' μ h' s' hh'_zero htri' hΔ_reg he_pos hs'_ne hspan' c
    obtain ⟨a', ha'_sol, ha'_sub⟩ := hstep'
    refine ⟨fun j ↦ (algShear k d csh).symm (a' j), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [eval₂_algShear_symm, ha'_sol i, map_zero]
    · have hsub : ((algShear k d csh).symm (a' j) : B) - y j =
          (shearPS k d csh).symm ((a' j : B) - y' j) := by
        rw [map_sub, coe_algShear_symm,
          show (shearPS k d csh).symm (y' j) = y j from (shearPS k d csh).symm_apply_apply (y j)]
      rw [hsub]
      exact shearPS_symm_mem_maximalIdeal_pow k (d := d) csh c (ha'_sub j)
end MainTheorem
end BigCohenMacaulay
end

section
-- TauCeti.RingTheory.Jacobson.FiniteType
namespace Ideal

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem isMaximal_under_of_finiteType (R : Type*) {A B : Type*} [CommRing R]
    [IsJacobsonRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Algebra.FiniteType R B] (q : Ideal B) [q.IsMaximal] :
    (q.under A).IsMaximal := by

  let := Ideal.Quotient.field q
  have : Module.Finite R (B ⧸ q) := finite_of_finite_type_of_isJacobsonRing R (B ⧸ q)
  have : Module.Finite A (B ⧸ q) := .of_restrictScalars_finite R A (B ⧸ q)
  have hker : (⊥ : Ideal (B ⧸ q)).under A = q.under A := by
    ext a
    simp [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
  exact hker ▸ Ideal.IsMaximal.under A ⊥

end Ideal
end

section
-- EquicharZeroDescent
universe u

namespace BigCohenMacaulay

namespace EquicharZeroDescent

open MvPowerSeries

section SubringCoeff

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma degree_add_finsupp {σ : Type*} (α β : σ →₀ ℕ) :
    (α + β).degree = α.degree + β.degree :=
  map_add Finsupp.degree α β

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma coeff_mem_subring_of_mul_mem {k : Type*} [Field k] {d : ℕ}
    (A₀ : Subring k) (d₀ q : MvPolynomial (Fin d) k)
    (hd₀_mem : ∀ α, d₀.coeff α ∈ A₀)
    (hinv_mem : ∃ α₀ ∈ d₀.support,
      (∀ α ∈ d₀.support, toLex α ≤ toLex α₀) ∧ (d₀.coeff α₀)⁻¹ ∈ A₀)
    (hmul_mem : ∀ γ, (d₀ * q).coeff γ ∈ A₀) :
    ∀ β, q.coeff β ∈ A₀ := by
  classical
  obtain ⟨α₀, hα₀_supp, hα₀_max, hα₀_inv⟩ := hinv_mem
  have hα₀_ne : d₀.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀_supp
  let S_bad : Finset (Fin d →₀ ℕ) := q.support.filter (fun β ↦ q.coeff β ∉ A₀)
  by_contra hnot
  push Not at hnot
  obtain ⟨β_bad, hβ_bad⟩ := hnot
  have hbad_mem : β_bad ∈ S_bad := Finset.mem_filter.mpr
    ⟨MvPolynomial.mem_support_iff.mpr fun h0 ↦ hβ_bad (h0 ▸ A₀.zero_mem), hβ_bad⟩
  have hne : S_bad.Nonempty := ⟨β_bad, hbad_mem⟩
  let S_lex : Finset (Lex (Fin d →₀ ℕ)) := S_bad.image toLex
  have hne_lex : S_lex.Nonempty := hne.image toLex
  obtain ⟨β₀_lex, hβ₀_lex_mem, hβ₀_lex_max⟩ := S_lex.exists_max_image id hne_lex
  obtain ⟨β₀, hβ₀_bad, hβ₀_eq⟩ := Finset.mem_image.mp hβ₀_lex_mem
  have hβ₀_notMem : q.coeff β₀ ∉ A₀ := (Finset.mem_filter.mp hβ₀_bad).2
  have hβ₀_max : ∀ β ∈ S_bad, toLex β ≤ toLex β₀ := by
    intro β hβ
    have hmem : toLex β ∈ S_lex := Finset.mem_image_of_mem toLex hβ
    exact hβ₀_eq ▸ hβ₀_lex_max (toLex β) hmem
  have hprod : (d₀ * q).coeff (α₀ + β₀) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (α₀ + β₀), d₀.coeff p.1 * q.coeff p.2 :=
    MvPolynomial.coeff_mul d₀ q (α₀ + β₀)
  have hpair_mem : (α₀, β₀) ∈ Finset.HasAntidiagonal.antidiagonal (α₀ + β₀) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hother : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀)).erase (α₀, β₀),
      d₀.coeff p.1 * q.coeff p.2 ∈ A₀ := by
    intro p hp
    have hp_ne : p ≠ (α₀, β₀) := (Finset.mem_erase.mp hp).1
    have hp_sum : p.1 + p.2 = α₀ + β₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
    by_cases hp1_supp : p.1 ∈ d₀.support
    · have hle : toLex p.1 ≤ toLex α₀ := hα₀_max p.1 hp1_supp
      have hlt : toLex p.1 < toLex α₀ := by
        refine lt_of_le_of_ne hle fun heq ↦ hp_ne ?_
        have hp1_eq : p.1 = α₀ := toLex.injective heq
        have hp2_eq : p.2 = β₀ := by
          have : α₀ + p.2 = α₀ + β₀ := hp1_eq ▸ hp_sum
          exact add_left_cancel this
        exact Prod.ext hp1_eq hp2_eq
      have hp2_gt : toLex β₀ < toLex p.2 := by
        by_contra hle2
        have h2 : toLex p.2 ≤ toLex β₀ := not_lt.mp hle2
        have hsum_lt : toLex (p.1 + p.2) < toLex (α₀ + β₀) := by
          change toLex p.1 + toLex p.2 < toLex α₀ + toLex β₀
          exact add_lt_add_of_lt_of_le hlt h2
        rw [hp_sum] at hsum_lt
        exact lt_irrefl _ hsum_lt
      have hp2_not_bad : p.2 ∉ S_bad := fun hbad ↦ not_lt_of_ge (hβ₀_max p.2 hbad) hp2_gt
      have hp2_mem : q.coeff p.2 ∈ A₀ := by
        by_cases hsupp2 : p.2 ∈ q.support
        · by_contra hnot2
          exact hp2_not_bad (Finset.mem_filter.mpr ⟨hsupp2, hnot2⟩)
        · rw [MvPolynomial.notMem_support_iff.mp hsupp2]
          exact A₀.zero_mem
      exact A₀.mul_mem (hd₀_mem p.1) hp2_mem
    · rw [MvPolynomial.notMem_support_iff.mp hp1_supp, zero_mul]
      exact A₀.zero_mem
  have hsum_other : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀)).erase (α₀, β₀),
      d₀.coeff p.1 * q.coeff p.2) ∈ A₀ :=
    A₀.sum_mem hother
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀))
    (fun p ↦ d₀.coeff p.1 * q.coeff p.2) hpair_mem
  have hlead_mem : d₀.coeff α₀ * q.coeff β₀ ∈ A₀ := by
    have heq : d₀.coeff α₀ * q.coeff β₀ = (d₀ * q).coeff (α₀ + β₀) -
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀)).erase (α₀, β₀),
          d₀.coeff p.1 * q.coeff p.2 := by
      rw [hprod, ← hsplit]
      ring
    rw [heq]
    exact A₀.sub_mem (hmul_mem (α₀ + β₀)) hsum_other
  have hq_mem : q.coeff β₀ ∈ A₀ := by
    have heq : q.coeff β₀ = (d₀.coeff α₀)⁻¹ * (d₀.coeff α₀ * q.coeff β₀) := by
      field_simp [hα₀_ne]
    rw [heq]
    exact A₀.mul_mem hα₀_inv hlead_mem
  exact hβ₀_notMem hq_mem

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def homogPoly {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f : MvPowerSeries (Fin d) k) : MvPolynomial (Fin d) k :=
  f.truncTotal (n + 1) - f.truncTotal n

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma coeff_homogPoly {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    (homogPoly n f).coeff α = if α.degree = n then MvPowerSeries.coeff α f else 0 := by
  rw [homogPoly, MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal_eq_ite,
    MvPowerSeries.coeff_truncTotal_eq_ite]
  by_cases h1 : α.degree = n
  · simp [h1]
  · by_cases h2 : α.degree < n
    · have hlt1 : α.degree < n + 1 := by omega
      simp [h1, h2, hlt1]
    · have hlt1 : ¬ α.degree < n + 1 := by omega
      simp [h1, h2, hlt1]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma homogPoly_add {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f g : MvPowerSeries (Fin d) k) :
    homogPoly n (f + g) = homogPoly n f + homogPoly n g := by
  ext α
  simp only [coeff_homogPoly, MvPolynomial.coeff_add, map_add]
  split_ifs <;> simp

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma homogPoly_one {k : Type*} [CommRing k] {d : ℕ} (n : ℕ) :
    homogPoly n (1 : MvPowerSeries (Fin d) k) = if n = 0 then 1 else 0 := by
  ext α
  rw [coeff_homogPoly]
  split_ifs with h1 h2 h2
  · subst h2
    have h0 : α = 0 := by
      ext i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hm : i ∈ α.support
      · exact Nat.eq_zero_of_le_zero (h1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm)
      · exact Finsupp.notMem_support_iff.mp hm
    subst h0
    simp
  · simp only [MvPowerSeries.coeff_one]
    have hne : (0 : Fin d →₀ ℕ) ≠ α := fun h0 ↦ h2 (by subst h0; simpa using h1.symm)
    simp [hne.symm]
  · simp only [MvPolynomial.coeff_one]
    have hne : (0 : Fin d →₀ ℕ) ≠ α := fun h0 ↦ h1 (by subst h0; simp [h2])
    simp [hne]
  · simp

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma coeff_sum_homogPoly_mul {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f g : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, homogPoly p.1 f * homogPoly p.2 g).coeff α =
      if α.degree = n then MvPowerSeries.coeff α (f * g) else 0 := by
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (homogPoly p.1 f * homogPoly p.2 g).coeff α =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal α,
          (if q.1.degree = p.1 ∧ q.2.degree = p.2 then
            MvPowerSeries.coeff q.1 f * MvPowerSeries.coeff q.2 g
          else 0) := by
    intro p _
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coeff_homogPoly, coeff_homogPoly]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, MvPowerSeries.coeff_mul]
  by_cases hdeg : α.degree = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeg h]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have hq_deg : q.1.degree + q.2.degree = n := by
      rw [← degree_add_finsupp, hq_sum, hdeg]
    have hp_mem : (q.1.degree, q.2.degree) ∈ Finset.HasAntidiagonal.antidiagonal n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hq_deg
    rw [Finset.sum_eq_single (q.1.degree, q.2.degree)]
    · simp
    · intro p _ hp_ne
      exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hp_ne (Prod.ext h1.symm h2.symm))
    · intro hnot
      exact False.elim (hnot hp_mem)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hdeg ?_)
    rw [← hq_sum, degree_add_finsupp, h1, h2, hp_sum]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private noncomputable def scaleHom (k : Type*) [CommRing k] (d : ℕ) :
    MvPowerSeries (Fin d) k →+* PowerSeries (MvPolynomial (Fin d) k) where
  toFun f := PowerSeries.mk fun n ↦ homogPoly n f
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, homogPoly_one, PowerSeries.coeff_one]
  map_mul' f g := by
    ext n α
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact ((coeff_sum_homogPoly_mul n f g α).trans (coeff_homogPoly n (f * g) α).symm).symm
  map_zero' := by
    ext n α
    simp [coeff_homogPoly]
  map_add' f g := by
    ext n
    rw [PowerSeries.coeff_mk, homogPoly_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma coeff_scaleHom (k : Type*) [CommRing k] (d n : ℕ)
    (f : MvPowerSeries (Fin d) k) :
    PowerSeries.coeff n (scaleHom k d f) = homogPoly n f := by
  dsimp only [scaleHom]
  exact PowerSeries.coeff_mk n (fun n ↦ homogPoly n f)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma scaleHom_injective {k : Type*} [CommRing k] {d : ℕ} :
    Function.Injective (scaleHom k d) := by
  intro f g hfg
  ext α
  have h1 := congrArg (fun s ↦ (PowerSeries.coeff α.degree s).coeff α) hfg
  simp only [coeff_scaleHom, coeff_homogPoly, ↓reduceIte] at h1
  exact h1

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma add_pow_taylor {S : Type*} [CommRing S] (u v : S) :
    ∀ m : ℕ, ∃ r : S, (u + v) ^ m = u ^ m + (m : S) * u ^ (m - 1) * v + v ^ 2 * r
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | m + 2 => by
    obtain ⟨r, hr⟩ := add_pow_taylor u v (m + 1)
    refine ⟨(m + 1 : S) * u ^ m + r * (u + v), ?_⟩
    have hm1 : (m + 1) - 1 = m := rfl
    have hm2 : (m + 2) - 1 = m + 1 := rfl
    rw [hm2]
    rw [hm1] at hr
    calc (u + v) ^ (m + 2) = (u + v) ^ (m + 1) * (u + v) := pow_succ _ (m + 1)
      _ = (u ^ (m + 1) + ((m + 1 : ℕ) : S) * u ^ m * v + v ^ 2 * r) * (u + v) := by rw [hr]
      _ = u ^ (m + 2) + ((m + 2 : ℕ) : S) * u ^ (m + 1) * v +
            v ^ 2 * ((m + 1 : S) * u ^ m + r * (u + v)) := by
          push_cast
          ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma poly_eval_taylor {S : Type*} [CommRing S] (Q : Polynomial S) (u v : S) :
    ∃ r : S, Q.eval (u + v) = Q.eval u + Q.derivative.eval u * v + v ^ 2 * r := by
  classical
  have hr_term : ∀ m ∈ Q.support,
      ∃ r : S, (u + v) ^ m = u ^ m + (m : S) * u ^ (m - 1) * v + v ^ 2 * r :=
    fun m _ ↦ add_pow_taylor u v m
  choose r hr using hr_term
  refine ⟨∑ m ∈ Q.support.attach, Q.coeff m.1 * r m.1 m.2, ?_⟩
  have hLHS : Q.eval (u + v) =
      ∑ m ∈ Q.support.attach,
        Q.coeff m.1 * (u ^ m.1 + (m.1 : S) * u ^ (m.1 - 1) * v + v ^ 2 * r m.1 m.2) := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    rw [← Finset.sum_attach Q.support
      (fun m ↦ Polynomial.eval (u + v) (Polynomial.C (Q.coeff m) * Polynomial.X ^ m))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hr m.1 m.2]
  have hRHS1 : Q.eval u = ∑ m ∈ Q.support.attach, Q.coeff m.1 * u ^ m.1 := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    rw [← Finset.sum_attach Q.support]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hRHS2 : Q.derivative.eval u =
      ∑ m ∈ Q.support.attach, Q.coeff m.1 * (m.1 : S) * u ^ (m.1 - 1) := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow, Polynomial.derivative_sum]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    rw [← Finset.sum_attach Q.support]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hLHS, hRHS1, hRHS2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma powerSeries_coeff_mul_eq_zero_of_lt {R₀ : Type*} [CommRing R₀]
    {v : PowerSeries R₀} {n : ℕ} (hv : ∀ j < n, PowerSeries.coeff j v = 0)
    (w : PowerSeries R₀) {k : ℕ} (hk : k < n) :
    PowerSeries.coeff k (v * w) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hv p.1 (by omega), zero_mul]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma exists_finset_mem_subring_of_algPowSer {k : Type*} [Field k] [CharZero k] {d : ℕ}
    (f : AlgPowSer k d) :
    ∃ S : Finset k, ∀ α : Fin d →₀ ℕ,
      MvPowerSeries.coeff α (f : MvPowerSeries (Fin d) k) ∈ Subring.closure (S : Set k) := by
  classical
  have hf_alg : IsAlgebraic (MvPolynomial (Fin d) k) (f : MvPowerSeries (Fin d) k) := f.2
  obtain ⟨P₀, hP₀_ne, hP₀_eval⟩ := hf_alg
  let ι : MvPolynomial (Fin d) k →+* MvPowerSeries (Fin d) k :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  let degSet : ℕ → Prop := fun m ↦ ∃ P : Polynomial (MvPolynomial (Fin d) k),
    P ≠ 0 ∧ P.natDegree = m ∧ Polynomial.aeval (f : MvPowerSeries (Fin d) k) P = 0
  have hdeg_ex : ∃ m, degSet m := ⟨P₀.natDegree, P₀, hP₀_ne, rfl, hP₀_eval⟩
  let m_min := Nat.find hdeg_ex
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hdeg_ex
  have hP_deg_pos : 0 < P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP_ne (by rw [hP_eq, h, map_zero])
    have hev : (P.coeff 0 : MvPowerSeries (Fin d) k) = 0 := by
      have h1 := hP_eval
      rw [hP_eq, Polynomial.aeval_C] at h1
      exact h1
    exact hc0 (MvPolynomial.coe_injective (R := k) (σ := Fin d) (by simpa using hev))
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0
    have hc := congrArg
      (fun Q : Polynomial (MvPolynomial (Fin d) k) ↦ Q.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hsub : P.natDegree - 1 + 1 = P.natDegree := Nat.sub_add_cancel hP_deg_pos
    rw [← Nat.cast_add_one, hsub] at hc
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hnat : ((P.natDegree : ℕ) : MvPolynomial (Fin d) k) ≠ 0 :=
      Nat.cast_ne_zero.mpr hP_deg_pos.ne'
    exact (mul_ne_zero hlead hnat) hc
  have hP'_deg_lt : P.derivative.natDegree < m_min := by
    dsimp only [m_min]
    rw [← hP_deg]
    exact Polynomial.natDegree_derivative_lt hP_deg_pos.ne'
  have hP'_eval_ne : Polynomial.aeval (f : MvPowerSeries (Fin d) k) P.derivative ≠ 0 := by
    intro hev0
    exact Nat.find_min hdeg_ex hP'_deg_lt ⟨P.derivative, hP'_ne, rfl, hev0⟩
  let scale := scaleHom k d
  let evalPolyScale : MvPolynomial (Fin d) k →+* PowerSeries (MvPolynomial (Fin d) k) :=
    scale.comp ι
  let Q : Polynomial (PowerSeries (MvPolynomial (Fin d) k)) := P.map evalPolyScale
  have hQ_eval : Q.eval (scale (f : MvPowerSeries (Fin d) k)) = 0 := by
    change (P.map evalPolyScale).eval₂ (RingHom.id _) (scale (f : MvPowerSeries (Fin d) k)) = 0
    rw [Polynomial.eval₂_map, RingHom.id_comp, ← Polynomial.hom_eval₂]
    have hev : P.eval₂ ι (f : MvPowerSeries (Fin d) k) = 0 := hP_eval
    rw [hev, map_zero]
  have hQ'_eval_ne : Q.derivative.eval (scale (f : MvPowerSeries (Fin d) k)) ≠ 0 := by
    intro h0
    change (P.map evalPolyScale).derivative.eval₂ (RingHom.id _)
      (scale (f : MvPowerSeries (Fin d) k)) = 0 at h0
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, RingHom.id_comp,
      ← Polynomial.hom_eval₂] at h0
    have h0' : Polynomial.aeval (f : MvPowerSeries (Fin d) k) P.derivative = 0 := by
      rw [Polynomial.aeval_def]
      exact scaleHom_injective (h0.trans (map_zero scale).symm)
    exact hP'_eval_ne h0'
  have hex_e : ∃ e : ℕ,
      PowerSeries.coeff e (Q.derivative.eval (scale (f : MvPowerSeries (Fin d) k))) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hQ'_eval_ne (PowerSeries.ext hnone)
  let e : ℕ := Nat.find hex_e
  let d₀ : MvPolynomial (Fin d) k :=
    PowerSeries.coeff e (Q.derivative.eval (scale (f : MvPowerSeries (Fin d) k)))
  have hd₀_ne : d₀ ≠ 0 := Nat.find_spec hex_e
  have hd₀_min : ∀ j < e,
      PowerSeries.coeff j (Q.derivative.eval (scale (f : MvPowerSeries (Fin d) k))) = 0 := by
    intro j hj
    have h := Nat.find_min hex_e hj
    push Not at h
    exact h
  have hd₀_supp_ne : d₀.support.Nonempty := MvPolynomial.support_nonempty.mpr hd₀_ne
  have hd₀_lex : (d₀.support.image toLex).Nonempty := hd₀_supp_ne.image toLex
  obtain ⟨α₀_lex, hα₀_lex_mem, hα₀_lex_max⟩ :=
    (d₀.support.image toLex).exists_max_image id hd₀_lex
  obtain ⟨α₀, hα₀_supp, hα₀_eq⟩ := Finset.mem_image.mp hα₀_lex_mem
  let ftrunc : MvPolynomial (Fin d) k := (f : MvPowerSeries (Fin d) k).truncTotal (e + 1)
  let S_P : Finset k := P.support.biUnion fun i ↦
    (P.coeff i).support.image fun α ↦ (P.coeff i).coeff α
  let S_f : Finset k := ftrunc.support.image fun α ↦ ftrunc.coeff α
  let S_d : Finset k := d₀.support.image fun α ↦ d₀.coeff α
  let S : Finset k := S_P ∪ S_f ∪ S_d ∪ {(d₀.coeff α₀)⁻¹}
  let A₀ : Subring k := Subring.closure (S : Set k)
  refine ⟨S, ?_⟩
  have hP_coeff_mem : ∀ i : ℕ, ∀ α : Fin d →₀ ℕ, (P.coeff i).coeff α ∈ A₀ := by
    intro i α
    by_cases hi : i ∈ P.support
    · by_cases hα : α ∈ (P.coeff i).support
      · exact Subring.subset_closure (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.mem_image_of_mem _ hα⟩))))
      · rw [MvPolynomial.notMem_support_iff.mp hα]; exact A₀.zero_mem
    · rw [Polynomial.notMem_support_iff.mp hi, MvPolynomial.coeff_zero]; exact A₀.zero_mem
  have hd₀_coeff_mem : ∀ α : Fin d →₀ ℕ, d₀.coeff α ∈ A₀ := by
    intro α
    by_cases hα : α ∈ d₀.support
    · exact Subring.subset_closure (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hα)))
    · rw [MvPolynomial.notMem_support_iff.mp hα]; exact A₀.zero_mem
  have hd₀_inv_mem : ∃ α₀' ∈ d₀.support,
      (∀ α ∈ d₀.support, toLex α ≤ toLex α₀') ∧ (d₀.coeff α₀')⁻¹ ∈ A₀ :=
    ⟨α₀, hα₀_supp,
      fun α hα ↦ hα₀_eq ▸ hα₀_lex_max (toLex α) (Finset.mem_image_of_mem _ hα),
      Subring.subset_closure (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩
  have hdeg_ind : ∀ n : ℕ, ∀ α : Fin d →₀ ℕ,
      α.degree < n → MvPowerSeries.coeff α (f : MvPowerSeries (Fin d) k) ∈ A₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases le_or_gt n (e + 1) with hle | hgt
      · intro α hα
        have hlt : α.degree < e + 1 := lt_of_lt_of_le hα hle
        have heq : MvPowerSeries.coeff α (f : MvPowerSeries (Fin d) k) = ftrunc.coeff α := by
          dsimp only [ftrunc]
          rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        rw [heq]
        by_cases hsupp : α ∈ ftrunc.support
        · exact Subring.subset_closure (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsupp))))
        · rw [MvPolynomial.notMem_support_iff.mp hsupp]; exact A₀.zero_mem
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hme : e < m := by omega
        let f_lt : MvPowerSeries (Fin d) k :=
          ((f : MvPowerSeries (Fin d) k).truncTotal m : MvPowerSeries (Fin d) k)
        let u : PowerSeries (MvPolynomial (Fin d) k) := scale f_lt
        let v : PowerSeries (MvPolynomial (Fin d) k) := scale (f : MvPowerSeries (Fin d) k) - u
        have hv_lt : ∀ j < m, PowerSeries.coeff j v = 0 := by
          intro j hj
          have hs1 : PowerSeries.coeff j (scale (f : MvPowerSeries (Fin d) k)) =
              homogPoly j (f : MvPowerSeries (Fin d) k) := coeff_scaleHom k d j _
          have hs2 : PowerSeries.coeff j u = homogPoly j f_lt := coeff_scaleHom k d j f_lt
          rw [map_sub, hs1, hs2, sub_eq_zero]
          ext α
          rw [coeff_homogPoly, coeff_homogPoly]
          split_ifs with hdeg
          · dsimp only [f_lt]
            change MvPowerSeries.coeff α (f : MvPowerSeries (Fin d) k) =
              ((f : MvPowerSeries (Fin d) k).truncTotal m).coeff α
            rw [MvPowerSeries.coeff_truncTotal_eq_ite,
              ite_eq_left_iff.mpr fun h ↦ absurd (hdeg ▸ hj) h]
          · rfl
        have hv_at : PowerSeries.coeff m v = homogPoly m (f : MvPowerSeries (Fin d) k) := by
          have hs1 : PowerSeries.coeff m (scale (f : MvPowerSeries (Fin d) k)) =
              homogPoly m (f : MvPowerSeries (Fin d) k) := coeff_scaleHom k d m _
          have hs2 : PowerSeries.coeff m u = homogPoly m f_lt := coeff_scaleHom k d m f_lt
          rw [map_sub, hs1, hs2, sub_eq_self]
          ext α
          rw [coeff_homogPoly]
          split_ifs with hdeg
          · dsimp only [f_lt]
            change ((f : MvPowerSeries (Fin d) k).truncTotal m).coeff α = 0
            rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_right_iff.mpr fun h ↦ by omega]
          · simp
        have hQf'_agree : ∀ j < m, PowerSeries.coeff j (Q.derivative.eval u) =
            PowerSeries.coeff j (Q.derivative.eval (scale (f : MvPowerSeries (Fin d) k))) := by
          intro j hj
          have hdiv := Polynomial.sub_dvd_eval_sub (scale (f : MvPowerSeries (Fin d) k)) u
            Q.derivative
          obtain ⟨w, hw⟩ := hdiv
          have hsub_eq : Q.derivative.eval (scale (f : MvPowerSeries (Fin d) k)) -
              Q.derivative.eval u = v * w := hw
          have hj0 := powerSeries_coeff_mul_eq_zero_of_lt hv_lt w hj
          rw [← hsub_eq, map_sub, sub_eq_zero] at hj0
          exact hj0.symm
        obtain ⟨r, hr⟩ := poly_eval_taylor Q u v
        have hadd : u + v = scale (f : MvPowerSeries (Fin d) k) := by simp [v]
        rw [hadd, hQ_eval] at hr
        have hcoeff_sum := congrArg (PowerSeries.coeff (m + e)) hr.symm
        rw [map_zero, map_add, map_add] at hcoeff_sum
        have hv2_zero : PowerSeries.coeff (m + e) (v ^ 2 * r) = 0 := by
          rw [sq, mul_assoc, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < m
          · rw [hv_lt p.1 hp1, zero_mul]
          · have hp2 : p.2 < m := by omega
            rw [powerSeries_coeff_mul_eq_zero_of_lt hv_lt r hp2, mul_zero]
        have hderiv_mul : PowerSeries.coeff (m + e) (Q.derivative.eval u * v) =
            d₀ * homogPoly m (f : MvPowerSeries (Fin d) k) := by
          rw [PowerSeries.coeff_mul]
          have hmem_em : (e, m) ∈ Finset.HasAntidiagonal.antidiagonal (m + e) :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_comm e m)
          rw [Finset.sum_eq_single (e, m)]
          · rw [hQf'_agree e hme, hv_at]
          · intro p hp hp_ne
            have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            by_cases hp2 : p.2 < m
            · rw [hv_lt p.2 hp2, mul_zero]
            · have hp1_le : p.1 ≤ e := by omega
              have hp1_lt : p.1 < e := lt_of_le_of_ne hp1_le fun h1 ↦
                hp_ne (Prod.ext h1 (by omega))
              rw [hQf'_agree p.1 (lt_trans hp1_lt hme), hd₀_min p.1 hp1_lt, zero_mul]
          · intro hnot
            exact False.elim (hnot hmem_em)
        rw [hv2_zero, add_zero, hderiv_mul] at hcoeff_sum
        have hmul_eq : d₀ * homogPoly m (f : MvPowerSeries (Fin d) k) =
            - PowerSeries.coeff (m + e) (Q.eval u) := eq_neg_of_add_eq_zero_right hcoeff_sum
        let subPoly : Subring (PowerSeries (MvPolynomial (Fin d) k)) :=
          { carrier := {s | ∀ j α, (PowerSeries.coeff j s).coeff α ∈ A₀}
            mul_mem' := fun {s₁ s₂} hs₁ hs₂ j α ↦ by
              rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
              refine A₀.sum_mem fun p _ ↦ ?_
              rw [MvPolynomial.coeff_mul]
              exact A₀.sum_mem fun q _ ↦ A₀.mul_mem (hs₁ p.1 q.1) (hs₂ p.2 q.2)
            one_mem' := fun j α ↦ by
              rw [PowerSeries.coeff_one]
              split_ifs
              · rw [MvPolynomial.coeff_one]
                split_ifs <;> [exact A₀.one_mem; exact A₀.zero_mem]
              · simp [A₀.zero_mem]
            add_mem' := fun {s₁ s₂} hs₁ hs₂ j α ↦ by
              rw [map_add, MvPolynomial.coeff_add]
              exact A₀.add_mem (hs₁ j α) (hs₂ j α)
            zero_mem' := fun j α ↦ by simp [A₀.zero_mem]
            neg_mem' := fun {s} hs j α ↦ by
              rw [map_neg, MvPolynomial.coeff_neg]
              exact A₀.neg_mem (hs j α) }
        have hu_mem : u ∈ subPoly := by
          intro j α
          have hs_coeff : PowerSeries.coeff j u = homogPoly j f_lt := coeff_scaleHom k d j f_lt
          rw [hs_coeff, coeff_homogPoly]
          split_ifs with hdeg
          · dsimp only [f_lt]
            change ((f : MvPowerSeries (Fin d) k).truncTotal m).coeff α ∈ A₀
            rw [MvPowerSeries.coeff_truncTotal_eq_ite]
            split_ifs with hlt_m
            · exact ih m (Nat.lt_succ_self m) α hlt_m
            · exact A₀.zero_mem
          · exact A₀.zero_mem
        have hQcoeff_mem : ∀ i : ℕ, Q.coeff i ∈ subPoly := by
          intro i j α
          dsimp only [Q]
          rw [Polynomial.coeff_map]
          have hs_coeff : PowerSeries.coeff j (evalPolyScale (P.coeff i)) =
              homogPoly j (ι (P.coeff i)) := by
            dsimp only [evalPolyScale, scale, RingHom.comp_apply]
            exact coeff_scaleHom k d j (ι (P.coeff i))
          rw [hs_coeff, coeff_homogPoly]
          split_ifs
          · exact hP_coeff_mem i α
          · exact A₀.zero_mem
        have hQu_mem : Q.eval u ∈ subPoly := by
          rw [Q.as_sum_support_C_mul_X_pow, ← Polynomial.coe_evalRingHom, map_sum,
            Polynomial.coe_evalRingHom]
          refine subPoly.sum_mem fun i _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          exact subPoly.mul_mem (hQcoeff_mem i) (subPoly.pow_mem hu_mem i)
        have hhm_mem : ∀ γ : Fin d →₀ ℕ,
            (d₀ * homogPoly m (f : MvPowerSeries (Fin d) k)).coeff γ ∈ A₀ := by
          intro γ
          rw [hmul_eq, MvPolynomial.coeff_neg]
          exact A₀.neg_mem (hQu_mem (m + e) γ)
        have hhom_mem := coeff_mem_subring_of_mul_mem A₀ d₀
          (homogPoly m (f : MvPowerSeries (Fin d) k)) hd₀_coeff_mem hd₀_inv_mem hhm_mem
        intro α hα
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hα) with hlt | heq
        · exact ih m (Nat.lt_succ_self m) α hlt
        · have heq_coeff : MvPowerSeries.coeff α (f : MvPowerSeries (Fin d) k) =
              (homogPoly m (f : MvPowerSeries (Fin d) k)).coeff α := by
            rw [coeff_homogPoly, ite_eq_left_iff.mpr fun h ↦ absurd heq h]
          rw [heq_coeff]
          exact hhom_mem α
  intro α
  exact hdeg_ind (α.degree + 1) α (Nat.lt_succ_self _)

end SubringCoeff

section Descent

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma finiteType_subring_closure {k : Type*} [CommRing k] (S : Finset k) :
    Algebra.FiniteType ℤ (Subring.closure (S : Set k)) := by
  let A₀ := Subring.closure (S : Set k)
  let φ : MvPolynomial S ℤ →ₐ[ℤ] A₀ :=
    MvPolynomial.aeval fun s : S ↦ (⟨s.1, Subring.subset_closure s.2⟩ : A₀)
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    suffices h : ∃ p : MvPolynomial S ℤ, (φ p : k) = x by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, Subtype.ext hp⟩
    induction hx using Subring.closure_induction with
    | mem s hs => exact ⟨MvPolynomial.X ⟨s, hs⟩, by simp [φ]⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | add _ _ _ _ hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨p + q, by simp⟩
    | neg _ _ hp =>
      obtain ⟨p, rfl⟩ := hp
      exact ⟨-p, by simp⟩
    | mul _ _ _ _ hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨p * q, by simp⟩
  have _ : Algebra.FiniteType ℤ (MvPolynomial S ℤ) := inferInstance
  exact Algebra.FiniteType.of_surjective φ hsurj

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma mvPowerSeries_map_comp_coe_intCast {A B : Type*} [CommRing A] [CommRing B]
    (d : ℕ) (f : A →+* B) :
    (MvPowerSeries.map (σ := Fin d) f).comp
      (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom A))) =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom B)) := by
  apply MvPolynomial.ringHom_ext
  · intro n
    ext α
    simp
  · intro i
    ext α
    simp

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma mvPowerSeries_map_eval₂_intCast {A B : Type*} [CommRing A] [CommRing B]
    {d n : ℕ} (f : A →+* B) (a : Fin n → MvPowerSeries (Fin d) A)
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ)) :
    MvPolynomial.eval₂
      (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom B)))
      (fun j ↦ MvPowerSeries.map f (a j)) P =
    MvPowerSeries.map f
      (MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom A)))
        a P) := by
  rw [← mvPowerSeries_map_comp_coe_intCast d f, MvPolynomial.hom_eval₂]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private lemma eval₂_algPowSer_val {k : Type*} [Field k] {d n : ℕ}
    (a : Fin n → AlgPowSer k d)
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin d) k)) :
    MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom
      (fun j ↦ (a j : MvPowerSeries (Fin d) k)) P =
    ((MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d))
      a P : AlgPowSer k d) : MvPowerSeries (Fin d) k) := by
  let v : AlgPowSer k d →+* MvPowerSeries (Fin d) k := (AlgPowSer k d).val.toRingHom
  have hcomp : v.comp (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) =
      MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      ext α
      rfl
    · intro i
      ext α
      rfl
  have hev := MvPolynomial.hom_eval₂ P
    (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) v a
  rw [hcomp] at hev
  exact hev.symm

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem exists_finiteField_mvPowerSeries_eval_eq_zero
    {k : Type u} [Field k] [CharZero k] {d m n : ℕ} (ν₀ : Fin n)
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ))
    (y : Fin n → MvPowerSeries (Fin d) k)
    (hy : ∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp
          (MvPolynomial.map (Int.castRingHom k)))
        y (F i) = 0)
    (hnz : y ν₀ ≠ 0) :
    ∃ (kp : Type u) (_ : Field kp) (p : ℕ) (_ : Fact p.Prime) (_ : CharP kp p)
      (yp : Fin n → MvPowerSeries (Fin d) kp),
      (∀ i : Fin m,
        MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp
            (MvPolynomial.map (Int.castRingHom kp)))
          yp (F i) = 0) ∧
      yp ν₀ ≠ 0 := by
  classical
  have hex0 : ∃ α₀ : Fin d →₀ ℕ, MvPowerSeries.coeff α₀ (y ν₀) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hnz (MvPowerSeries.ext hnone)
  obtain ⟨α₀, hα₀_ne⟩ := hex0
  let c : ℕ := α₀.degree + 1
  let ι_k : MvPolynomial (Fin d) ℤ →+* MvPolynomial (Fin d) k :=
    MvPolynomial.map (Int.castRingHom k)
  let F_k : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k) :=
    fun i ↦ MvPolynomial.map ι_k (F i)
  have hy_k : ∀ i : Fin m,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (F_k i) = 0 := by
    intro i
    dsimp only [F_k]
    rw [MvPolynomial.eval₂_map]
    exact hy i
  obtain ⟨a, ha_sol, ha_sub⟩ :=
    exists_algPowSer_eval_eq_zero_of_mvPowerSeries k d F_k y hy_k c
  have ha0_coeff : MvPowerSeries.coeff α₀ (a ν₀ : MvPowerSeries (Fin d) k) ≠ 0 := by
    have hmem := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff
      ((a ν₀ : MvPowerSeries (Fin d) k) - y ν₀) c).mp
        (ha_sub ν₀) α₀ (Nat.lt_succ_self _)
    rw [map_sub, sub_eq_zero] at hmem
    rw [hmem]
    exact hα₀_ne
  choose S_a hS_a using fun ν : Fin n ↦ exists_finset_mem_subring_of_algPowSer (a ν)
  let S : Finset k := (Finset.univ.biUnion S_a) ∪
    {(MvPowerSeries.coeff α₀ (a ν₀ : MvPowerSeries (Fin d) k))⁻¹}
  let A₀ : Subring k := Subring.closure (S : Set k)
  have ha_mem : ∀ (ν : Fin n) (α : Fin d →₀ ℕ),
      MvPowerSeries.coeff α (a ν : MvPowerSeries (Fin d) k) ∈ A₀ := by
    intro ν α
    have hle : Subring.closure (S_a ν : Set k) ≤ A₀ :=
      Subring.closure_mono (Finset.coe_subset.mpr (le_trans
        (Finset.subset_biUnion_of_mem _ (Finset.mem_univ ν)) Finset.subset_union_left))
    exact hle (hS_a ν α)
  have hinv_mem : (MvPowerSeries.coeff α₀ (a ν₀ : MvPowerSeries (Fin d) k))⁻¹ ∈ A₀ :=
    Subring.subset_closure (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have _ : Algebra.FiniteType ℤ A₀ := finiteType_subring_closure S
  obtain ⟨𝔪₀, _, h𝔪₀_max⟩ := Ideal.exists_le_maximal (⊥ : Ideal A₀) bot_ne_top
  let _ : Field (↥A₀ ⧸ 𝔪₀) := Ideal.Quotient.field 𝔪₀
  let 𝔪ℤ : Ideal ℤ := 𝔪₀.under ℤ
  have _ : 𝔪ℤ.IsMaximal := Ideal.isMaximal_under_of_finiteType ℤ 𝔪₀
  have hfin_ℤ : Finite (ℤ ⧸ 𝔪ℤ) := by
    have hne : 𝔪ℤ ≠ ⊥ := by
      intro h0
      have h2_not_mem : (2 : ℤ) ∉ 𝔪ℤ := by
        rw [h0, Ideal.mem_bot]; decide
      have hle_lt : 𝔪ℤ < Ideal.span {(2 : ℤ)} := by
        rw [h0, bot_lt_iff_ne_bot]
        intro hsp
        have h2m : (2 : ℤ) ∈ (⊥ : Ideal ℤ) :=
          hsp ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
        rw [Ideal.mem_bot] at h2m
        omega
      have heq_sp : 𝔪ℤ = Ideal.span {(2 : ℤ)} :=
        ‹𝔪ℤ.IsMaximal›.eq_of_le (by
          intro htop
          rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
          obtain ⟨k, hk⟩ := htop
          omega) hle_lt.le
      exact hle_lt.ne heq_sp
    obtain ⟨xℤ, hxℤ_mem, hxℤ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have _ : NeZero xℤ.natAbs := ⟨Int.natAbs_ne_zero.mpr hxℤ_ne⟩
    have _ : Finite (ℤ ⧸ Ideal.span {xℤ}) :=
      Finite.of_equiv _ (Int.quotientSpanEquivZMod xℤ).symm.toEquiv
    exact Finite.of_surjective
      (Ideal.quotientMap 𝔪ℤ (.id ℤ)
        ((Ideal.span_singleton_le_iff_mem 𝔪ℤ).mpr hxℤ_mem))
      (Ideal.quotientMap_surjective Function.surjective_id)
  have _ : Module.Finite ℤ (↥A₀ ⧸ 𝔪₀) :=
    finite_of_finite_type_of_isJacobsonRing ℤ (↥A₀ ⧸ 𝔪₀)
  let kp : Type u := ↥A₀ ⧸ 𝔪₀
  let φℤ : ℤ ⧸ 𝔪ℤ →+* ↥A₀ ⧸ 𝔪₀ :=
    Ideal.Quotient.lift 𝔪ℤ (algebraMap ℤ (↥A₀ ⧸ 𝔪₀)) fun r hr ↦ by
      change ((r : ℤ) : ↥A₀ ⧸ 𝔪₀) = 0
      have hr' : (r : A₀) ∈ 𝔪₀ := hr
      rw [← map_intCast (Ideal.Quotient.mk 𝔪₀) r, Ideal.Quotient.eq_zero_iff_mem]
      exact hr'
  let _ : Algebra (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀) := φℤ.toAlgebra
  have _ : IsScalarTower ℤ (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀) := ⟨fun r x y ↦ by
    change φℤ (r • x) * y = r • (φℤ x * y)
    rw [← Int.cast_smul_eq_zsmul (ℤ ⧸ 𝔪ℤ),
      ← Int.cast_smul_eq_zsmul (↥A₀ ⧸ 𝔪₀),
      smul_eq_mul, smul_eq_mul, map_mul, map_intCast, mul_assoc]⟩
  have _ : Module.Finite (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀) :=
    .of_restrictScalars_finite ℤ (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀)
  have _ : Finite kp := Module.finite_of_finite (ℤ ⧸ 𝔪ℤ)
  let p : ℕ := ringChar kp
  have hchar_pos : p ≠ 0 := by
    intro h0
    have _ : CharZero kp := charZero_of_inj_zero fun n hn ↦ by
      have hn' : p ∣ n := (ringChar.spec kp n).mp hn
      rw [h0, zero_dvd_iff] at hn'
      exact hn'
    exact (Set.toFinite (Set.range ((↑) : ℕ → kp))).not_infinite
      (Set.infinite_range_of_injective Nat.cast_injective)
  have hp_prime : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero kp p).resolve_right hchar_pos⟩
  have hcharP : CharP kp p := ringChar.charP kp
  let a₀ : Fin n → MvPowerSeries (Fin d) A₀ :=
    fun ν α ↦ ⟨MvPowerSeries.coeff α (a ν : MvPowerSeries (Fin d) k), ha_mem ν α⟩
  let qk : A₀ →+* kp := Ideal.Quotient.mk 𝔪₀
  let yp : Fin n → MvPowerSeries (Fin d) kp :=
    fun ν ↦ MvPowerSeries.map qk (a₀ ν)
  have ha₀_sol : ∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp
          (MvPolynomial.map (Int.castRingHom A₀)))
        a₀ (F i) = 0 := by
    intro i
    have hmap : MvPowerSeries.map A₀.subtype
        (MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp
            (MvPolynomial.map (Int.castRingHom A₀)))
          a₀ (F i)) = 0 := by
      rw [← mvPowerSeries_map_eval₂_intCast A₀.subtype a₀ (F i)]
      have ha_map : (fun j ↦ MvPowerSeries.map A₀.subtype (a₀ j)) =
          fun j ↦ (a j : MvPowerSeries (Fin d) k) := by
        ext j β
        rfl
      rw [ha_map]
      change MvPolynomial.eval₂ (MvPolynomial.coeToMvPowerSeries.ringHom.comp ι_k)
        (fun j ↦ (a j : MvPowerSeries (Fin d) k)) (F i) = 0
      rw [← MvPolynomial.eval₂_map]
      change MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom
        (fun j ↦ (a j : MvPowerSeries (Fin d) k)) (F_k i) = 0
      rw [eval₂_algPowSer_val, ha_sol i]
      rfl
    ext α
    have hcoeff := congrArg (MvPowerSeries.coeff α) hmap
    simpa [MvPowerSeries.coeff_map] using hcoeff
  refine ⟨kp, inferInstance, p, hp_prime, by convert hcharP, yp, fun i ↦ ?_, ?_⟩
  · dsimp only [yp]
    rw [mvPowerSeries_map_eval₂_intCast qk a₀ (F i), ha₀_sol i, map_zero]
  · intro h0
    have hcoeff0 : MvPowerSeries.coeff α₀ (yp ν₀) = 0 := by rw [h0]; simp
    rw [MvPowerSeries.coeff_map] at hcoeff0
    have hunit : IsUnit (a₀ ν₀ α₀) := by
      refine ⟨⟨a₀ ν₀ α₀, ⟨_, hinv_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
      · exact mul_inv_cancel₀ ha0_coeff
      · exact inv_mul_cancel₀ ha0_coeff
    exact (hunit.map qk).ne_zero hcoeff0

end Descent

end EquicharZeroDescent

end BigCohenMacaulay
end

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H2_R1.H1 := @BigCohenMacaulay.EquicharZeroDescent.exists_finiteField_mvPowerSeries_eval_eq_zero
