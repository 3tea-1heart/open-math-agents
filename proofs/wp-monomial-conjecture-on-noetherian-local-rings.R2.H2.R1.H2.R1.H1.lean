import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H2_R1
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Completion and passage to a full-dimensional minimal prime component

Proves `OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H2_R1.H1`:
for any Noetherian local ring `R` of Krull dimension `d` with system of parameters `x : Fin d → R`,
there exists a complete Noetherian local domain `T` of Krull dimension `d` with a ring homomorphism
`f : R →+* T` such that `(Ideal.span (Set.range (f ∘ x))).radical = IsLocalRing.maximalIdeal T`.

Proof outline:
1. Take the `maximalIdeal R`-adic completion `S := AdicCompletion (maximalIdeal R) R`.
2. Show `IsNoetherianRing S` via a surjective ring homomorphism from `MvPowerSeries s R`
   (where `s` generates `maximalIdeal R`) using `surjective_of_mk_map_comp_surjective`.
3. Since `R → S` is flat (`AdicCompletion.flat_of_isNoetherian`), it satisfies going-down
   (`Algebra.HasGoingDown.of_flat`); combined with `maximalIdeal S = (maximalIdeal R).map (algebraMap R S)`,
   Matsumura's height formula (`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`) gives
   `ringKrullDim S = ringKrullDim R = d`.
4. Choose a length-`d` strict chain of primes in `S`, let `P` be its minimal (head) prime, and set
   `T := S ⧸ P`. Then `T` is a Noetherian local domain of Krull dimension `d`, `maximalIdeal T`-adically
   complete (via `AdicCompletion.map_surjective` and `IsHausdorff`), and the image of `x` generates
   an `maximalIdeal T`-primary ideal.
-/

namespace MonomialCompleteDomain

open IsLocalRing

section NoetherianCompletion

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

private lemma factorPow_evalₐ {A : Type*} [CommRing A] (I : Ideal A) {k n : ℕ} (hle : k ≤ n)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I k x := by
  induction x using AdicCompletion.induction_on with
  | h y =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    change Ideal.Quotient.mk (I ^ k) (y.val n) = Ideal.Quotient.mk (I ^ k) (y.val k)
    rw [Ideal.Quotient.eq]
    have h1 := (y.property hle).symm
    rw [SModEq.sub_mem] at h1
    simpa [Ideal.mul_top] using h1

private lemma isNoetherianRing_adicCompletion_maximalIdeal :
    IsNoetherianRing (AdicCompletion (maximalIdeal R) R) := by
  classical
  set m : Ideal R := maximalIdeal R
  set S := AdicCompletion m R
  obtain ⟨s, hs⟩ := m.fg_of_isNoetherianRing
  set Jp : Ideal (MvPolynomial s R) := MvPolynomial.idealOfVars s R
  let ev : MvPolynomial s R →+* R := MvPolynomial.eval₂Hom (RingHom.id R) Subtype.val
  have hev_le : Jp ≤ Ideal.comap ev m := by
    dsimp only [Jp]
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ev (MvPolynomial.X i) ∈ m
    rw [← hs]
    simp only [ev, MvPolynomial.eval₂Hom_X']
    exact Ideal.subset_span i.property
  have hev_pow (n : ℕ) : Jp ^ n ≤ Ideal.comap ev (m ^ n) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    have h1 : Jp.map ev ≤ m := Ideal.map_le_iff_le_comap.mpr hev_le
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mono ih h1
  let q (n : ℕ) : MvPolynomial s R ⧸ Jp ^ n →+* R ⧸ m ^ n :=
    Ideal.Quotient.lift (Jp ^ n) ((Ideal.Quotient.mk (m ^ n)).comp ev) fun a ha =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hev_pow n ha)
  let e : MvPowerSeries s R ≃ₐ[MvPolynomial s R] AdicCompletion Jp (MvPolynomial s R) :=
    MvPowerSeries.toAdicCompletionAlgEquiv s R
  let f (n : ℕ) : MvPowerSeries s R →+* R ⧸ m ^ n :=
    (q n).comp ((AdicCompletion.evalₐ Jp n).toRingHom.comp e.toRingHom)
  have hf_compat : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow m hle).comp (f n) = f k := by
    intro k n hle
    ext F
    change Ideal.Quotient.factorPow m hle (q n (AdicCompletion.evalₐ Jp n (e F))) =
      q k (AdicCompletion.evalₐ Jp k (e F))
    rw [← factorPow_evalₐ Jp hle (e F)]
    generalize AdicCompletion.evalₐ Jp n (e F) = z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let Φ : MvPowerSeries s R →+* S := AdicCompletion.liftRingHom m f hf_compat
  have hΦ_coe (p : MvPolynomial s R) :
      Φ (p : MvPowerSeries s R) = algebraMap R S (ev p) := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom]
    change q n (AdicCompletion.evalₐ Jp n (e (algebraMap (MvPolynomial s R) (MvPowerSeries s R) p))) =
      AdicCompletion.evalₐ m n (AdicCompletion.of m R (ev p))
    rw [e.commutes p, AdicCompletion.evalₐ_of]
    change q n (AdicCompletion.evalₐ Jp n (AdicCompletion.of Jp (MvPolynomial s R) p)) = _
    rw [AdicCompletion.evalₐ_of]
    rfl
  have hΦ_C (r : R) : Φ (MvPowerSeries.C r) = algebraMap R S r := by
    have hC : MvPowerSeries.C r = ((MvPolynomial.C r : MvPolynomial s R) : MvPowerSeries s R) := by
      simp
    rw [hC, hΦ_coe]
    simp [ev]
  have hΦ_X (i : s) : Φ (MvPowerSeries.X i) = algebraMap R S i.val := by
    have hX : MvPowerSeries.X i = ((MvPolynomial.X i : MvPolynomial s R) : MvPowerSeries s R) := by
      simp
    rw [hX, hΦ_coe]
    simp [ev]
  let J : Ideal (MvPowerSeries s R) := Ideal.span (Set.range (MvPowerSeries.X : s → MvPowerSeries s R))
  have hJ_map : J.map Φ = maximalIdeal S := by
    have hmap_m : (maximalIdeal R).map (algebraMap R S) =
        (Ideal.span (s : Set R)).map (algebraMap R S) :=
      congrArg (Ideal.map (algebraMap R S)) hs.symm
    dsimp only [J]
    rw [AdicCompletion.maximalIdeal_eq_map, hmap_m, Ideal.map_span, Ideal.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ⟨a, ha, (hΦ_X ⟨a, ha⟩).symm⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨MvPowerSeries.X ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hΦ_X ⟨a, ha⟩⟩
  have hHaus : IsHausdorff (J.map Φ) S := by
    rw [hJ_map]
    infer_instance
  have hSurj_quot : Function.Surjective ((Ideal.Quotient.mk (J.map Φ)).comp Φ) := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hbij := AdicCompletion.residueField_map_bijective R
    obtain ⟨w, hw⟩ := hbij.2 (residue S z)
    obtain ⟨r, rfl⟩ := residue_surjective w
    refine ⟨MvPowerSeries.C r, ?_⟩
    simp only [RingHom.comp_apply, hΦ_C]
    rw [IsLocalRing.ResidueField.map_residue] at hw
    change Ideal.Quotient.mk (maximalIdeal S) (algebraMap R S r) =
      Ideal.Quotient.mk (maximalIdeal S) z at hw
    rw [Ideal.Quotient.eq] at hw ⊢
    rwa [hJ_map]
  have hΦ_surj : Function.Surjective Φ :=
    surjective_of_mk_map_comp_surjective (I := J) Φ hSurj_quot
  exact isNoetherianRing_of_surjective (MvPowerSeries s R) S Φ hΦ_surj

private lemma ringKrullDim_adicCompletion_eq :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = ringKrullDim R := by
  set S := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing S := isNoetherianRing_adicCompletion_maximalIdeal
  have : Module.Flat R S := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  have hcomap : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R :=
    IsLocalRing.maximalIdeal_comap (algebraMap R S)
  have : (maximalIdeal S).LiesOver (maximalIdeal R) := ⟨hcomap.symm⟩
  have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (R := R) (S := S)
    (maximalIdeal R) (maximalIdeal S)
  have hmap : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
    (AdicCompletion.maximalIdeal_eq_map (R := R)).symm
  have hzero : ((maximalIdeal S).map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)))).height = 0 := by
    have hbot : (maximalIdeal S).map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))) = ⊥ := by
      rw [hmap]
      exact Ideal.map_quotient_self (maximalIdeal S)
    rw [hbot]
    have hdom : IsDomain (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
      rw [hmap]
      infer_instance
    have : (⊥ : Ideal (S ⧸ (maximalIdeal R).map (algebraMap R S))).IsPrime := Ideal.isPrime_bot
    rw [Ideal.height_eq_zero_iff]
    exact ⟨⟨inferInstance, bot_le⟩, fun _ _ _ => bot_le⟩
  rw [hzero, add_zero] at hht
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R), hht]

private lemma maximalIdeal_map_quotient
    {S : Type*} [CommRing S] [IsLocalRing S] (P : Ideal S) [P.IsPrime]
    [IsLocalRing (S ⧸ P)] :
    (maximalIdeal S).map (Ideal.Quotient.mk P) = maximalIdeal (S ⧸ P) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    change Ideal.Quotient.mk P s ∈ maximalIdeal (S ⧸ P)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
    have h1 : s * r - 1 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ht, sub_self]
    have hP_le : P ≤ maximalIdeal S := IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top'
    have hsr : s * r ∈ maximalIdeal S := Ideal.mul_mem_right r _ hs
    have h1m : (1 : S) ∈ maximalIdeal S := by
      have hsub := Ideal.sub_mem _ hsr (hP_le h1)
      rwa [sub_sub_cancel] at hsub
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  · intro y hy
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.mem_map_of_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp hy (hu.map (Ideal.Quotient.mk P))

private lemma isAdicComplete_quotient_prime
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (P : Ideal S) [P.IsPrime]
    [IsLocalRing (S ⧸ P)] :
    IsAdicComplete (maximalIdeal (S ⧸ P)) (S ⧸ P) := by
  have hmax : (maximalIdeal S).map (Ideal.Quotient.mk P) = maximalIdeal (S ⧸ P) :=
    maximalIdeal_map_quotient P
  rw [← hmax]
  change IsAdicComplete ((maximalIdeal S).map (algebraMap S (S ⧸ P))) (S ⧸ P)
  rw [IsAdicComplete.map_algebraMap_iff]
  rw [← AdicCompletion.of_bijective_iff]
  constructor
  · have hHausT : IsHausdorff (maximalIdeal (S ⧸ P)) (S ⧸ P) := inferInstance
    rw [← hmax] at hHausT
    change IsHausdorff ((maximalIdeal S).map (algebraMap S (S ⧸ P))) (S ⧸ P) at hHausT
    have hHausS : IsHausdorff (maximalIdeal S) (S ⧸ P) :=
      (IsHausdorff.map_algebraMap_iff (R := S) (S := S ⧸ P) (I := maximalIdeal S)
        (M := S ⧸ P)).mp hHausT
    exact AdicCompletion.of_injective_iff.mpr hHausS
  · let qₗ : S →ₗ[S] S ⧸ P := (Ideal.Quotient.mkₐ S P).toLinearMap
    have hq_surj : Function.Surjective qₗ := Ideal.Quotient.mk_surjective
    have hmap_surj : Function.Surjective (AdicCompletion.map (maximalIdeal S) qₗ) :=
      AdicCompletion.map_surjective (maximalIdeal S) hq_surj
    have hofS_surj : Function.Surjective (AdicCompletion.of (maximalIdeal S) S) :=
      (AdicCompletion.of_bijective_iff.mpr inferInstance).2
    intro y
    obtain ⟨z, rfl⟩ := hmap_surj y
    obtain ⟨s, rfl⟩ := hofS_surj z
    refine ⟨qₗ s, ?_⟩
    exact (AdicCompletion.map_of (maximalIdeal S) qₗ s).symm

end NoetherianCompletion

end MonomialCompleteDomain

theorem OMA.solution :
    OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H2_R1.H1 := by
  classical
  intro R _ _ _ d hd hdim x hx _
  set S := AdicCompletion (IsLocalRing.maximalIdeal R) R
  have : IsNoetherianRing S := MonomialCompleteDomain.isNoetherianRing_adicCompletion_maximalIdeal
  have hdimS : ringKrullDim S = d := by
    rw [MonomialCompleteDomain.ringKrullDim_adicCompletion_eq, hdim]
  have hhtS : (IsLocalRing.maximalIdeal S).height = d := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
    rw [hdimS] at h1
    exact WithBot.coe_injective h1
  have : (IsLocalRing.maximalIdeal S).FiniteHeight := by
    rw [Ideal.finiteHeight_iff]
    right
    rw [hhtS]
    exact WithTop.coe_ne_top
  obtain ⟨L, hL_last, hL_len⟩ := (IsLocalRing.maximalIdeal S).exists_ltSeries_length_eq_height
  rw [hhtS] at hL_len
  have hL_len' : L.length = d := Nat.cast_injective hL_len
  let P : Ideal S := L.head.asIdeal
  have hP_prime : P.IsPrime := L.head.isPrime
  let T := S ⧸ P
  have : IsLocalRing T := IsLocalRing.of_surjective' (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  let q : S →+* T := Ideal.Quotient.mk P
  let f : R →+* T := q.comp (algebraMap R S)
  have hmaxT : (IsLocalRing.maximalIdeal S).map q = IsLocalRing.maximalIdeal T :=
    MonomialCompleteDomain.maximalIdeal_map_quotient P
  have hmaxR_map : (IsLocalRing.maximalIdeal R).map f = IsLocalRing.maximalIdeal T := by
    rw [← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map (R := R), hmaxT]
  have hcompT : IsAdicComplete (IsLocalRing.maximalIdeal T) T :=
    MonomialCompleteDomain.isAdicComplete_quotient_prime P
  have hdimT : ringKrullDim T = d := by
    apply le_antisymm
    · exact (ringKrullDim_quotient_le P).trans (le_of_eq hdimS)
    · have : Nonempty (PrimeSpectrum.zeroLocus (P : Set S)) :=
        ⟨⟨L.head, show (P : Set S) ⊆ (L.head.asIdeal : Set S) from Set.Subset.rfl⟩⟩
      rw [ringKrullDim_quotient P, Order.krullDim_eq_iSup_length]
      let L' : LTSeries (PrimeSpectrum.zeroLocus (P : Set S)) :=
        { length := L.length
          toFun := fun i => ⟨L i, show (P : Set S) ⊆ ((L i).asIdeal : Set S) from
            L.monotone (Fin.zero_le i)⟩
          step := fun i => L.step i }
      have hle : (L'.length : ℕ∞) ≤
          ⨆ (s : LTSeries (PrimeSpectrum.zeroLocus (P : Set S))), (s.length : ℕ∞) :=
        le_iSup (fun s : LTSeries (PrimeSpectrum.zeroLocus (P : Set S)) => (s.length : ℕ∞)) L'
      exact WithBot.coe_le_coe.mpr (by simpa only [L', hL_len'] using hle)
  have hradT : (Ideal.span (Set.range (f ∘ x))).radical = IsLocalRing.maximalIdeal T := by
    have hspan : Ideal.span (Set.range (f ∘ x)) = (Ideal.span (Set.range x)).map f := by
      rw [Ideal.map_span, Set.range_comp]
    rw [hspan]
    apply le_antisymm
    · intro t ⟨n, hn⟩
      have hle : Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal R := by
        rw [← hx]; exact Ideal.le_radical
      have hle_map : (Ideal.span (Set.range x)).map f ≤ IsLocalRing.maximalIdeal T :=
        (Ideal.map_mono hle).trans (le_of_eq hmaxR_map)
      exact (IsLocalRing.maximalIdeal.isMaximal T).isPrime.mem_of_pow_mem n (hle_map hn)
    · obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
        (le_of_eq hx.symm) (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing
      intro t ht
      refine ⟨N, ?_⟩
      have hpow : (IsLocalRing.maximalIdeal T) ^ N ≤ (Ideal.span (Set.range x)).map f := by
        rw [← hmaxR_map, ← Ideal.map_pow]
        exact Ideal.map_mono hN
      exact hpow (Ideal.pow_mem_pow ht N)
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, f, hcompT, hdimT, hradT⟩
