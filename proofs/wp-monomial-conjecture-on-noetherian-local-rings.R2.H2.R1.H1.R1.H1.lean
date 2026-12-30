import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H1_R1
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Order.Zorn

/-!
# Equal-characteristic parameter normalization (Cohen structure theorem)

Proves `OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H1_R1.H1`:
for any Noetherian local ring `R` of Krull dimension `d ≥ 2` with system of parameters
`x : Fin d → R` and equal characteristic `ringChar R = ringChar (ResidueField R)`,
there exists a field `K`, a ring `B`, a finite injective `MvPowerSeries (Fin d) K`-algebra
structure on `B`, and a ring homomorphism `f : R →+* B` mapping `x i ↦ X i`.

Proof outline:
1. Pass to a full-dimensional minimal prime quotient `B := AdicCompletion (maximalIdeal R) R ⧸ P`,
   which is a complete Noetherian local domain of Krull dimension `d` with `f ∘ x` generating an
   `maximalIdeal B`-primary ideal and equal characteristic.
2. Construct a coefficient field `s : K →+* B` (`K = ResidueField B` with `residue B ∘ s = id`):
   - In characteristic `0`: Zorn maximal subfield of `B` using `HenselianRing` (from completeness).
   - In characteristic `p > 0`: Matsumura's `p`-basis construction lifting compatible sections
     `s_n : K →+* B ⧸ m^n` to `s : K →+* B` via `IsAdicComplete.liftRingHom`.
3. Lift `s` and `f ∘ x` to `Φ : MvPowerSeries (Fin d) K →+* B` via `IsAdicComplete.liftRingHom`.
4. Prove `Module.Finite` via complete Nakayama (`surjective_of_mkQ_comp_surjective`) and
   `Function.Injective Φ` via integral incomparability and `ringKrullDim_le_spanFinrank_maximalIdeal`.
-/

namespace CohenParamNorm

open IsLocalRing Polynomial
open scoped Classical

section CompleteDomain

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

private lemma isNoetherianRing_adicCompletion_maximalIdeal
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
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

private lemma ringKrullDim_adicCompletion_eq
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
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

end CompleteDomain

section CoeffFieldCharZero

private lemma exists_coeffField_charZero
    {T : Type*} [CommRing T] [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    [CharZero (ResidueField T)] :
    ∃ s : ResidueField T →+* T, (residue T).comp s = RingHom.id (ResidueField T) := by
  classical
  let IsSubfield (K : Subring T) : Prop := ∀ a ∈ K, a ≠ 0 → ∃ b ∈ K, a * b = 1
  have hQ_sub : ∃ K : Subring T, IsSubfield K := by
    have hnat_unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T) := by
      intro n hn
      by_contra hnu
      have hm : (n : T) ∈ maximalIdeal T := (mem_maximalIdeal _).mpr hnu
      have hz : residue T (n : T) = 0 := (residue_eq_zero_iff _).mpr hm
      rw [map_natCast] at hz
      exact hn (Nat.cast_eq_zero.mp hz)
    let K : Subring T :=
      { carrier := {x : T | ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ (b : T) * x = a}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          linear_combination (b₂ : T) * h₁ + (b₁ : T) * h₂
        neg_mem' := by
          rintro x ⟨a, b, hb, h⟩
          refine ⟨-a, b, hb, ?_⟩
          push_cast
          linear_combination -h
        mul_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          linear_combination (b₂ : T) * y * h₁ + (a₁ : T) * h₂ }
    refine ⟨K, ?_⟩
    rintro x ⟨a, b, hb, h⟩ hx
    have ha0 : a ≠ 0 := by
      intro ha
      rw [ha, Int.cast_zero] at h
      obtain ⟨u, hu⟩ := hnat_unit b hb
      have h0 : x = 0 := by
        have := congrArg (fun z => (u⁻¹ : Tˣ).val * z) h
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_zero] at this
        exact this
      exact hx h0
    rcases Int.natAbs_eq a with hpos | hneg
    · have ha_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
      obtain ⟨u, hu⟩ := hnat_unit a.natAbs ha_ne
      refine ⟨(b : T) * (u⁻¹ : Tˣ).val, ⟨(b : ℤ), a.natAbs, ha_ne, ?_⟩, ?_⟩
      · simp only [← hu, Int.cast_natCast]
        calc u.val * ((b : T) * (u⁻¹ : Tˣ).val)
            = (b : T) * (u.val * (u⁻¹ : Tˣ).val) := by ring
          _ = (b : T) := by rw [Units.mul_inv, mul_one]
      · have hax : (a.natAbs : T) * ((b : T) * (u⁻¹ : Tˣ).val * x) = (a.natAbs : T) * 1 := by
          have haT : (a : T) = (a.natAbs : T) := by rw [hpos]; simp
          calc (a.natAbs : T) * ((b : T) * (u⁻¹ : Tˣ).val * x)
              = (u.val * (u⁻¹ : Tˣ).val) * ((b : T) * x) := by rw [hu]; ring
            _ = 1 * (a : T) := by rw [Units.mul_inv, h]
            _ = (a.natAbs : T) * 1 := by rw [one_mul, haT, mul_one]
        have := congrArg (fun z => (u⁻¹ : Tˣ).val * z) hax
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul] at this
        rwa [mul_comm] at this
    · have ha_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
      obtain ⟨u, hu⟩ := hnat_unit a.natAbs ha_ne
      refine ⟨-(b : T) * (u⁻¹ : Tˣ).val, ⟨-(b : ℤ), a.natAbs, ha_ne, ?_⟩, ?_⟩
      · simp only [← hu, Int.cast_neg, Int.cast_natCast]
        calc u.val * (-(b : T) * (u⁻¹ : Tˣ).val)
            = -(b : T) * (u.val * (u⁻¹ : Tˣ).val) := by ring
          _ = -(b : T) := by rw [Units.mul_inv, mul_one]
      · have hax : (a.natAbs : T) * (-(b : T) * (u⁻¹ : Tˣ).val * x) = (a.natAbs : T) * 1 := by
          have haT : (a : T) = -(a.natAbs : T) := by rw [hneg]; simp
          calc (a.natAbs : T) * (-(b : T) * (u⁻¹ : Tˣ).val * x)
              = -(u.val * (u⁻¹ : Tˣ).val) * ((b : T) * x) := by rw [hu]; ring
            _ = -1 * (a : T) := by rw [Units.mul_inv, h]
            _ = (a.natAbs : T) * 1 := by rw [haT]; ring
        have := congrArg (fun z => (u⁻¹ : Tˣ).val * z) hax
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul] at this
        rwa [mul_comm] at this
  have hzorn : ∃ K : Subring T, IsSubfield K ∧ ∀ L : Subring T, IsSubfield L → K ≤ L → K = L := by
    obtain ⟨K, hK, hmax⟩ := zorn_le₀ {K : Subring T | IsSubfield K} (by
      intro c hc hchain
      rcases Set.eq_empty_or_nonempty c with rfl | ⟨K₀, hK₀⟩
      · obtain ⟨K₁, hK₁⟩ := hQ_sub
        exact ⟨K₁, hK₁, fun _ h => False.elim h⟩
      · refine ⟨⨆ K ∈ c, K, ?_, fun K hK => le_biSup (fun K : Subring T => K) hK⟩
        intro a ha ha0
        have ha_mem : ∃ K ∈ c, a ∈ K := by
          have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
          have hsup : (⨆ K ∈ c, K : Subring T).carrier = ⋃ K ∈ c, (K : Set T) := by
            have := Subring.coe_sSup_of_directedOn ⟨K₀, hK₀⟩ hdir
            simpa [sSup_eq_iSup] using this
          have : a ∈ (⨆ K ∈ c, K : Subring T).carrier := ha
          rw [hsup] at this
          simpa using this
        obtain ⟨K, hKc, haK⟩ := ha_mem
        obtain ⟨b, hbK, hab⟩ := hc hKc a haK ha0
        exact ⟨b, le_biSup (fun L : Subring T => L) hKc hbK, hab⟩)
    exact ⟨K, hK, fun L hL hKL => le_antisymm hKL (hmax hL hKL)⟩
  obtain ⟨K, hK_sf, hK_max⟩ := hzorn
  let : Field K :=
    { inv := fun a => if h : a = 0 then 0 else ⟨(hK_sf a.val a.property (Subtype.coe_ne_coe.mpr h)).choose,
        (hK_sf a.val a.property (Subtype.coe_ne_coe.mpr h)).choose_spec.1⟩
      mul_inv_cancel := fun a ha => by
        simp only [dif_neg ha]
        exact Subtype.ext (hK_sf a.val a.property (Subtype.coe_ne_coe.mpr ha)).choose_spec.2
      inv_zero := by simp
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  let resK : K →+* ResidueField T := (residue T).comp K.subtype
  have hresK_surj : Function.Surjective resK := by
    intro α
    by_contra hα
    let : Algebra K (ResidueField T) := resK.toAlgebra
    let : Algebra K T := K.subtype.toAlgebra
    have hCharK : CharZero K := by
      refine ⟨fun m n hmn => ?_⟩
      have := congrArg resK hmn
      simp only [map_natCast] at this
      exact Nat.cast_injective this
    by_cases halg : IsIntegral K α
    · let f : K[X] := minpoly K α
      have hf_monic : f.Monic := minpoly.monic halg
      have hf_irred : Irreducible f := minpoly.irreducible halg
      have hf_sep : f.Separable := hf_irred.separable
      have hf_root : Polynomial.aeval α f = 0 := minpoly.aeval K α
      have hf'_ne : Polynomial.aeval α f.derivative ≠ 0 := by
        intro h0
        have hcop : IsCoprime f f.derivative := hf_sep
        obtain ⟨u, v, huv⟩ := hcop
        have hev := congrArg (Polynomial.aeval α) huv
        simp only [map_add, map_mul, map_one, hf_root, h0, mul_zero, add_zero] at hev
        exact zero_ne_one hev
      obtain ⟨t₀, ht₀⟩ := residue_surjective α
      let fT : T[X] := f.map K.subtype
      have hfT_monic : fT.Monic := hf_monic.map K.subtype
      have hfT_eval : fT.eval t₀ ∈ maximalIdeal T := by
        rw [← residue_eq_zero_iff, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_map, ht₀]
        exact hf_root
      have hfT_deriv : IsUnit (Ideal.Quotient.mk (maximalIdeal T) (fT.derivative.eval t₀)) := by
        change IsUnit (residue T (fT.derivative.eval t₀))
        rw [isUnit_iff_ne_zero]
        have hder : fT.derivative = f.derivative.map K.subtype := Polynomial.derivative_map f K.subtype
        rw [hder, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_map, ht₀]
        exact hf'_ne
      obtain ⟨t, ht_root, ht_sub⟩ := HenselianRing.is_henselian fT hfT_monic t₀ hfT_eval hfT_deriv
      have ht_res : residue T t = α := by
        rw [← ht₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
        exact ht_sub
      let L : Subring T := (Algebra.adjoin K ({t} : Set T)).toSubring
      have hKL : K ≤ L := fun x hx => (Algebra.adjoin K ({t} : Set T)).algebraMap_mem ⟨x, hx⟩
      have ht_mem : t ∈ L := Algebra.subset_adjoin (Set.mem_singleton t)
      have hf_t : Polynomial.aeval (R := K) t f = 0 := by
        rw [Polynomial.aeval_def]
        have h1 : fT.eval t = Polynomial.eval₂ K.subtype t f := Polynomial.eval_map K.subtype t
        exact h1.symm.trans ht_root
      have hL_sf : IsSubfield L := by
        intro z hz hz0
        have hz_range : z ∈ (Polynomial.aeval (R := K) t).range := by
          rw [← Algebra.adjoin_singleton_eq_range_aeval]
          exact hz
        obtain ⟨p, hp⟩ := hz_range
        have hp' : Polynomial.aeval (R := K) t p = z := hp
        have hp_ndvd : ¬ f ∣ p := by
          rintro ⟨q, hq⟩
          apply hz0
          rw [← hp', hq, map_mul, hf_t, zero_mul]
        have hcop : IsCoprime f p := (hf_irred.coprime_iff_not_dvd).mpr hp_ndvd
        obtain ⟨u, v, huv⟩ := hcop
        have hev := congrArg (Polynomial.aeval (R := K) t) huv
        simp only [map_add, map_mul, map_one, hf_t, mul_zero, zero_add] at hev
        rw [hp'] at hev
        refine ⟨Polynomial.aeval (R := K) t v, ?_, by rw [mul_comm]; exact hev⟩
        change Polynomial.aeval (R := K) t v ∈ Algebra.adjoin K ({t} : Set T)
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨v, rfl⟩
      have hEq := hK_max L hL_sf hKL
      have htK : t ∈ K := hEq ▸ ht_mem
      exact hα ⟨⟨t, htK⟩, ht_res⟩
    · obtain ⟨t, ht⟩ := residue_surjective α
      have hpoly_unit : ∀ p : K[X], p ≠ 0 → IsUnit (Polynomial.aeval (R := K) t p) := by
        intro p hp
        by_contra hnu
        have hm : Polynomial.aeval (R := K) t p ∈ maximalIdeal T := (mem_maximalIdeal _).mpr hnu
        have hz : residue T (Polynomial.aeval (R := K) t p) = 0 := (residue_eq_zero_iff _).mpr hm
        have hαp : Polynomial.aeval (R := K) α p = 0 := by
          rw [← ht, Polynomial.aeval_def]
          change Polynomial.eval₂ ((residue T).comp K.subtype) (residue T t) p = 0
          rw [← Polynomial.hom_eval₂]
          exact hz
        have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
        let pm : K[X] := Polynomial.C p.leadingCoeff⁻¹ * p
        have hpm_monic : pm.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ hlc]
        have hpm_root : Polynomial.aeval α pm = 0 := by
          simp [pm, hαp]
        exact halg ⟨pm, hpm_monic, hpm_root⟩
      let L : Subring T :=
        { carrier := {z : T | ∃ p q : K[X], q ≠ 0 ∧ Polynomial.aeval (R := K) t q * z = Polynomial.aeval (R := K) t p}
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro z₁ z₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
            refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
            simp only [map_mul, map_add]
            linear_combination Polynomial.aeval (R := K) t q₂ * h₁ + Polynomial.aeval (R := K) t q₁ * h₂
          neg_mem' := by
            rintro z ⟨p, q, hq, h⟩
            refine ⟨-p, q, hq, ?_⟩
            simp only [map_neg]
            linear_combination -h
          mul_mem' := by
            rintro z₁ z₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
            refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
            simp only [map_mul]
            linear_combination Polynomial.aeval (R := K) t q₂ * z₂ * h₁ + Polynomial.aeval (R := K) t p₁ * h₂ }
      have hKL : K ≤ L := fun x hx =>
        ⟨Polynomial.C ⟨x, hx⟩, 1, one_ne_zero, by simp [Polynomial.aeval_C]; rfl⟩
      have ht_mem : t ∈ L := ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
      have hL_sf : IsSubfield L := by
        rintro z ⟨p, q, hq, h⟩ hz0
        have hp0 : p ≠ 0 := by
          intro hp
          rw [hp, map_zero] at h
          obtain ⟨u, hu⟩ := hpoly_unit q hq
          have h0 : z = 0 := by
            have := congrArg (fun w => (u⁻¹ : Tˣ).val * w) h
            simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_zero] at this
            exact this
          exact hz0 h0
        obtain ⟨u, hu⟩ := hpoly_unit p hp0
        refine ⟨Polynomial.aeval t q * (u⁻¹ : Tˣ).val, ⟨q, p, hp0, ?_⟩, ?_⟩
        · calc Polynomial.aeval t p * (Polynomial.aeval t q * (u⁻¹ : Tˣ).val)
              = Polynomial.aeval t q * (u.val * (u⁻¹ : Tˣ).val) := by rw [hu]; ring
            _ = Polynomial.aeval t q := by rw [Units.mul_inv, mul_one]
        · have hmul : Polynomial.aeval t p * (Polynomial.aeval t q * (u⁻¹ : Tˣ).val * z) =
              Polynomial.aeval t p * 1 := by
            calc Polynomial.aeval t p * (Polynomial.aeval t q * (u⁻¹ : Tˣ).val * z)
                = (u.val * (u⁻¹ : Tˣ).val) * (Polynomial.aeval t q * z) := by rw [hu]; ring
              _ = 1 * Polynomial.aeval t p := by rw [Units.mul_inv, h]
              _ = Polynomial.aeval t p * 1 := by ring
          have := congrArg (fun w => (u⁻¹ : Tˣ).val * w) hmul
          simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul] at this
          rwa [mul_comm] at this
      have hEq := hK_max L hL_sf hKL
      have htK : t ∈ K := hEq ▸ ht_mem
      exact hα ⟨⟨t, htK⟩, ht⟩
  let e : K ≃+* ResidueField T := RingEquiv.ofBijective resK ⟨resK.injective, hresK_surj⟩
  refine ⟨K.subtype.comp e.symm.toRingHom, ?_⟩
  ext x
  exact e.apply_symm_apply x

end CoeffFieldCharZero

section CoeffFieldCharP

private lemma sum_pow_char {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {ι : Type*} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

private lemma exists_pBasis {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ B : Set k,
      (∀ (F : Finset k), (F : Set k) ⊆ B →
        ∀ (c : (F → Fin p) → k),
          (∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b.val : k) ^ (e b).val) = 0 →
          ∀ e, c e = 0) ∧
      (∀ x : k, ∃ (F : Finset k), (F : Set k) ⊆ B ∧
        ∃ (c : (F → Fin p) → k),
          x = ∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b.val : k) ^ (e b).val) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let PIndep (S : Set k) : Prop :=
    ∀ (F : Finset k), (F : Set k) ⊆ S →
      ∀ (c : (F → Fin p) → k),
        (∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b.val : k) ^ (e b).val) = 0 →
        ∀ e, c e = 0
  have hzorn : ∃ B : Set k, PIndep B ∧ ∀ S : Set k, PIndep S → B ⊆ S → B = S := by
    obtain ⟨B, hB, hmax⟩ := zorn_subset {S : Set k | PIndep S} (by
      intro c hc hchain
      refine ⟨⋃ S ∈ c, S, ?_, fun S hS => Set.subset_biUnion_of_mem (u := id) hS⟩
      intro F hF c0 hc0
      have hFin_in : ∀ F' : Finset k, (F' : Set k) ⊆ ⋃ S ∈ c, S →
          F' = ∅ ∨ ∃ S ∈ c, (F' : Set k) ⊆ S := by
        intro F'
        induction F' using Finset.induction_on with
        | empty => intro _; exact Or.inl rfl
        | insert a s ha ih =>
          intro hsub
          have ha_mem : ∃ S ∈ c, a ∈ S := by
            have := hsub (Finset.mem_insert_self a s)
            simpa using this
          obtain ⟨Sa, hSac, haSa⟩ := ha_mem
          rcases ih (Set.Subset.trans (by simp) hsub) with rfl | ⟨Ss, hSsc, hsSs⟩
          · right; refine ⟨Sa, hSac, ?_⟩; simpa using haSa
          · right
            rcases hchain.total hSac hSsc with hle | hle
            · exact ⟨Ss, hSsc, by rw [Finset.coe_insert]; exact Set.insert_subset (hle haSa) hsSs⟩
            · exact ⟨Sa, hSac, by rw [Finset.coe_insert]; exact Set.insert_subset haSa (Set.Subset.trans hsSs hle)⟩
      rcases hFin_in F hF with rfl | ⟨S, hSc, hFS⟩
      · intro e
        have huniq' : ∀ e' : (∅ : Finset k) → Fin p, e' = e := fun e' =>
          funext fun b => (Finset.notMem_empty b.1 b.2).elim
        rw [Finset.sum_eq_single e (fun e' _ hne => (hne (huniq' e')).elim)
          (fun h => (h (Finset.mem_univ e)).elim)] at hc0
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hc0
        exact eq_zero_of_pow_eq_zero hc0
      · exact hc hSc F hFS c0 hc0)
    exact ⟨B, hB, fun S hS hBS => Set.Subset.antisymm hBS (hmax hS hBS)⟩
  obtain ⟨B, hB_indep, hB_max⟩ := hzorn
  refine ⟨B, hB_indep, ?_⟩
  intro x
  by_cases hxB : x ∈ B
  · refine ⟨{x}, by simpa using hxB,
      fun e => if (e ⟨x, Finset.mem_singleton_self x⟩).val = 1 then 1 else 0, ?_⟩
    have h1lt : 1 < p := (Fact.out : p.Prime).one_lt
    let e₁ : ({x} : Finset k) → Fin p := fun _ => ⟨1, h1lt⟩
    rw [Finset.sum_eq_single e₁]
    · simp [e₁]
    · intro e _ hne
      have hne1 : (e ⟨x, Finset.mem_singleton_self x⟩).val ≠ 1 := by
        intro h1
        apply hne
        ext ⟨y, hy⟩
        have hyx : y = x := Finset.mem_singleton.mp hy
        subst hyx
        exact h1
      simp [hne1, zero_pow (ne_of_gt hp_pos)]
    · intro h; exact (h (Finset.mem_univ e₁)).elim
  · have hnot : ¬ PIndep (insert x B) := fun hind =>
      hxB (by have := hB_max (insert x B) hind (Set.subset_insert x B); rw [this]; exact Set.mem_insert x B)
    simp only [PIndep, not_forall] at hnot
    obtain ⟨F', hF'_sub, c', hc'_sum, e₀, he₀_ne⟩ := hnot
    let F : Finset k := F'.erase x
    have hF_sub : (F : Set k) ⊆ B := by
      intro y hy
      have hy' := Finset.mem_erase.mp hy
      rcases hF'_sub hy'.2 with rfl | hyB
      · exact (hy'.1 rfl).elim
      · exact hyB
    have hxF' : x ∈ F' := by
      by_contra hnx
      have hF'_B : (F' : Set k) ⊆ B := by
        intro y hy
        rcases hF'_sub hy with rfl | hyB
        · exact (hnx hy).elim
        · exact hyB
      exact he₀_ne (hB_indep F' hF'_B c' hc'_sum e₀)
    let Lcarrier : Set k :=
      {z : k | ∃ c : (F → Fin p) → k, z = ∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b.val : k) ^ (e b).val}
    have hL_add : ∀ a b, a ∈ Lcarrier → b ∈ Lcarrier → a + b ∈ Lcarrier := by
      rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨fun e => c₁ e + c₂ e, ?_⟩
      simp only [add_pow_char, add_mul, Finset.sum_add_distrib]
    have hL_neg : ∀ a, a ∈ Lcarrier → -a ∈ Lcarrier := by
      rintro _ ⟨c₁, rfl⟩
      refine ⟨fun e => -c₁ e, ?_⟩
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hnp : (-c₁ e) ^ p = -(c₁ e ^ p) := by
        rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with rfl | hodd
        · rw [neg_sq]
          have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
          have hadd : c₁ e ^ 2 + c₁ e ^ 2 = 0 := by rw [← two_mul, h2, zero_mul]
          exact eq_neg_of_add_eq_zero_left hadd
        · exact (Nat.odd_iff.mpr hodd).neg_pow (c₁ e)
      rw [hnp, neg_mul]
    have hL_pow_p (z : k) : z ^ p ∈ Lcarrier := by
      refine ⟨fun e => if e = fun _ => ⟨0, hp_pos⟩ then z else 0, ?_⟩
      rw [Finset.sum_eq_single (fun _ : F => (⟨0, hp_pos⟩ : Fin p))]
      · simp
      · intro e _ hne; dsimp only; rw [if_neg hne, zero_pow (ne_of_gt hp_pos), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hL_mon_mul (e₁ e₂ : F → Fin p) :
        (∏ b : F, (b.val : k) ^ (e₁ b).val) * (∏ b : F, (b.val : k) ^ (e₂ b).val) ∈ Lcarrier := by
      let q (b : F) : ℕ := ((e₁ b).val + (e₂ b).val) / p
      let r (b : F) : Fin p := ⟨((e₁ b).val + (e₂ b).val) % p, Nat.mod_lt _ hp_pos⟩
      refine ⟨fun e => if e = r then ∏ b : F, (b.val : k) ^ (q b) else 0, ?_⟩
      rw [Finset.sum_eq_single r]
      · dsimp only
        rw [if_pos rfl, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [← pow_add, ← pow_mul, ← pow_add]
        congr 1
        have := (Nat.div_add_mod ((e₁ b).val + (e₂ b).val) p).symm
        dsimp only [q, r]
        linarith
      · intro e _ hne; dsimp only; rw [if_neg hne, zero_pow (ne_of_gt hp_pos), zero_mul]
      · intro h; exact (h (Finset.mem_univ r)).elim
    have hL_smul_pow (z : k) {a : k} (ha : a ∈ Lcarrier) : z ^ p * a ∈ Lcarrier := by
      rcases ha with ⟨c, rfl⟩
      refine ⟨fun e => z * c e, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_pow, mul_assoc]
    have hL_mul : ∀ a b, a ∈ Lcarrier → b ∈ Lcarrier → a * b ∈ Lcarrier := by
      rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      rw [Finset.sum_mul]
      have hsum_mem : ∀ (s : Finset (F → Fin p)) (g : (F → Fin p) → k),
          (∀ e ∈ s, g e ∈ Lcarrier) → (∑ e ∈ s, g e) ∈ Lcarrier := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp [zero_pow (ne_of_gt hp_pos)]⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact hL_add _ _ (hg a (Finset.mem_insert_self a s))
            (ih fun e he => hg e (Finset.mem_insert_of_mem he))
      refine hsum_mem _ _ fun e₁ _ => ?_
      rw [Finset.mul_sum]
      refine hsum_mem _ _ fun e₂ _ => ?_
      have heq : (c₁ e₁ ^ p * ∏ b : F, b.val ^ (e₁ b).val) *
          (c₂ e₂ ^ p * ∏ b : F, b.val ^ (e₂ b).val) =
          (c₁ e₁ * c₂ e₂) ^ p *
            ((∏ b : F, b.val ^ (e₁ b).val) * (∏ b : F, b.val ^ (e₂ b).val)) := by
        rw [mul_pow]; ring
      rw [heq]
      exact hL_smul_pow _ (hL_mon_mul e₁ e₂)
    let L : Subring k :=
      { carrier := Lcarrier
        zero_mem' := ⟨0, by simp [zero_pow (ne_of_gt hp_pos)]⟩
        one_mem' := by simpa [one_pow] using hL_pow_p 1
        add_mem' := hL_add _ _
        neg_mem' := hL_neg _
        mul_mem' := hL_mul _ _ }
    have hL_inv : ∀ z ∈ L, z ≠ 0 → z⁻¹ ∈ L := by
      intro z hz hz0
      have hzp : (z⁻¹) ^ p ∈ L := hL_pow_p z⁻¹
      have hzpm1 : z ^ (p - 1) ∈ L := L.pow_mem hz (p - 1)
      have heq : z⁻¹ = (z⁻¹) ^ p * z ^ (p - 1) := by
        rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero p hz0)]
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
        calc z⁻¹ * z ^ p = z⁻¹ * (z * z ^ (p - 1)) := by
              rw [← pow_succ', hp1]
          _ = z ^ (p - 1) := by rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
      rw [heq]
      exact L.mul_mem hzp hzpm1
    let K : Subfield k :=
      { toSubring := L
        inv_mem' := fun z hz => if hz0 : z = 0 then by simp [hz0] else hL_inv z hz hz0 }
    have hcoeff (j : Fin p) : (∑ e : F → Fin p,
        (c' (fun b : F' => if h : b.val = x then j else e ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩)) ^ p *
          ∏ b : F, (b.val : k) ^ (e b).val) ∈ K :=
      ⟨fun e => c' (fun b : F' => if h : b.val = x then j else e ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩), rfl⟩
    let P : K[X] := ∑ j : Fin p, Polynomial.monomial j.val
      ⟨∑ e : F → Fin p,
        (c' (fun b : F' => if h : b.val = x then j else e ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩)) ^ p *
          ∏ b : F, (b.val : k) ^ (e b).val, hcoeff j⟩
    have hP_eval : Polynomial.eval₂ K.subtype x P = 0 := by
      simp only [P, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
      let hbij : (F' → Fin p) ≃ (Fin p × (F → Fin p)) :=
        { toFun := fun e' => (e' ⟨x, hxF'⟩, fun b => e' ⟨b.val, Finset.mem_of_mem_erase b.property⟩)
          invFun := fun ⟨j, e⟩ b => if h : b.val = x then j else e ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩
          left_inv := fun e' => by
            funext b
            by_cases h : b.val = x
            · simp only [dif_pos h]
              congr 1; exact Subtype.ext h.symm
            · simp only [dif_neg h]
          right_inv := fun ⟨j, e⟩ => by
            ext
            · simp
            · rename_i b
              have hbx : b.val ≠ x := (Finset.mem_erase.mp b.property).1
              simp [hbx] }
      rw [← hc'_sum]
      symm
      rw [← hbij.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Subfield.coe_subtype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_assoc]
      congr 1
      have hprod : (∏ b : F', (b.val : k) ^ ((hbij.symm (j, e)) b).val) =
          (∏ b : F, (b.val : k) ^ (e b).val) * x ^ j.val := by
        have hmem : (⟨x, hxF'⟩ : F') ∈ (Finset.univ : Finset F') := Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ hmem, mul_comm]
        congr 1
        · refine Finset.prod_bij (fun b hb => ⟨b.val, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.property⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ _ a₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun b _ => ⟨⟨b.val, Finset.mem_of_mem_erase b.property⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp b.property).1
                (congrArg Subtype.val h), Finset.mem_univ _⟩, by ext; rfl⟩)
            (fun b hb => by
              have hne : b.val ≠ x := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
              simp [hbij, hne])
        · simp [hbij]
      exact hprod
    have hP_ne : P ≠ 0 := by
      intro hP0
      let j₀ : Fin p := e₀ ⟨x, hxF'⟩
      have hcj : P.coeff j₀.val = 0 := by rw [hP0, Polynomial.coeff_zero]
      have hP_coeff : P.coeff j₀.val =
          ⟨∑ e : F → Fin p,
            (c' (fun b : F' => if h : b.val = x then j₀ else e ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩)) ^ p *
              ∏ b : F, (b.val : k) ^ (e b).val, hcoeff j₀⟩ := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne
          have : j.val ≠ j₀.val := fun h => hne (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hP_coeff] at hcj
      have hval : (∑ e : F → Fin p,
          (c' (fun b : F' => if h : b.val = x then j₀ else e ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩)) ^ p *
            ∏ b : F, (b.val : k) ^ (e b).val) = 0 := congrArg Subtype.val hcj
      have hall0 := hB_indep F hF_sub _ hval
      let e_rest : F → Fin p := fun b => e₀ ⟨b.val, Finset.mem_of_mem_erase b.property⟩
      have h0 := hall0 e_rest
      have heq : (fun b : F' => if h : b.val = x then j₀ else e_rest ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩) = e₀ := by
        funext b
        by_cases h : b.val = x
        · simp only [dif_pos h, j₀]
          congr 1; exact Subtype.ext h.symm
        · simp only [dif_neg h, e_rest]
      rw [heq] at h0
      exact he₀_ne h0
    have hP_deg : P.natDegree < p := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      have hsup : ∀ s : Finset (Fin p),
          (s.sup fun j => (Polynomial.monomial j.val (⟨∑ e : F → Fin p,
            (c' (fun b : F' => if h : b.val = x then j else e ⟨b.val, Finset.mem_erase.mpr ⟨h, b.property⟩⟩)) ^ p *
              ∏ b : F, (b.val : k) ^ (e b).val, hcoeff j⟩ : K)).natDegree) < p := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hp_pos
        | insert a s ha ih =>
          rw [Finset.sup_insert]
          exact max_lt (lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) a.isLt) ih
      exact hsup Finset.univ
    have hx_int : IsIntegral K x := by
      have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      refine ⟨Polynomial.C P.leadingCoeff⁻¹ * P, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc]
      · change Polynomial.eval₂ K.subtype x (Polynomial.C P.leadingCoeff⁻¹ * P) = 0
        rw [Polynomial.eval₂_mul, hP_eval, mul_zero]
    let g : K[X] := minpoly K x
    have hg_monic : g.Monic := minpoly.monic hx_int
    have hg_dvd_P : g ∣ P := minpoly.dvd K x (by exact hP_eval)
    have hg_deg_lt : g.natDegree < p :=
      lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hg_dvd_P hP_ne) hP_deg
    have hg_deg_pos : 0 < g.natDegree := minpoly.natDegree_pos hx_int
    have hg_dvd_Xp : g ∣ Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hL_pow_p x⟩ : K) := by
      refine minpoly.dvd K x ?_
      change Polynomial.eval₂ K.subtype x (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hL_pow_p x⟩ : K)) = 0
      simp
    have hg_map_dvd : g.map K.subtype ∣ (Polynomial.X - Polynomial.C x) ^ p := by
      have h1 := Polynomial.map_dvd K.subtype hg_dvd_Xp
      have h2 : (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hL_pow_p x⟩ : K)).map K.subtype =
          (Polynomial.X - Polynomial.C x) ^ p := by
        rw [sub_pow_char]
        simp
      rwa [h2] at h1
    have hlin_irred : Irreducible (Polynomial.X - Polynomial.C x : k[X]) :=
      Polynomial.irreducible_X_sub_C x
    obtain ⟨r, hr_le, hassoc⟩ := (dvd_prime_pow hlin_irred.prime p).mp hg_map_dvd
    have hg_map_monic : (g.map K.subtype).Monic := hg_monic.map K.subtype
    have hpow_monic : ((Polynomial.X - Polynomial.C x) ^ r).Monic :=
      (Polynomial.monic_X_sub_C x).pow r
    have hg_eq : g.map K.subtype = (Polynomial.X - Polynomial.C x) ^ r := by
      obtain ⟨u, hu⟩ := hassoc
      obtain ⟨c, _, hce⟩ := Polynomial.isUnit_iff.mp u.isUnit
      have hlc : c = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hu
        rw [Polynomial.leadingCoeff_mul, ← hce, Polynomial.leadingCoeff_C,
          hpow_monic.leadingCoeff, hg_map_monic.leadingCoeff, one_mul] at h1
        exact h1
      rw [← hu, ← hce, hlc, map_one, mul_one]
    have hr_eq : r = g.natDegree := by
      have h1 := congrArg Polynomial.natDegree hg_eq
      rw [Polynomial.natDegree_map_eq_of_injective K.subtype.injective,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
      exact h1.symm
    have hcoeff_rm1 : (g.map K.subtype).coeff (r - 1) = -(r : k) * x := by
      rw [hg_eq, sub_eq_add_neg, add_pow]
      simp only [Polynomial.finsetSum_coeff]
      have hrm1_le : r - 1 < r + 1 := by omega
      rw [Finset.sum_eq_single (r - 1)]
      · have hr1 : r - (r - 1) = 1 := by omega
        rw [hr1, pow_one, mul_comm (Polynomial.X ^ (r - 1)), Polynomial.coeff_mul_natCast,
          ← Polynomial.C_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        have hch : r.choose (r - 1) = r := by
          rw [← Nat.choose_symm (by omega : r - 1 ≤ r), hr1, Nat.choose_one_right]
        rw [hch]
        ring
      · intro j hj hne
        rw [Polynomial.coeff_mul_natCast, mul_comm (Polynomial.X ^ j), ← Polynomial.C_neg,
          ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (Ne.symm hne), mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_range.mpr hrm1_le)).elim
    have hrx_mem : -(r : k) * x ∈ K := by
      rw [← hcoeff_rm1, Polynomial.coeff_map]
      exact (g.coeff (r - 1)).property
    have hr_ne : (r : k) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff k p] at h0
      have hle : p ≤ r := Nat.le_of_dvd (by omega) h0
      omega
    have hxK : x ∈ K := by
      have h1 : -(r : k) ∈ K := K.neg_mem (natCast_mem K r)
      have hinv : (-(r : k))⁻¹ ∈ K := K.inv_mem h1
      have hmul := K.mul_mem hinv hrx_mem
      rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hr_ne), one_mul] at hmul
      exact hmul
    obtain ⟨c, hc⟩ := hxK
    exact ⟨F, hF_sub, c, hc⟩

private lemma pBasis_pow_indep_and_span {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {B : Set k}
    (hind : ∀ (F : Finset k), (F : Set k) ⊆ B →
      ∀ (c : (F → Fin p) → k),
        (∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b.val : k) ^ (e b).val) = 0 → ∀ e, c e = 0)
    (hspan : ∀ x : k, ∃ (F : Finset k), (F : Set k) ⊆ B ∧
      ∃ (c : (F → Fin p) → k),
        x = ∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b.val : k) ^ (e b).val) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ (F : Finset k), (F : Set k) ⊆ B →
        ∀ (c : (F → Fin (p ^ n)) → k),
          (∑ e : F → Fin (p ^ n), (c e) ^ (p ^ n) * ∏ b : F, (b.val : k) ^ (e b).val) = 0 →
          ∀ e, c e = 0) ∧
      (∀ x : k, ∃ (F : Finset k), (F : Set k) ⊆ B ∧
        ∃ (c : (F → Fin (p ^ n)) → k),
          x = ∑ e : F → Fin (p ^ n), (c e) ^ (p ^ n) * ∏ b : F, (b.val : k) ^ (e b).val) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · let e1 : Fin (p ^ (0 + 1)) ≃ Fin p := finCongr (by simp)
      constructor
      · intro F hF c hc e
        have hc' : (∑ e' : F → Fin p, (c (fun b => e1.symm (e' b))) ^ p *
            ∏ b : F, (b.val : k) ^ (e' b).val) = 0 := by
          rw [← hc]
          refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl F) e1.symm)
            (fun _ => by simp) (fun e' _ => ?_)
          change (c (fun b => e1.symm (e' b))) ^ p *
              ∏ b : F, (b.val : k) ^ (e' b).val =
            (c (fun b => e1.symm (e' b))) ^ (p ^ (0 + 1)) *
              ∏ b : F, (b.val : k) ^ (e1.symm (e' b)).val
          refine congrArg₂ (· * ·) (congrArg _ (by simp)) ?_
          refine Finset.prod_congr rfl fun b _ => ?_
          simp [e1]
        have h0 := hind F hF (fun e' => c (fun b => e1.symm (e' b))) hc' (fun b => e1 (e b))
        simpa using h0
      · intro x
        obtain ⟨F, hF, c, hx⟩ := hspan x
        refine ⟨F, hF, fun e => c (fun b => e1 (e b)), ?_⟩
        rw [hx]
        refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl F) e1.symm)
          (fun _ => by simp) (fun e' _ => ?_)
        change (c e') ^ p * ∏ b : F, (b.val : k) ^ (e' b).val =
          (c (fun b => e1 (e1.symm (e' b)))) ^ (p ^ (0 + 1)) *
            ∏ b : F, (b.val : k) ^ (e1.symm (e' b)).val
        refine congrArg₂ (· * ·)
          (congrArg₂ (· ^ ·) (congrArg c (funext fun b => (e1.apply_symm_apply (e' b)).symm))
            (by simp)) ?_
        refine Finset.prod_congr rfl fun b _ => ?_
        simp [e1]
    · obtain ⟨ih_ind, ih_span⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hpn_pos : 0 < p ^ (m + 1) := pow_pos hp_pos _
      let splitEquiv (F : Finset k) :
          (F → Fin (p ^ (m + 2))) ≃ ((F → Fin p) × (F → Fin (p ^ (m + 1)))) :=
        { toFun := fun e =>
            (fun b => ⟨(e b).val % p, Nat.mod_lt _ hp_pos⟩,
             fun b => ⟨(e b).val / p, Nat.div_lt_of_lt_mul
               (lt_of_lt_of_eq (e b).isLt (pow_succ' p (m + 1)))⟩)
          invFun := fun ⟨r, q⟩ b =>
            ⟨(r b).val + p * (q b).val, by
              have hr := (r b).isLt
              have hq := (q b).isLt
              have hpow : p ^ (m + 2) = p * p ^ (m + 1) := pow_succ' p (m + 1)
              nlinarith⟩
          left_inv := fun e => by
            funext b; apply Fin.ext
            have := Nat.mod_add_div (e b).val p
            linarith
          right_inv := fun ⟨r, q⟩ => by
            ext b
            · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (r b).isLt]
            · simp [Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt (r b).isLt] }
      constructor
      · intro F hF c hc e
        rw [← (splitEquiv F).symm.sum_comp, Fintype.sum_prod_type] at hc
        have hrew : (∑ r : F → Fin p,
            (∑ q : F → Fin (p ^ (m + 1)),
              (c ((splitEquiv F).symm (r, q))) ^ (p ^ (m + 1)) *
                ∏ b : F, (b.val : k) ^ (q b).val) ^ p *
              ∏ b : F, (b.val : k) ^ (r b).val) = 0 := by
          rw [← hc]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sum_pow_char p, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [mul_pow, ← pow_mul, ← pow_succ, ← Finset.prod_pow, mul_assoc,
            ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun b _ => ?_
          rw [← pow_mul, ← pow_add, add_comm]
          simp [splitEquiv, mul_comm]
        have hr0 := hind F hF _ hrew (splitEquiv F e).1
        have hq0 := ih_ind F hF _ hr0 (splitEquiv F e).2
        simpa using hq0
      · intro x
        obtain ⟨F₀, hF₀, c₀, hx₀⟩ := hspan x
        choose Fq hFq cq hcq using fun r : F₀ → Fin p => ih_span (c₀ r)
        let F : Finset k := F₀ ∪ Finset.univ.biUnion Fq
        have hF_sub : (F : Set k) ⊆ B := by
          intro y hy
          rw [Finset.mem_coe, Finset.mem_union] at hy
          rcases hy with h0 | h1
          · exact hF₀ h0
          · rw [Finset.mem_biUnion] at h1
            obtain ⟨r, _, hr⟩ := h1
            exact hFq r hr
        have hF₀_le : F₀ ⊆ F := Finset.subset_union_left
        have hFq_le (r : F₀ → Fin p) : Fq r ⊆ F :=
          Finset.Subset.trans (Finset.subset_biUnion_of_mem Fq (Finset.mem_univ r))
            Finset.subset_union_right
        let pad {G : Finset k} (hGF : G ⊆ F) (M : ℕ) (hM : 0 < M) (g : G → Fin M) : F → Fin M :=
          fun b => if h : b.val ∈ G then g ⟨b.val, h⟩ else ⟨0, hM⟩
        have hprod_pad {G : Finset k} (hGF : G ⊆ F) (M : ℕ) (hM : 0 < M) (g : G → Fin M) :
            (∏ b : F, (b.val : k) ^ (pad hGF M hM g b).val) =
              ∏ b : G, (b.val : k) ^ (g b).val := by
          let emb : G ↪ F :=
            ⟨fun b => ⟨b.val, hGF b.property⟩,
              fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
          rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.prod_map]
            refine Finset.prod_congr rfl fun b _ => ?_
            change (b.val : k) ^ (if h : b.val ∈ G then g ⟨b.val, h⟩ else ⟨0, hM⟩).val = _
            simp [b.property]
          · intro b _ hb
            have hnb : b.val ∉ G := by
              intro hm; apply hb
              exact Finset.mem_map.mpr ⟨⟨b.val, hm⟩, Finset.mem_univ _, rfl⟩
            simp [pad, hnb]
        let C (r : F → Fin p) (q : F → Fin (p ^ (m + 1))) : k :=
          if hr : ∀ b : F, b.val ∉ F₀ → (r b).val = 0 then
            let r₀ : F₀ → Fin p := fun b => r ⟨b.val, hF₀_le b.property⟩
            if hq : ∀ b : F, b.val ∉ Fq r₀ → (q b).val = 0 then
              cq r₀ (fun b => q ⟨b.val, hFq_le r₀ b.property⟩)
            else 0
          else 0
        refine ⟨F, hF_sub, fun e => C (splitEquiv F e).1 (splitEquiv F e).2, ?_⟩
        rw [← (splitEquiv F).symm.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        have hrew : (∑ r : F → Fin p, ∑ q : F → Fin (p ^ (m + 1)),
            (C r q) ^ (p ^ (m + 2)) *
              ∏ b : F, (b.val : k) ^ (((splitEquiv F).symm (r, q)) b).val) =
            ∑ r : F → Fin p,
              (∑ q : F → Fin (p ^ (m + 1)),
                (C r q) ^ (p ^ (m + 1)) * ∏ b : F, (b.val : k) ^ (q b).val) ^ p *
                ∏ b : F, (b.val : k) ^ (r b).val := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sum_pow_char p, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [mul_pow, ← pow_mul, ← pow_succ, ← Finset.prod_pow, mul_assoc,
            ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun b _ => ?_
          rw [← pow_mul, ← pow_add]
          congr 1
          change (r b).val + p * (q b).val = (q b).val * p + (r b).val
          ring
        rw [hrew]
        have hinner (r₀ : F₀ → Fin p) :
            (∑ q : F → Fin (p ^ (m + 1)),
              (C (pad hF₀_le p hp_pos r₀) q) ^ (p ^ (m + 1)) *
                ∏ b : F, (b.val : k) ^ (q b).val) = c₀ r₀ := by
          have hr_ok : ∀ b : F, b.val ∉ F₀ → (pad hF₀_le p hp_pos r₀ b).val = 0 := fun b hb => by
            simp [pad, hb]
          have hr_res : (fun b : F₀ => pad hF₀_le p hp_pos r₀ ⟨b.val, hF₀_le b.property⟩) = r₀ := by
            funext b; simp [pad, b.property]
          let S_q : Finset (F → Fin (p ^ (m + 1))) :=
            Finset.univ.image (pad (hFq_le r₀) (p ^ (m + 1)) hpn_pos)
          rw [← Finset.sum_subset (Finset.subset_univ S_q)]
          · dsimp only [S_q]
            rw [Finset.sum_image]
            · rw [hcq r₀]
              refine Finset.sum_congr rfl fun q₀ _ => ?_
              have hq_ok : ∀ b : F, b.val ∉ Fq r₀ → (pad (hFq_le r₀) (p ^ (m + 1)) hpn_pos q₀ b).val = 0 :=
                fun b hb => by simp [pad, hb]
              have hq_res : (fun b : Fq r₀ =>
                  pad (hFq_le r₀) (p ^ (m + 1)) hpn_pos q₀ ⟨b.val, hFq_le r₀ b.property⟩) = q₀ := by
                funext b; simp [pad, b.property]
              have hCeq : C (pad hF₀_le p hp_pos r₀) (pad (hFq_le r₀) (p ^ (m + 1)) hpn_pos q₀) =
                  cq r₀ q₀ := by
                dsimp only [C]
                rw [dif_pos hr_ok]
                have hstep : ∀ (r' : F₀ → Fin p), r' = r₀ →
                    (if hq : ∀ b : F, b.val ∉ Fq r' →
                        (pad (hFq_le r₀) (p ^ (m + 1)) hpn_pos q₀ b).val = 0 then
                      cq r' (fun b => pad (hFq_le r₀) (p ^ (m + 1)) hpn_pos q₀
                        ⟨b.val, hFq_le r' b.property⟩)
                    else 0) = cq r₀ q₀ := by
                  rintro _ rfl
                  rw [dif_pos hq_ok, hq_res]
                exact hstep _ hr_res
              rw [hCeq, hprod_pad (hFq_le r₀)]
            · intro q₁ _ q₂ _ h
              funext b
              have := congrFun h ⟨b.val, hFq_le r₀ b.property⟩
              simpa [pad, b.property] using this
          · intro q _ hq_not
            have hnq : ¬ ∀ b : F, b.val ∉ Fq r₀ → (q b).val = 0 := by
              intro hall
              apply hq_not
              rw [Finset.mem_image]
              refine ⟨fun b => q ⟨b.val, hFq_le r₀ b.property⟩, Finset.mem_univ _, ?_⟩
              funext b
              by_cases hb : b.val ∈ Fq r₀
              · simp [pad, hb]
              · apply Fin.ext
                simp [pad, hb, hall b hb]
            have hC0 : C (pad hF₀_le p hp_pos r₀) q = 0 := by
              dsimp only [C]
              rw [dif_pos hr_ok]
              have hstep : ∀ (r' : F₀ → Fin p), r' = r₀ →
                  (if hq : ∀ b : F, b.val ∉ Fq r' → (q b).val = 0 then
                    cq r' (fun b => q ⟨b.val, hFq_le r' b.property⟩)
                  else 0) = 0 := by
                rintro _ rfl
                exact dif_neg hnq
              exact hstep _ hr_res
            rw [hC0, zero_pow (ne_of_gt hpn_pos), zero_mul]
        let S_r : Finset (F → Fin p) := Finset.univ.image (pad hF₀_le p hp_pos)
        rw [← Finset.sum_subset (Finset.subset_univ S_r)]
        · dsimp only [S_r]
          rw [Finset.sum_image]
          · rw [hx₀]
            refine Finset.sum_congr rfl fun r₀ _ => ?_
            rw [hinner r₀, hprod_pad hF₀_le]
          · intro r₁ _ r₂ _ h
            funext b
            have := congrFun h ⟨b.val, hF₀_le b.property⟩
            simpa [pad, b.property] using this
        · intro r _ hr_not
          have hnr : ¬ ∀ b : F, b.val ∉ F₀ → (r b).val = 0 := by
            intro hall
            apply hr_not
            rw [Finset.mem_image]
            refine ⟨fun b => r ⟨b.val, hF₀_le b.property⟩, Finset.mem_univ _, ?_⟩
            funext b
            by_cases hb : b.val ∈ F₀
            · simp [pad, hb]
            · apply Fin.ext
              simp [pad, hb, hall b hb]
          have hsum0 : (∑ q : F → Fin (p ^ (m + 1)),
              (C r q) ^ (p ^ (m + 1)) * ∏ b : F, (b.val : k) ^ (q b).val) = 0 := by
            refine Finset.sum_eq_zero fun q _ => ?_
            have hC0 : C r q = 0 := by simp only [C, dif_neg hnr]
            rw [hC0, zero_pow (ne_of_gt hpn_pos), zero_mul]
          rw [hsum0, zero_pow (ne_of_gt hp_pos), zero_mul]

private lemma exists_coeffField_charP
    {T : Type*} [CommRing T] [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    (p : ℕ) [Fact p.Prime] [CharP T p] :
    ∃ s : ResidueField T →+* T, (residue T).comp s = RingHom.id (ResidueField T) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_two : 2 ≤ p := hp_prime.two_le
  set k := ResidueField T
  set m := maximalIdeal T
  have : CharP k p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h0
      have hm : (n : T) ∈ m := (residue_eq_zero_iff _).mp (by simpa [k] using h0)
      by_contra hndvd
      have hcop : Nat.Coprime n p := (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
      have hunit : IsUnit (n : T) := by
        have hbez : (1 : ℤ) = (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p := by
          have := Nat.gcd_eq_gcd_ab n p
          rwa [hcop.gcd_eq_one, Nat.cast_one] at this
        have hcast := congrArg (Int.cast (R := T)) hbez
        simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          CharP.cast_eq_zero T p, zero_mul, add_zero] at hcast
        exact isUnit_iff_exists_inv.mpr ⟨(Nat.gcdA n p : T), hcast.symm⟩
      exact (mem_maximalIdeal _).mp hm hunit
    · intro hdvd
      obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.cast_mul, ← map_natCast (residue T), CharP.cast_eq_zero T p, map_zero, zero_mul]
  obtain ⟨B, hB_ind, hB_span⟩ := exists_pBasis (k := k) p
  have hB_pow := pBasis_pow_indep_and_span p hB_ind hB_span
  let liftB : B → T := fun b => (residue_surjective b.val).choose
  have hliftB (b : B) : residue T (liftB b) = b.val := (residue_surjective b.val).choose_spec
  have hle_pow (n : ℕ) : n ≤ p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc n + 1 ≤ p ^ n + p ^ n := by
            have : 1 ≤ p ^ n := Nat.one_le_pow n p hp_pos
            omega
        _ = 2 * p ^ n := by ring
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp_two
        _ = p ^ (n + 1) := by rw [pow_succ']
  have hadd_frob (n : ℕ) (a b : T) : (a + b) ^ (p ^ n) = a ^ (p ^ n) + b ^ (p ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]
  let frobPow (n : ℕ) : T →+* T :=
    { toFun := fun a => a ^ (p ^ n)
      map_one' := one_pow _
      map_mul' := fun a b => mul_pow a b _
      map_zero' := zero_pow (pow_ne_zero n hp_prime.ne_zero)
      map_add' := hadd_frob n }
  let φ (n : ℕ) : k →+* T ⧸ m ^ n :=
    Ideal.Quotient.lift m ((Ideal.Quotient.mk (m ^ n)).comp (frobPow n)) fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      change a ^ (p ^ n) ∈ m ^ n
      exact Ideal.pow_le_pow_right (hle_pow n) (Ideal.pow_mem_pow ha (p ^ n))
  have hφ_res (n : ℕ) (t : T) :
      φ n (residue T t) = Ideal.Quotient.mk (m ^ n) (t ^ (p ^ n)) := by
    change Ideal.Quotient.lift m _ _ (Ideal.Quotient.mk m t) = _
    rw [Ideal.Quotient.lift_mk]
    rfl
  let π (n : ℕ) (hn : 1 ≤ n) : T ⧸ m ^ n →+* k :=
    Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))
  have hπ_mk (n : ℕ) (hn : 1 ≤ n) (t : T) :
      π n hn (Ideal.Quotient.mk (m ^ n) t) = residue T t := rfl
  have hπ_φ (n : ℕ) (hn : 1 ≤ n) (c : k) : π n hn (φ n c) = c ^ (p ^ n) := by
    obtain ⟨t, rfl⟩ := residue_surjective c
    rw [hφ_res, hπ_mk n hn, map_pow]
  let L (n : ℕ) : Subring (T ⧸ m ^ n) :=
    Subring.closure (Set.range (φ n) ∪ Set.range (fun b : B => Ideal.Quotient.mk (m ^ n) (liftB b)))
  have hL_repr (n : ℕ) (hn : 1 ≤ n) (z : T ⧸ m ^ n) (hz : z ∈ L n) :
      ∃ (F : Finset k) (hF : (F : Set k) ⊆ B) (c : (F → Fin (p ^ n)) → k),
        z = ∑ e : F → Fin (p ^ n),
          φ n (c e) * ∏ b : F, (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF b.property⟩)) ^ (e b).val := by
    have hpn_pos : 0 < p ^ n := pow_pos hp_pos n
    let Ecarrier : Set (T ⧸ m ^ n) :=
      {w | ∃ (F : Finset k) (hF : (F : Set k) ⊆ B) (c : (F → Fin (p ^ n)) → k),
        w = ∑ e : F → Fin (p ^ n),
          φ n (c e) * ∏ b : F, (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF b.property⟩)) ^ (e b).val}
    have hE_mono : ∀ {F₁ F₂ : Finset k} (hF₂ : (F₂ : Set k) ⊆ B) (hsub : F₁ ⊆ F₂)
        (c : (F₁ → Fin (p ^ n)) → k),
        ∃ c' : (F₂ → Fin (p ^ n)) → k,
          (∑ e : F₁ → Fin (p ^ n),
            φ n (c e) * ∏ b : F₁, (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF₂ (hsub b.property)⟩)) ^ (e b).val) =
          (∑ e : F₂ → Fin (p ^ n),
            φ n (c' e) * ∏ b : F₂, (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF₂ b.property⟩)) ^ (e b).val) := by
      intro F₁ F₂ hF₂ hsub c
      let pad (e : F₁ → Fin (p ^ n)) : F₂ → Fin (p ^ n) :=
        fun b => if h : b.val ∈ F₁ then e ⟨b.val, h⟩ else ⟨0, hpn_pos⟩
      refine ⟨fun e' => if ∀ b : F₂, b.val ∉ F₁ → (e' b).val = 0 then
          c (fun b => e' ⟨b.val, hsub b.property⟩) else 0, ?_⟩
      let S_img : Finset (F₂ → Fin (p ^ n)) := Finset.univ.image pad
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S_img)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun e _ => ?_
          have hok : ∀ b : F₂, b.val ∉ F₁ → (pad e b).val = 0 := fun b hb => by simp [pad, hb]
          have hres : (fun b : F₁ => pad e ⟨b.val, hsub b.property⟩) = e := by
            funext b; simp [pad, b.property]
          dsimp only
          rw [if_pos hok, hres]
          congr 1
          let emb : F₁ ↪ F₂ :=
            ⟨fun b => ⟨b.val, hsub b.property⟩,
              fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
          rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.prod_map]
            refine Finset.prod_congr rfl fun b _ => ?_
            change (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF₂ (hsub b.property)⟩)) ^
              (if h : b.val ∈ F₁ then e ⟨b.val, h⟩ else ⟨0, hpn_pos⟩).val = _
            simp [b.property]
          · intro b _ hb
            have hnb : b.val ∉ F₁ := by
              intro hm; apply hb
              exact Finset.mem_map.mpr ⟨⟨b.val, hm⟩, Finset.mem_univ _, rfl⟩
            simp [pad, hnb]
        · intro e₁ _ e₂ _ h
          funext b
          have := congrFun h ⟨b.val, hsub b.property⟩
          simpa [pad, b.property] using this
      · intro e' _ he'_not
        have hne : ¬ ∀ b : F₂, b.val ∉ F₁ → (e' b).val = 0 := by
          intro hall; apply he'_not
          rw [Finset.mem_image]
          refine ⟨fun b => e' ⟨b.val, hsub b.property⟩, Finset.mem_univ _, ?_⟩
          funext b
          by_cases hb : b.val ∈ F₁
          · simp [pad, hb]
          · apply Fin.ext; simp [pad, hb, hall b hb]
        dsimp only
        rw [if_neg hne, map_zero, zero_mul]
    have hE_add : ∀ a b, a ∈ Ecarrier → b ∈ Ecarrier → a + b ∈ Ecarrier := by
      rintro _ _ ⟨F₁, hF₁, c₁, rfl⟩ ⟨F₂, hF₂, c₂, rfl⟩
      have hU : ((F₁ ∪ F₂ : Finset k) : Set k) ⊆ B := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_union] at hy
        rcases hy with h | h
        · exact hF₁ h
        · exact hF₂ h
      obtain ⟨c₁', hc₁'⟩ := hE_mono hU Finset.subset_union_left c₁
      obtain ⟨c₂', hc₂'⟩ := hE_mono hU Finset.subset_union_right c₂
      refine ⟨F₁ ∪ F₂, hU, fun e => c₁' e + c₂' e, ?_⟩
      rw [hc₁', hc₂', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_add, add_mul]
    have hE_neg : ∀ a, a ∈ Ecarrier → -a ∈ Ecarrier := by
      rintro _ ⟨F, hF, c, rfl⟩
      refine ⟨F, hF, fun e => -c e, ?_⟩
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_neg, neg_mul]
    have hE_phi (a : k) : φ n a ∈ Ecarrier := by
      refine ⟨∅, by simp, fun _ => a, ?_⟩
      let e₀ : (∅ : Finset k) → Fin (p ^ n) := fun b => (Finset.notMem_empty b.1 b.2).elim
      have huniq : ∀ e : (∅ : Finset k) → Fin (p ^ n), e = e₀ := fun e =>
        funext fun b => (Finset.notMem_empty b.1 b.2).elim
      rw [Finset.sum_eq_single e₀ (fun e _ hne => (hne (huniq e)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    have hE_mon_mul (F : Finset k) (hF : (F : Set k) ⊆ B) (e₁ e₂ : F → Fin (p ^ n)) :
        (∏ b : F, (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF b.property⟩)) ^ (e₁ b).val) *
        (∏ b : F, (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF b.property⟩)) ^ (e₂ b).val) ∈ Ecarrier := by
      let q (b : F) : ℕ := ((e₁ b).val + (e₂ b).val) / p ^ n
      let r (b : F) : Fin (p ^ n) := ⟨((e₁ b).val + (e₂ b).val) % p ^ n, Nat.mod_lt _ hpn_pos⟩
      refine ⟨F, hF, fun e => if e = r then ∏ b : F, (b.val : k) ^ (q b) else 0, ?_⟩
      rw [Finset.sum_eq_single r]
      · dsimp only
        rw [if_pos rfl, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ => ?_
        have hpow_b : φ n b.val = (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF b.property⟩)) ^ (p ^ n) := by
          conv_lhs => rw [← hliftB ⟨b.val, hF b.property⟩]
          rw [hφ_res, map_pow]
        rw [map_pow, hpow_b, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have := (Nat.div_add_mod ((e₁ b).val + (e₂ b).val) (p ^ n)).symm
        dsimp only [q, r]
        linarith
      · intro e _ hne; dsimp only; rw [if_neg hne, map_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ r)).elim
    have hE_smul (a : k) {w : T ⧸ m ^ n} (hw : w ∈ Ecarrier) : φ n a * w ∈ Ecarrier := by
      rcases hw with ⟨F, hF, c, rfl⟩
      refine ⟨F, hF, fun e => a * c e, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, mul_assoc]
    have hE_mul : ∀ a b, a ∈ Ecarrier → b ∈ Ecarrier → a * b ∈ Ecarrier := by
      rintro _ _ ⟨F₁, hF₁, c₁, rfl⟩ ⟨F₂, hF₂, c₂, rfl⟩
      have hU : ((F₁ ∪ F₂ : Finset k) : Set k) ⊆ B := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_union] at hy
        rcases hy with h | h
        · exact hF₁ h
        · exact hF₂ h
      obtain ⟨c₁', hc₁'⟩ := hE_mono hU Finset.subset_union_left c₁
      obtain ⟨c₂', hc₂'⟩ := hE_mono hU Finset.subset_union_right c₂
      rw [hc₁', hc₂', Finset.sum_mul]
      have hsum_mem : ∀ (s : Finset ((F₁ ∪ F₂ : Finset k) → Fin (p ^ n)))
          (g : ((F₁ ∪ F₂ : Finset k) → Fin (p ^ n)) → T ⧸ m ^ n),
          (∀ e ∈ s, g e ∈ Ecarrier) → (∑ e ∈ s, g e) ∈ Ecarrier := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => exact ⟨∅, by simp, 0, by simp⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact hE_add _ _ (hg a (Finset.mem_insert_self a s))
            (ih fun e he => hg e (Finset.mem_insert_of_mem he))
      refine hsum_mem _ _ fun e₁ _ => ?_
      rw [Finset.mul_sum]
      refine hsum_mem _ _ fun e₂ _ => ?_
      have heq : (φ n (c₁' e₁) * ∏ b : (F₁ ∪ F₂ : Finset k),
            (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hU b.property⟩)) ^ (e₁ b).val) *
          (φ n (c₂' e₂) * ∏ b : (F₁ ∪ F₂ : Finset k),
            (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hU b.property⟩)) ^ (e₂ b).val) =
          φ n (c₁' e₁ * c₂' e₂) *
            ((∏ b : (F₁ ∪ F₂ : Finset k),
              (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hU b.property⟩)) ^ (e₁ b).val) *
             (∏ b : (F₁ ∪ F₂ : Finset k),
              (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hU b.property⟩)) ^ (e₂ b).val)) := by
        rw [map_mul]; ring
      rw [heq]
      exact hE_smul _ (hE_mon_mul (F₁ ∪ F₂) hU e₁ e₂)
    let Esub : Subring (T ⧸ m ^ n) :=
      { carrier := Ecarrier
        zero_mem' := by simpa [map_zero] using hE_phi 0
        one_mem' := by simpa [map_one] using hE_phi 1
        add_mem' := hE_add _ _
        neg_mem' := hE_neg _
        mul_mem' := hE_mul _ _ }
    have hL_le_E : L n ≤ Esub := by
      rw [Subring.closure_le]
      rintro w (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact hE_phi a
      · have h1lt : 1 < p ^ n := by
          have : 2 ≤ p ^ n := le_trans hp_two (Nat.le_self_pow (by omega) p)
          omega
        refine ⟨{b.val}, by simp [b.property],
          fun e => if (e ⟨b.val, Finset.mem_singleton_self b.val⟩).val = 1 then 1 else 0, ?_⟩
        let e₁ : ({b.val} : Finset k) → Fin (p ^ n) := fun _ => ⟨1, h1lt⟩
        rw [Finset.sum_eq_single e₁]
        · simp [e₁]
        · intro e _ hne
          have hne1 : (e ⟨b.val, Finset.mem_singleton_self b.val⟩).val ≠ 1 := by
            intro h1; apply hne; ext ⟨y, hy⟩
            have hyb : y = b.val := Finset.mem_singleton.mp hy
            subst hyb; exact h1
          dsimp only
          rw [if_neg hne1, map_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ e₁)).elim
    obtain ⟨F, hF, c, hz_eq⟩ := hL_le_E hz
    exact ⟨F, hF, c, hz_eq⟩
  have hπL_bij (n : ℕ) (hn : 1 ≤ n) : Function.Bijective ((π n hn).comp (L n).subtype) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro ⟨z, hzL⟩ h0
      apply Subtype.ext
      obtain ⟨F, hF, c, hz_eq⟩ := hL_repr n hn z hzL
      have h0' : π n hn z = 0 := h0
      rw [hz_eq, map_sum] at h0'
      have hsum0 : (∑ e : F → Fin (p ^ n), (c e) ^ (p ^ n) * ∏ b : F, (b.val : k) ^ (e b).val) = 0 := by
        rw [← h0']
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, hπ_φ n hn, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [map_pow, hπ_mk n hn, hliftB]
      have hall0 := (hB_pow n hn).1 F hF c hsum0
      change z = 0
      rw [hz_eq]
      exact Finset.sum_eq_zero fun e _ => by rw [hall0 e, map_zero, zero_mul]
    · intro x
      obtain ⟨F, hF, c, hx_eq⟩ := (hB_pow n hn).2 x
      let z : T ⧸ m ^ n :=
        ∑ e : F → Fin (p ^ n),
          φ n (c e) * ∏ b : F, (Ideal.Quotient.mk (m ^ n) (liftB ⟨b.val, hF b.property⟩)) ^ (e b).val
      have hzL : z ∈ L n := by
        refine (L n).sum_mem fun e _ => (L n).mul_mem ?_ ((L n).prod_mem fun b _ => (L n).pow_mem ?_ _)
        · exact Subring.subset_closure (Or.inl ⟨c e, rfl⟩)
        · exact Subring.subset_closure (Or.inr ⟨⟨b.val, hF b.property⟩, rfl⟩)
      refine ⟨⟨z, hzL⟩, ?_⟩
      change π n hn z = x
      rw [hx_eq]
      dsimp only [z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, hπ_φ n hn, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [map_pow, hπ_mk n hn, hliftB]
  let s : (n : ℕ) → k →+* T ⧸ m ^ n := fun n =>
    if hn : 1 ≤ n then
      (L n).subtype.comp (RingEquiv.ofBijective ((π n hn).comp (L n).subtype) (hπL_bij n hn)).symm.toRingHom
    else
      { toFun := fun _ => 0
        map_one' := by
          have hn0 : n = 0 := by omega
          subst hn0
          have : Subsingleton (T ⧸ m ^ 0) := by
            rw [pow_zero]; exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
          exact Subsingleton.elim _ _
        map_mul' := fun _ _ => by simp
        map_zero' := rfl
        map_add' := fun _ _ => by simp }
  have hs_mem (n : ℕ) (hn : 1 ≤ n) (x : k) : s n x ∈ L n := by
    simp only [s, dif_pos hn, RingHom.comp_apply, Subring.coe_subtype]
    exact Subtype.property _
  have hs_π (n : ℕ) (hn : 1 ≤ n) (x : k) : π n hn (s n x) = x := by
    simp only [s, dif_pos hn, RingHom.comp_apply]
    exact (RingEquiv.ofBijective ((π n hn).comp (L n).subtype) (hπL_bij n hn)).apply_symm_apply x
  have hs_compat : ∀ {i j : ℕ} (hle : i ≤ j), (Ideal.Quotient.factorPow m hle).comp (s j) = s i := by
    intro i j hle
    by_cases hi : 1 ≤ i
    · have hj : 1 ≤ j := le_trans hi hle
      have hfac_L : ∀ z ∈ L j, Ideal.Quotient.factorPow m hle z ∈ L i := by
        intro z hz
        induction hz using Subring.closure_induction with
        | mem w hw =>
          rcases hw with ⟨a, rfl⟩ | ⟨b, rfl⟩
          · obtain ⟨t, rfl⟩ := residue_surjective a
            rw [hφ_res]
            change Ideal.Quotient.mk (m ^ i) (t ^ (p ^ j)) ∈ L i
            have hpow : t ^ (p ^ j) = (t ^ (p ^ (j - i))) ^ (p ^ i) := by
              rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
            rw [hpow, ← hφ_res i (t ^ (p ^ (j - i)))]
            exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
          · change Ideal.Quotient.mk (m ^ i) (liftB b) ∈ L i
            exact Subring.subset_closure (Or.inr ⟨b, rfl⟩)
        | zero => rw [map_zero]; exact (L i).zero_mem
        | one => rw [map_one]; exact (L i).one_mem
        | add _ _ _ _ ha hb => rw [map_add]; exact (L i).add_mem ha hb
        | neg _ _ ha => rw [map_neg]; exact (L i).neg_mem ha
        | mul _ _ _ _ ha hb => rw [map_mul]; exact (L i).mul_mem ha hb
      ext x
      rw [RingHom.comp_apply]
      have h1 : Ideal.Quotient.factorPow m hle (s j x) ∈ L i := hfac_L _ (hs_mem j hj x)
      have h2 : s i x ∈ L i := hs_mem i hi x
      have hπ_eq : ((π i hi).comp (L i).subtype) ⟨Ideal.Quotient.factorPow m hle (s j x), h1⟩ =
          ((π i hi).comp (L i).subtype) ⟨s i x, h2⟩ := by
        change π i hi (Ideal.Quotient.factorPow m hle (s j x)) = π i hi (s i x)
        rw [hs_π i hi x]
        have hcomp : ∀ z : T ⧸ m ^ j, π i hi (Ideal.Quotient.factorPow m hle z) = π j hj z := by
          intro z
          obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
          rfl
        rw [hcomp, hs_π j hj x]
      exact congrArg Subtype.val ((hπL_bij i hi).1 hπ_eq)
    · have hi0 : i = 0 := by omega
      subst hi0
      ext x
      have : Subsingleton (T ⧸ m ^ 0) := by
        rw [pow_zero]
        exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
      exact Subsingleton.elim _ _
  let S_hom : k →+* T := IsAdicComplete.liftRingHom m s hs_compat
  refine ⟨S_hom, ?_⟩
  ext x
  rw [RingHom.comp_apply, RingHom.id_apply]
  have h1 := IsAdicComplete.mk_liftRingHom m s hs_compat 1 x
  have h2 := congrArg (π 1 le_rfl) h1
  rw [hs_π 1 le_rfl x] at h2
  exact h2

end CoeffFieldCharP

section PowerSeriesMap

private lemma exists_finite_injective_powerSeries
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (d : ℕ)
    (hdim : ringKrullDim B = d)
    (s : ResidueField B →+* B) (hs : (residue B).comp s = RingHom.id (ResidueField B))
    (y : Fin d → B) (hy : (Ideal.span (Set.range y)).radical = maximalIdeal B) :
    ∃ (_ : Algebra (MvPowerSeries (Fin d) (ResidueField B)) B),
      Module.Finite (MvPowerSeries (Fin d) (ResidueField B)) B ∧
      Function.Injective (algebraMap (MvPowerSeries (Fin d) (ResidueField B)) B) ∧
      ∀ i, algebraMap (MvPowerSeries (Fin d) (ResidueField B)) B (MvPowerSeries.X i) = y i := by
  classical
  set K := ResidueField B
  set m := maximalIdeal B
  set P := MvPowerSeries (Fin d) K
  set Jp : Ideal (MvPolynomial (Fin d) K) := MvPolynomial.idealOfVars (Fin d) K
  let ev : MvPolynomial (Fin d) K →+* B := MvPolynomial.eval₂Hom s y
  have hy_mem (i : Fin d) : y i ∈ m := by
    rw [← hy]
    exact Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)
  have hev_le : Jp ≤ Ideal.comap ev m := by
    dsimp only [Jp]
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ev (MvPolynomial.X i) ∈ m
    simp only [ev, MvPolynomial.eval₂Hom_X']
    exact hy_mem i
  have hev_pow (n : ℕ) : Jp ^ n ≤ Ideal.comap ev (m ^ n) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    have h1 : Jp.map ev ≤ m := Ideal.map_le_iff_le_comap.mpr hev_le
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mono ih h1
  let q (n : ℕ) : MvPolynomial (Fin d) K ⧸ Jp ^ n →+* B ⧸ m ^ n :=
    Ideal.Quotient.lift (Jp ^ n) ((Ideal.Quotient.mk (m ^ n)).comp ev) fun a ha =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hev_pow n ha)
  let e : P ≃ₐ[MvPolynomial (Fin d) K] AdicCompletion Jp (MvPolynomial (Fin d) K) :=
    MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) K
  let f (n : ℕ) : P →+* B ⧸ m ^ n :=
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
  let Φ : P →+* B := IsAdicComplete.liftRingHom m f hf_compat
  have hΦ_coe (p : MvPolynomial (Fin d) K) : Φ (p : P) = ev p := by
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := m) (M := B)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem,
      map_sub, sub_eq_zero, IsAdicComplete.mk_liftRingHom]
    change q n (AdicCompletion.evalₐ Jp n (e (algebraMap (MvPolynomial (Fin d) K) P p))) =
      Ideal.Quotient.mk (m ^ n) (ev p)
    rw [e.commutes p]
    change q n (AdicCompletion.evalₐ Jp n (AdicCompletion.of Jp (MvPolynomial (Fin d) K) p)) = _
    rw [AdicCompletion.evalₐ_of]
    rfl
  have hΦ_C (c : K) : Φ (MvPowerSeries.C c) = s c := by
    have hC : MvPowerSeries.C c = ((MvPolynomial.C c : MvPolynomial (Fin d) K) : P) := by simp
    rw [hC, hΦ_coe]
    simp [ev]
  have hΦ_X (i : Fin d) : Φ (MvPowerSeries.X i) = y i := by
    have hX : MvPowerSeries.X i = ((MvPolynomial.X i : MvPolynomial (Fin d) K) : P) := by simp
    rw [hX, hΦ_coe]
    simp [ev]
  let : Algebra P B := Φ.toAlgebra
  have hfin : Module.Finite P B := by
    let : Algebra K B := s.toAlgebra
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (le_of_eq hy.symm) m.fg_of_isNoetherianRing
    have hquot_fin : ∀ n : ℕ, Module.Finite K (B ⧸ m ^ n) := by
      intro n
      induction n with
      | zero =>
        have : Subsingleton (B ⧸ m ^ 0) := by
          rw [pow_zero]; exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
        exact ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x => by
          rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩
      | succ n ih =>
        let proj : B ⧸ m ^ (n + 1) →ₗ[K] B ⧸ m ^ n :=
          { toFun := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
            map_add' := fun _ _ => map_add _ _ _
            map_smul' := fun c z => by
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
              rfl }
        have hproj_surj : Function.Surjective proj :=
          Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
        have hker_fin : Module.Finite K (LinearMap.ker proj) := by
          obtain ⟨t, ht⟩ := (m ^ n).fg_of_isNoetherianRing
          let g : (t → K) →ₗ[K] LinearMap.ker proj :=
            { toFun := fun v =>
                ⟨∑ a : t, v a • Ideal.Quotient.mk (m ^ (n + 1)) a.val, by
                  rw [LinearMap.mem_ker, map_sum]
                  refine Finset.sum_eq_zero fun a _ => ?_
                  rw [map_smul]
                  have ha : a.val ∈ m ^ n := ht ▸ Ideal.subset_span a.property
                  have h0 : proj (Ideal.Quotient.mk (m ^ (n + 1)) a.val) = 0 :=
                    (Ideal.Quotient.eq_zero_iff_mem).mpr ha
                  rw [h0, smul_zero]⟩
              map_add' := fun v₁ v₂ => by
                apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun c v => by
                apply Subtype.ext; simp [Finset.smul_sum, mul_smul] }
          have hg_surj : Function.Surjective g := by
            rintro ⟨z, hz⟩
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
            have hb_mem : b ∈ m ^ n := (Ideal.Quotient.eq_zero_iff_mem).mp hz
            rw [← ht, Submodule.mem_span_finset] at hb_mem
            obtain ⟨r, hr_supp, hr_sum⟩ := hb_mem
            have hres_s (a : B) : a - s (residue B a) ∈ m := by
              rw [← residue_eq_zero_iff, map_sub]
              have := RingHom.congr_fun hs (residue B a)
              simp only [RingHom.comp_apply, RingHom.id_apply] at this
              rw [this, sub_self]
            refine ⟨fun a => residue B (r a.val), ?_⟩
            apply Subtype.ext
            change (∑ a : t, s (residue B (r a.val)) * Ideal.Quotient.mk (m ^ (n + 1)) a.val) =
              Ideal.Quotient.mk (m ^ (n + 1)) b
            rw [← hr_sum, ← Finset.sum_coe_sort t, map_sum, ← sub_eq_zero,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun a _ => ?_
            have ha_mem : a.val ∈ m ^ n := ht ▸ Ideal.subset_span a.property
            change Ideal.Quotient.mk (m ^ (n + 1)) (s (residue B (r a.val)) * a.val) -
              Ideal.Quotient.mk (m ^ (n + 1)) (r a.val * a.val) = 0
            rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            have heq : s (residue B (r a.val)) * a.val - r a.val * a.val =
                -(r a.val - s (residue B (r a.val))) * a.val := by ring
            rw [heq, pow_succ']
            exact Ideal.mul_mem_mul (neg_mem (hres_s (r a.val))) ha_mem
          exact Module.Finite.of_surjective g hg_surj
        have : Module.Finite K ((B ⧸ m ^ (n + 1)) ⧸ LinearMap.ker proj) :=
          Module.Finite.equiv (proj.quotKerEquivOfSurjective hproj_surj).symm
        exact Module.Finite.of_submodule_quotient (LinearMap.ker proj)
    let I : Ideal B := Ideal.span (Set.range y)
    have hI_fin : Module.Finite K (B ⧸ I) := by
      let fac : B ⧸ m ^ N →ₗ[K] B ⧸ I :=
        { toFun := Ideal.Quotient.factor hN
          map_add' := fun _ _ => map_add _ _ _
          map_smul' := fun c z => by
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
            rfl }
      exact Module.Finite.of_surjective fac (Ideal.Quotient.factor_surjective hN)
    obtain ⟨U, hU⟩ := hI_fin
    let gen : U → B := fun u => (Ideal.Quotient.mk_surjective u.val).choose
    have hgen (u : U) : Ideal.Quotient.mk I (gen u) = u.val :=
      (Ideal.Quotient.mk_surjective u.val).choose_spec
    let J : Ideal P := Ideal.span (Set.range (MvPowerSeries.X : Fin d → P))
    let g : (U → P) →ₗ[P] B :=
      { toFun := fun v => ∑ u : U, Φ (v u) * gen u
        map_add' := fun v₁ v₂ => by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
            Algebra.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          exact mul_assoc (Φ a) (Φ (v u)) (gen u) }
    have hJ_smul : (J • (⊤ : Submodule P B)) = I.restrictScalars P := by
      apply le_antisymm
      · rw [Submodule.smul_le]
        intro a ha b _
        rw [Submodule.restrictScalars_mem, Algebra.smul_def]
        have hJa : Φ a ∈ I := by
          have : J.map Φ ≤ I := by
            rw [Ideal.map_span, Ideal.span_le]
            rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
            rw [hΦ_X]
            exact Ideal.subset_span ⟨i, rfl⟩
          exact this (Ideal.mem_map_of_mem Φ ha)
        exact Ideal.mul_mem_right b I hJa
      · intro b hb
        rw [Submodule.restrictScalars_mem] at hb
        refine Submodule.span_induction (p := fun z _ => z ∈ J • (⊤ : Submodule P B))
          ?_ (Submodule.zero_mem _) (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
          (fun r z _ hz => ?_) hb
        · rintro _ ⟨i, rfl⟩
          rw [← hΦ_X i, ← mul_one (Φ (MvPowerSeries.X i))]
          exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top
        · refine Submodule.smul_induction_on hz (fun a ha c _ => ?_)
            (fun _ _ h₁ h₂ => by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
          change r * (Φ a * c) ∈ J • (⊤ : Submodule P B)
          rw [show r * (Φ a * c) = Φ a * (r * c) by ring]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
    have hPre_pi : IsPrecomplete J (U → P) := by
      refine ⟨fun x hx => ?_⟩
      have hcoord (u : U) : ∃ l : P, ∀ n, x n u ≡ l [SMOD (J ^ n • ⊤ : Submodule P P)] := by
        refine IsPrecomplete.prec' (I := J) (M := P) (fun n => x n u) ?_
        intro k n hle
        have hkn := hx hle
        rw [SModEq.sub_mem] at hkn ⊢
        have hle_sub : (J ^ k • (⊤ : Submodule P (U → P))) ≤
            Submodule.pi Set.univ (fun _ => (J ^ k • (⊤ : Submodule P P))) := by
          rw [Submodule.smul_le]
          intro a ha v _ u' _
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        exact hle_sub hkn u trivial
      choose l hl using hcoord
      refine ⟨l, fun n => ?_⟩
      rw [SModEq.sub_mem]
      have hvec : x n - l = ∑ u : U, Pi.single u (x n u - l u) := by
        ext u; simp [Finset.sum_apply, Pi.single_apply]
      rw [hvec]
      refine Submodule.sum_mem _ fun u _ => ?_
      have hlu := (SModEq.sub_mem).mp (hl u n)
      refine Submodule.smul_induction_on hlu (fun a ha c _ => ?_)
        (fun w₁ w₂ h₁ h₂ => by rw [Pi.single_add]; exact Submodule.add_mem _ h₁ h₂)
      have hpi : Pi.single u (a • c) = a • Pi.single u c := by
        ext u'
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs
        · rfl
        · simp
      rw [hpi]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    have hHaus_B : IsHausdorff J B := by
      have hJ_le : J.map Φ ≤ m := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [hΦ_X]; exact hy_mem i
      have hpow_le : ∀ n : ℕ, (J ^ n).map Φ ≤ m ^ n := by
        intro n
        rw [Ideal.map_pow]
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hJ_le
      refine ⟨fun b hb => ?_⟩
      apply IsHausdorff.haus' (I := m) (M := B) b
      intro n
      have hbn := hb n
      rw [SModEq.zero] at hbn ⊢
      have hle_m : (J ^ n • (⊤ : Submodule P B)) ≤ (m ^ n • (⊤ : Submodule B B)).restrictScalars P := by
        rw [Submodule.smul_le]
        intro a ha c _
        change Φ a * c ∈ (m ^ n • (⊤ : Submodule B B))
        rw [smul_eq_mul, Ideal.mul_top]
        exact Ideal.mul_mem_right c _ (hpow_le n (Ideal.mem_map_of_mem Φ ha))
      exact hle_m hbn
    have hg_mod_surj : Function.Surjective ((J • (⊤ : Submodule P B)).mkQ ∘ₗ g) := by
      intro w
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have hmem : Ideal.Quotient.mk I b ∈ Submodule.span K (U : Set (B ⧸ I)) := by
        rw [hU]; trivial
      rw [Submodule.mem_span_finset] at hmem
      obtain ⟨c, hc_supp, hc_sum⟩ := hmem
      refine ⟨fun u => MvPowerSeries.C (c u.val), ?_⟩
      change Submodule.Quotient.mk (g (fun u => MvPowerSeries.C (c u.val))) =
        Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq, hJ_smul, Submodule.restrictScalars_mem,
        ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      change (Ideal.Quotient.mk I) (∑ u : U, Φ (MvPowerSeries.C (c u.val)) * gen u) =
        Ideal.Quotient.mk I b
      rw [map_sum, ← hc_sum, ← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hΦ_C, map_mul, hgen u]
      rfl
    have hg_surj : Function.Surjective g :=
      surjective_of_mkQ_comp_surjective (I := J) (f := g) hg_mod_surj
    exact Module.Finite.of_surjective g hg_surj
  have hinj : Function.Injective Φ := by
    have hint : Algebra.IsIntegral P B := Algebra.IsIntegral.of_finite P B
    have hincomp : ∀ {q₁ q₂ : PrimeSpectrum B}, q₁ < q₂ →
        PrimeSpectrum.comap Φ q₁ < PrimeSpectrum.comap Φ q₂ := by
      intro q₁ q₂ hlt
      apply lt_of_le_of_ne (show PrimeSpectrum.comap Φ q₁ ≤ PrimeSpectrum.comap Φ q₂ from
        Ideal.comap_mono hlt.le)
      intro heq
      have hcomap_eq : q₁.asIdeal.comap Φ = q₂.asIdeal.comap Φ :=
        congrArg PrimeSpectrum.asIdeal heq
      have hnotle : ¬ q₂.asIdeal ≤ q₁.asIdeal := not_le_of_gt hlt
      rw [SetLike.not_le_iff_exists] at hnotle
      obtain ⟨b, hb₂, hb₁⟩ := hnotle
      have hb_int : IsIntegral P b := hint.isIntegral b
      let S_deg : Set ℕ :=
        {n | ∃ f : P[X], f.Monic ∧ f.natDegree = n ∧ Polynomial.aeval b f ∈ q₁.asIdeal}
      have hS_ne : S_deg.Nonempty := by
        obtain ⟨f, hf_monic, hf_root⟩ := hb_int
        exact ⟨f.natDegree, f, hf_monic, rfl, by rw [Polynomial.aeval_def, hf_root]; exact q₁.asIdeal.zero_mem⟩
      let n₀ := Nat.find hS_ne
      obtain ⟨f, hf_monic, hf_deg, hf_mem⟩ := Nat.find_spec hS_ne
      have hn₀_pos : 0 < n₀ := by
        by_contra h0
        have hdeg0 : f.natDegree = 0 := by omega
        have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic hdeg0
        rw [hf1, map_one] at hf_mem
        exact q₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hf_mem isUnit_one)
      have hc0_mem : f.coeff 0 ∈ q₁.asIdeal.comap Φ := by
        rw [hcomap_eq, Ideal.mem_comap]
        have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
          rw [mul_comm]; exact (Polynomial.divX_mul_X_add f).symm.trans (add_comm _ _)
        have hev := congrArg (Polynomial.aeval b) hsplit
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
        have hf_q₂ : Polynomial.aeval b f ∈ q₂.asIdeal := hlt.le hf_mem
        rw [hev] at hf_q₂
        have hbx : b * Polynomial.aeval b f.divX ∈ q₂.asIdeal :=
          Ideal.mul_mem_right _ _ hb₂
        have hsub := Ideal.sub_mem _ hf_q₂ hbx
        rw [add_sub_cancel_right] at hsub
        exact hsub
      have hdivX_mem : Polynomial.aeval b f.divX ∈ q₁.asIdeal := by
        have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
          rw [mul_comm]; exact (Polynomial.divX_mul_X_add f).symm.trans (add_comm _ _)
        have hev := congrArg (Polynomial.aeval b) hsplit
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
        rw [hev] at hf_mem
        have hc0_q₁ : algebraMap P B (f.coeff 0) ∈ q₁.asIdeal := hc0_mem
        have hsub := Ideal.sub_mem _ hf_mem hc0_q₁
        rw [add_sub_cancel_left] at hsub
        exact (q₁.isPrime.mem_or_mem hsub).resolve_left hb₁
      have hdivX_deg : f.divX.natDegree = n₀ - 1 := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hf_deg]
      have hdivX_monic : f.divX.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdivX_deg, Polynomial.coeff_divX,
          Nat.sub_add_cancel hn₀_pos]
        change f.coeff n₀ = 1
        dsimp only [n₀]
        rw [← hf_deg]
        exact hf_monic.leadingCoeff
      have hlt_find : n₀ - 1 < n₀ := by omega
      exact Nat.find_min hS_ne hlt_find ⟨f.divX, hdivX_monic, hdivX_deg, hdivX_mem⟩
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker
    have hhtB : (maximalIdeal B).height = d := by
      have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B)
      rw [hdim] at h1
      exact WithBot.coe_injective h1
    have : (maximalIdeal B).FiniteHeight := by
      rw [Ideal.finiteHeight_iff]; right; rw [hhtB]; exact WithTop.coe_ne_top
    obtain ⟨L, _, hL_len⟩ := (maximalIdeal B).exists_ltSeries_length_eq_height
    rw [hhtB] at hL_len
    have hL_len' : L.length = d := Nat.cast_injective hL_len
    let LP : LTSeries (PrimeSpectrum P) :=
      L.map (PrimeSpectrum.comap Φ) (fun _ _ h => hincomp h)
    have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P) < LP.head := by
      apply lt_of_le_of_ne (show (⊥ : Ideal P) ≤ LP.head.asIdeal from bot_le)
      intro heq
      apply hker
      have hker_le : RingHom.ker Φ ≤ LP.head.asIdeal := by
        intro a ha
        change Φ a ∈ L.head.asIdeal
        rw [RingHom.mem_ker.mp ha]
        exact L.head.asIdeal.zero_mem
      have hhead : LP.head.asIdeal = ⊥ := heq.symm
      rw [hhead] at hker_le
      exact le_bot_iff.mp hker_le
    let LP' : LTSeries (PrimeSpectrum P) := RelSeries.cons LP ⟨⊥, Ideal.isPrime_bot⟩ hbot_lt
    have hLP'_len : LP'.length = d + 1 := by
      dsimp only [LP']
      rw [RelSeries.cons_length, show LP.length = L.length from rfl, hL_len']
    have hdimP_ge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim P := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      have hle : (LP'.length : ℕ∞) ≤ ⨆ s : LTSeries (PrimeSpectrum P), (s.length : ℕ∞) :=
        le_iSup (fun s : LTSeries (PrimeSpectrum P) => (s.length : ℕ∞)) LP'
      exact WithBot.coe_le_coe.mpr (by simpa only [hLP'_len] using hle)
    have hP_local : IsLocalRing P := by
      refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
      rw [mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at ha hb ⊢
      rw [map_add, ha, hb, add_zero]
    have hP_max : maximalIdeal P = Ideal.span (Set.range (MvPowerSeries.X : Fin d → P)) := by
      apply le_antisymm
      · intro F hF
        rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
          isUnit_iff_ne_zero, not_not] at hF
        let G (i : Fin d) : P :=
          fun β => if ∀ j : Fin d, j < i → β j = 0 then MvPowerSeries.coeff (β + Finsupp.single i 1) F else 0
        have hX_mul (i : Fin d) (α : Fin d →₀ ℕ) :
            MvPowerSeries.coeff α (MvPowerSeries.X i * G i) =
              if Finsupp.single i 1 ≤ α then G i (α - Finsupp.single i 1) else 0 := by
          change MvPowerSeries.coeff α (MvPowerSeries.monomial (Finsupp.single i 1) 1 * G i) = _
          rw [MvPowerSeries.coeff_monomial_mul]
          split_ifs
          · rw [one_mul]; rfl
          · rfl
        have hdecomp : F = ∑ i : Fin d, MvPowerSeries.X i * G i := by
          ext α
          rw [map_sum]
          by_cases hα0 : α = 0
          · subst hα0
            have h0 : MvPowerSeries.coeff 0 F = 0 := hF
            rw [h0]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hX_mul, if_neg]
            intro hle
            have h1 := hle i
            simp at h1
          · have hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα0
            let i₀ : Fin d := α.support.min' hne
            have hi₀_supp : i₀ ∈ α.support := Finset.min'_mem _ hne
            have hi₀_pos : 0 < α i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_supp)
            have hi₀_min : ∀ j : Fin d, j < i₀ → α j = 0 := fun j hj => by
              by_contra hne0
              have hj_mem : j ∈ α.support := Finsupp.mem_support_iff.mpr hne0
              exact not_lt_of_ge (Finset.min'_le _ j hj_mem) hj
            rw [Finset.sum_eq_single i₀]
            · have hle_i₀ : Finsupp.single i₀ 1 ≤ α := by
                intro j
                by_cases hji : i₀ = j
                · subst hji; simp; omega
                · rw [Finsupp.single_eq_of_ne (Ne.symm hji)]; exact Nat.zero_le _
              rw [hX_mul, if_pos hle_i₀]
              dsimp only [G]
              have hlt0 : ∀ j : Fin d, j < i₀ → ((α - Finsupp.single i₀ 1 : Fin d →₀ ℕ) j) = 0 :=
                fun j hj => by simp [Finsupp.tsub_apply, hi₀_min j hj]
              rw [if_pos hlt0]
              refine congrArg (fun β => MvPowerSeries.coeff β F) ?_
              ext j
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hji : i₀ = j
              · subst hji; rw [if_pos rfl]; omega
              · rw [if_neg hji]; omega
            · intro i _ hne_i
              rw [hX_mul]
              by_cases hle : Finsupp.single i 1 ≤ α
              · rw [if_pos hle]
                have hαi : α i ≠ 0 := by
                  have := hle i; simp at this; omega
                have hi_mem : i ∈ α.support := Finsupp.mem_support_iff.mpr hαi
                have hi₀_lt : i₀ < i := lt_of_le_of_ne (Finset.min'_le _ i hi_mem) (Ne.symm hne_i)
                dsimp only [G]
                rw [if_neg]
                intro hall
                have h0 := hall i₀ hi₀_lt
                simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt hi₀_lt),
                  tsub_zero] at h0
                omega
              · rw [if_neg hle]
            · intro h; exact (h (Finset.mem_univ i₀)).elim
        rw [hdecomp]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right (G i) _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change MvPowerSeries.X i ∈ maximalIdeal P
        rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
          isUnit_iff_ne_zero, not_not]
        exact MvPowerSeries.constantCoeff_X i
    have hdimP_le : ringKrullDim P ≤ (d : WithBot ℕ∞) := by
      have h1 := ringKrullDim_le_spanFinrank_maximalIdeal P
      have h2 : (maximalIdeal P).spanFinrank ≤ d := by
        rw [hP_max]
        have hfinS : (Set.range (MvPowerSeries.X : Fin d → P)).Finite := Set.finite_range _
        calc (Ideal.span (Set.range (MvPowerSeries.X : Fin d → P))).spanFinrank
            ≤ (Set.range (MvPowerSeries.X : Fin d → P)).ncard :=
              Submodule.spanFinrank_span_le_ncard_of_finite hfinS
          _ ≤ (Set.univ : Set (Fin d)).ncard := by
              rw [← Set.image_univ]
              exact Set.ncard_image_le Set.finite_univ
          _ = d := by simp [Set.ncard_univ]
      exact h1.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h2))
    have hcontra : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := hdimP_ge.trans hdimP_le
    have hcontra' : (d + 1 : ℕ) ≤ d := by
      exact_mod_cast hcontra
    omega
  exact ⟨Φ.toAlgebra, hfin, hinj, hΦ_X⟩

end PowerSeriesMap

end CohenParamNorm

theorem OMA.solution :
    OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H1_R1.H1 := by
  classical
  intro R _ _ _ d hd hdim x hx hchar
  set S := AdicCompletion (IsLocalRing.maximalIdeal R) R
  have : IsNoetherianRing S := CohenParamNorm.isNoetherianRing_adicCompletion_maximalIdeal
  have hdimS : ringKrullDim S = d := by
    rw [CohenParamNorm.ringKrullDim_adicCompletion_eq, hdim]
  have hhtS : (IsLocalRing.maximalIdeal S).height = d := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
    rw [hdimS] at h1
    exact WithBot.coe_injective h1
  have : (IsLocalRing.maximalIdeal S).FiniteHeight := by
    rw [Ideal.finiteHeight_iff]; right; rw [hhtS]; exact WithTop.coe_ne_top
  obtain ⟨L, _, hL_len⟩ := (IsLocalRing.maximalIdeal S).exists_ltSeries_length_eq_height
  rw [hhtS] at hL_len
  have hL_len' : L.length = d := Nat.cast_injective hL_len
  let P : Ideal S := L.head.asIdeal
  have hP_prime : P.IsPrime := L.head.isPrime
  let B := S ⧸ P
  have : IsLocalRing B := IsLocalRing.of_surjective' (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  let q : S →+* B := Ideal.Quotient.mk P
  let f : R →+* B := q.comp (algebraMap R S)
  have hmaxB : (IsLocalRing.maximalIdeal S).map q = IsLocalRing.maximalIdeal B :=
    CohenParamNorm.maximalIdeal_map_quotient P
  have hmaxR_map : (IsLocalRing.maximalIdeal R).map f = IsLocalRing.maximalIdeal B := by
    rw [← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map (R := R), hmaxB]
  have hcompB : IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
    CohenParamNorm.isAdicComplete_quotient_prime P
  have hdimB : ringKrullDim B = d := by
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
  have hradB : (Ideal.span (Set.range (f ∘ x))).radical = IsLocalRing.maximalIdeal B := by
    have hspan : Ideal.span (Set.range (f ∘ x)) = (Ideal.span (Set.range x)).map f := by
      rw [Ideal.map_span, Set.range_comp]
    rw [hspan]
    apply le_antisymm
    · intro t ⟨n, hn⟩
      have hle : Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal R := by
        rw [← hx]; exact Ideal.le_radical
      have hle_map : (Ideal.span (Set.range x)).map f ≤ IsLocalRing.maximalIdeal B :=
        (Ideal.map_mono hle).trans (le_of_eq hmaxR_map)
      exact (IsLocalRing.maximalIdeal.isMaximal B).isPrime.mem_of_pow_mem n (hle_map hn)
    · obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
        (le_of_eq hx.symm) (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing
      intro t ht
      refine ⟨N, ?_⟩
      have hpow : (IsLocalRing.maximalIdeal B) ^ N ≤ (Ideal.span (Set.range x)).map f := by
        rw [← hmaxR_map, ← Ideal.map_pow]
        exact Ideal.map_mono hN
      exact hpow (Ideal.pow_mem_pow ht N)
  have hcoeff : ∃ s : IsLocalRing.ResidueField B →+* B,
      (IsLocalRing.residue B).comp s = RingHom.id (IsLocalRing.ResidueField B) := by
    have hf_local : IsLocalHom f := by
      refine ⟨fun r hr => ?_⟩
      by_contra hnu
      have hm : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hfm : f r ∈ IsLocalRing.maximalIdeal B := hmaxR_map ▸ Ideal.mem_map_of_mem f hm
      exact (IsLocalRing.mem_maximalIdeal _).mp hfm hr
    have hres_inj : Function.Injective (IsLocalRing.ResidueField.map f) := RingHom.injective _
    rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R)
        (ringChar (IsLocalRing.ResidueField R)) with hp | h0
    · have : Fact (ringChar (IsLocalRing.ResidueField R)).Prime := ⟨hp⟩
      have hcharR : CharP R (ringChar (IsLocalRing.ResidueField R)) := by
        rw [← hchar]; exact ringChar.charP R
      have hcharB : CharP B (ringChar (IsLocalRing.ResidueField R)) := by
        refine ⟨fun n => ?_⟩
        constructor
        · intro hn0
          have h1 : IsLocalRing.ResidueField.map f (n : IsLocalRing.ResidueField R) = 0 := by
            rw [map_natCast, ← map_natCast (IsLocalRing.residue B), hn0, map_zero]
          have hR0 : (n : IsLocalRing.ResidueField R) = 0 := hres_inj (by rwa [map_zero])
          exact (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) _ n).mp hR0
        · intro hdvd
          obtain ⟨k, rfl⟩ := hdvd
          have h0R : ((ringChar (IsLocalRing.ResidueField R) * k : ℕ) : R) = 0 :=
            (CharP.cast_eq_zero_iff R _ _).mpr ⟨k, rfl⟩
          rw [← map_natCast f, h0R, map_zero]
      exact CohenParamNorm.exists_coeffField_charP (ringChar (IsLocalRing.ResidueField R))
    · have : CharP (IsLocalRing.ResidueField R) 0 := h0 ▸ ringChar.charP _
      have hczR : CharZero (IsLocalRing.ResidueField R) :=
        CharP.charP_to_charZero (IsLocalRing.ResidueField R)
      have hczB : CharZero (IsLocalRing.ResidueField B) := by
        refine ⟨fun m n hmn => ?_⟩
        apply Nat.cast_injective (R := IsLocalRing.ResidueField R)
        apply hres_inj
        simpa using hmn
      exact CohenParamNorm.exists_coeffField_charZero
  obtain ⟨s, hs⟩ := hcoeff
  obtain ⟨hAlg, hfin, hinj, hΦX⟩ :=
    CohenParamNorm.exists_finite_injective_powerSeries d hdimB s hs (f ∘ x) hradB
  exact ⟨IsLocalRing.ResidueField B, inferInstance, B, inferInstance, hAlg, f,
    hfin, hinj, fun i => (hΦX i).symm⟩
