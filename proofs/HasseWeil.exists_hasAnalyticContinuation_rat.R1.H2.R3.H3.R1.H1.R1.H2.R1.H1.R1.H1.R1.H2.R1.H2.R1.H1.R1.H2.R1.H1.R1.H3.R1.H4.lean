import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Frobenius in a common Galois extension

Embed the two number fields into a finite Galois compositum. Above
a uniform bound on ramification, Frobenius on the compositum gives
the required residue congruences on both fields. In the reverse
direction, extend the given prime and use trivial inertia downstairs
to force the desired restriction. The action on a cube root of unity
also computes the quadratic character at that prime.
-/

namespace OctFrobenius

open Ideal NumberField
open scoped Classical Pointwise

private theorem commonField (L E : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Field E] [NumberField E] [IsGalois ℚ E] :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      Nonempty (L →ₐ[ℚ] F) ∧ Nonempty (E →ₐ[ℚ] F) := by
  let i : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let j : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  haveI : FiniteDimensional ℚ i.fieldRange := i.toLinearMap.finiteDimensional_range
  haveI : FiniteDimensional ℚ j.fieldRange := j.toLinearMap.finiteDimensional_range
  have hi : Normal ℚ i.fieldRange := Normal.of_algEquiv i.equivFieldRange
  have hj : Normal ℚ j.fieldRange := Normal.of_algEquiv j.equivFieldRange
  let F := i.fieldRange ⊔ j.fieldRange
  haveI : NumberField F := ⟨⟩
  haveI : Normal ℚ F := @IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) _ _ _ i.fieldRange j.fieldRange hi hj
  haveI : IsGalois ℚ F := ⟨⟩
  let a : L →ₐ[ℚ] F :=
    (IntermediateField.inclusion (show i.fieldRange ≤ F from le_sup_left)).comp
      i.equivFieldRange.toAlgHom
  let b : E →ₐ[ℚ] F :=
    (IntermediateField.inclusion (show j.fieldRange ≤ F from le_sup_right)).comp
      j.equivFieldRange.toAlgHom
  exact ⟨F, inferInstance, inferInstance, inferInstance, ⟨a⟩, ⟨b⟩⟩

private lemma invariant (A : Type) [Field A] [NumberField A] [IsGalois ℚ A] :
    Algebra.IsInvariant ℤ (𝓞 A) Gal(A/ℚ) := by
  refine ⟨fun x hx => ?_⟩
  have fixed (s : Gal(A/ℚ)) : s (x : A) = (x : A) :=
    congrArg (algebraMap (𝓞 A) A) (hx s)
  obtain ⟨q,hq⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x : A)).mpr fixed
  have hint : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ A).injective).mp
    rw [hq]
    exact RingOfIntegers.isIntegral_coe x
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply ℤ ℚ A, hn]
  exact hq

section

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

private theorem restrict (A : Type) [Field A] [NumberField A] [Algebra L A] [IsScalarTower ℚ L A]
    {s : Gal(A/ℚ)} {P : Ideal (𝓞 A)} (h : IsArithFrobAt ℤ s P) :
    IsArithFrobAt ℤ (s.restrictNormal L) (P.under (𝓞 L)) := by
  intro x
  have he : algebraMap (𝓞 L) (𝓞 A) (s.restrictNormal L • x) =
      s • algebraMap (𝓞 L) (𝓞 A) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes s L (x : L))
  change s.restrictNormal L • x - x ^ Nat.card (ℤ ⧸ (P.under (𝓞 L)).under ℤ) ∈ P.under (𝓞 L)
  rw [Ideal.under_under, Ideal.mem_under, map_sub, map_pow, he]
  exact h _

private lemma moved {s : Gal(L/ℚ)} (hs : s ≠ 1) : ∃ x : 𝓞 L, s • x ≠ x := by
  by_contra! h
  apply hs
  ext z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (K := L) z
  have fix (a : 𝓞 L) : s (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a :=
    congrArg (algebraMap (𝓞 L) L) (h a)
  rw [map_div₀, fix, fix, AlgEquiv.one_apply]

private theorem unramified :
    ∃ b : ℕ, ∀ l > b, ∀ (Q : Ideal (𝓞 L)) [Q.LiesOver (span {(l:ℤ)})],
      ∀ s ∈ Q.inertia Gal(L/ℚ), s = 1 := by
  classical
  let H := {s : Gal(L/ℚ) // s ≠ 1}
  letI : Fintype H := Fintype.ofFinite H
  choose x hx using fun s : H => moved L s.property
  let N (s : H) := Ideal.absNorm (span {s.val • x s - x s})
  have pos (s : H) : 0 < N s := by
    apply Nat.pos_of_ne_zero
    unfold N
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx s
  refine ⟨Finset.univ.sup N, ?_⟩
  intro l hl Q hQ s hs
  by_contra h
  let g : H := ⟨s,h⟩
  have hdiv : l ∣ Ideal.absNorm Q := by
    have h' := Int.absNorm_under_dvd_absNorm Q
    rw [← Q.over_def (span {(l:ℤ)})] at h'
    simpa using h'
  have hd : Ideal.absNorm Q ∣ N g := by
    apply Ideal.absNorm_dvd_absNorm_of_le
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hs (x g))
  exact (not_le.mpr hl) ((Nat.le_of_dvd (pos g) (hdiv.trans hd)).trans
    (Finset.le_sup (f := N) (Finset.mem_univ g)))

end

private def Occurs {L : Type} [Field L] [NumberField L] (p : ℕ) (σ : Gal(L/ℚ)) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver (span {(p : ℤ)}) ∧ IsArithFrobAt ℤ σ Q

private def Visible {L : Type} [Field L] [NumberField L] (p : ℕ) (σ : Gal(L/ℚ)) : Prop :=
  ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ ((p : ℤ) : 𝓞 L) ∈ P ∧
    (∀ τ : Gal(L/ℚ), (∀ x : 𝓞 L,
      ∃ y : 𝓞 L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
    (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P)

section

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
  (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  [Algebra L F] [IsScalarTower ℚ L F]

private theorem below {p : ℕ} (hp : p.Prime) (g : Gal(F/ℚ))
    (Q : Ideal (𝓞 F)) [Q.IsMaximal] [Q.LiesOver (span {(p : ℤ)})]
    (hg : IsArithFrobAt ℤ g Q) : Occurs p (g.restrictNormal L) := by
  haveI : (span {(p : ℤ)}).IsMaximal := (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton
  exact ⟨Q.under (𝓞 L), Ideal.IsMaximal.of_liesOver_isMaximal _ (span {(p : ℤ)}),
    inferInstance, restrict L F hg⟩

private theorem visible {p : ℕ} (hp : p.Prime)
    (hu : ∀ (P : Ideal (𝓞 L)) [P.LiesOver (span {(p : ℤ)})],
      ∀ s ∈ P.inertia Gal(L/ℚ), s = 1)
    (σ : Gal(L/ℚ)) (ho : Occurs p σ) : Visible p σ := by
  obtain ⟨P, hP, hpP, hσ⟩ := ho
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · exact (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mp hpP
  · intro τ hτ
    apply hu P τ
    intro x
    obtain ⟨y, he, hy⟩ := hτ x
    have he' : y = τ • x := RingOfIntegers.ext he
    rwa [he'] at hy
  · intro x
    refine ⟨σ • x, rfl, ?_⟩
    have hx := hσ x
    rw [← P.over_def (span {(p : ℤ)}), Int.card_ideal_quot] at hx
    exact hx

private theorem above {p : ℕ} (hp : p.Prime) (σ : Gal(L/ℚ)) (ho : Visible p σ) :
    ∃ g : Gal(F/ℚ), g.restrictNormal L = σ ∧ Occurs p g := by
  obtain ⟨P, hP, hpP, hunr, hσ⟩ := ho
  haveI : P.LiesOver (span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hpP
  have hs : IsArithFrobAt ℤ σ P := by
    intro x
    obtain ⟨y, he, hy⟩ := hσ x
    have he' : y = σ • x := RingOfIntegers.ext he
    rw [← P.over_def (span {(p : ℤ)}), Int.card_ideal_quot]
    rw [he'] at hy
    exact hy
  haveI : FaithfulSMul (𝓞 L) (𝓞 F) := FaithfulSMul.tower_bot (𝓞 L) (𝓞 F) F
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) P
  haveI : Algebra.IsInvariant ℤ (𝓞 F) Gal(F/ℚ) := invariant F
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(F/ℚ) Q
  have hres := restrict L F hg
  rw [← Q.over_def P] at hres
  have hk := IsArithFrobAt.mul_inv_mem_inertia hres hs
  have he : g.restrictNormal L * σ⁻¹ = 1 :=
    hunr _ (fun x => ⟨(g.restrictNormal L * σ⁻¹) • x, rfl, hk x⟩)
  exact ⟨g, mul_inv_eq_one.mp he, Q, hQ, Ideal.LiesOver.trans Q P _, hg⟩

end

set_option maxHeartbeats 600000 in
private theorem quadratic (L : Subfield ℂ) [NumberField L] (δ : Gal(L/ℚ) → ℂ)
    (hd : ∃ hs : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ g : Gal(L/ℚ), (g ⟨Complex.I * (Real.sqrt 3 : ℂ), hs⟩ : ℂ) =
        δ g * (Complex.I * (Real.sqrt 3 : ℂ)))
    {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (σ : Gal(L/ℚ)) (ho : Occurs p σ) :
    δ σ = if p % 3 = 1 then (1 : ℂ) else -1 := by
  obtain ⟨P, hP, hpP, hσ⟩ := ho
  obtain ⟨hs, hsδ⟩ := hd
  let u : L := ⟨Complex.I * (Real.sqrt 3 : ℂ), hs⟩
  have hu : u ^ 2 = -3 := by
    apply L.subtype.injective
    rw [map_pow, map_neg, map_ofNat]
    change (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  let z := (u - 1) / 2
  have hz : z ^ 2 + z + 1 = 0 := by
    unfold z
    linear_combination (1 / 4) * hu
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hint : IsIntegral ℤ z :=
    IsIntegral.of_pow (by decide : 0 < 3) (by rw [hz3]; exact isIntegral_one)
  let Z : 𝓞 L := ⟨z, hint⟩
  have hZ : Z ^ 3 = 1 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 L) L (Z ^ 3) = algebraMap (𝓞 L) L 1
    rw [map_pow, map_one]
    exact hz3
  have hnot : ((3 : ℕ) : 𝓞 L) ∉ P := by
    intro h
    have hmem : ((3 : ℕ) : ℤ) ∈ span {(p : ℤ)} := by
      apply (P.mem_of_liesOver (span {(p : ℤ)}) _).mpr
      simpa using h
    rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hmem
    exact (not_le.mpr hp3) (Nat.le_of_dvd (by decide) hmem)
  have he : σ z = z ^ (p % 3) := by
    have hF := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ hZ hnot
    rw [← P.over_def (span {(p : ℤ)}), Int.card_ideal_quot] at hF
    have hF' := congrArg (algebraMap (𝓞 L) L) hF
    rw [map_pow] at hF'
    change σ z = z ^ p at hF'
    rw [hF']
    conv_lhs => rw [← Nat.mod_add_div p 3]
    rw [pow_add, pow_mul, hz3, one_pow, mul_one]
  have hn : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hu' : u = 2 * z + 1 := by unfold z; ring
  have hmap := congrArg σ hu'
  rw [map_add, map_mul, map_ofNat, map_one, he] at hmap
  have hsign : σ u = if p % 3 = 1 then u else -u := by
    by_cases h : p % 3 = 1
    · rw [h, pow_one] at hmap
      rw [if_pos h, hmap, ← hu']
    · rw [show p % 3 = 2 by omega] at hmap
      rw [if_neg h, hmap]
      linear_combination 2 * hz + hu'
  have hne : (u : ℂ) ≠ 0 := by
    intro h
    have : u = 0 := Subtype.ext h
    rw [this] at hu
    norm_num at hu
  have hd' : (σ u : ℂ) = δ σ * (u : ℂ) := hsδ σ
  apply mul_right_cancel₀ hne
  rw [← hd', hsign]
  split <;> simp

end OctFrobenius

open NumberField OctFrobenius

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro L _ _ δ hd
  letI : NumberField L := ⟨⟩
  obtain ⟨b, hu⟩ := unramified L
  refine ⟨b + 3,?_⟩
  intro E _ _ _
  obtain ⟨F, _, _, _, ⟨i⟩, ⟨j⟩⟩ := commonField L E
  letI : Algebra L F := i.toRingHom.toAlgebra
  letI : Algebra E F := j.toRingHom.toAlgebra
  letI : IsScalarTower ℚ L F := IsScalarTower.of_algHom i
  letI : IsScalarTower ℚ E F := IsScalarTower.of_algHom j
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    AlgEquiv.restrictNormalHom L, AlgEquiv.restrictNormalHom E,
    fun σ => ⟨σ.liftNormal F, σ.restrict_liftNormal F⟩, ?_⟩
  intro p hp hbig
  constructor
  · intro τ Q hQ hover hfrob
    have hL := below L F hp τ Q hfrob
    exact ⟨visible L hp (hu p (by omega)) _ hL, below E F hp τ Q hfrob,
      quadratic L δ hd hp (by omega) _ hL⟩
  · intro σ hσ
    obtain ⟨τ, hτ, Q, hQ, hover, hfrob⟩ := above L F hp σ hσ
    exact ⟨τ, hτ, below E F hp τ Q hfrob⟩
