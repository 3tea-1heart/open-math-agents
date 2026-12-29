import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59eb6e6239809a8f55d53daa84d064452f3f50d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_TaylorWiles_Primes.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_BadPrimes.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_stabilizer_eq_zpowers_arithFrobAt.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_ncard_degreeOne_primesOver_under.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.

-- In a quadratic field with a real embedding, both embeddings are real.
-- Complex conjugation thus gives a split Frobenius, and evaluating at
-- the two conjugate primes recovers the sign of the character pair.

namespace FrobeniusDensity

open NumberField Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

abbrev ratPrimeIdeal (ℓ : ℕ) : Ideal ℤ := Ideal.span {(ℓ : ℤ)}

theorem ratPrimeIdeal_ne_bot {ℓ : ℕ} (hℓ : ℓ.Prime) : ratPrimeIdeal ℓ ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast hℓ.ne_zero

instance isMaximal_ratPrimeIdeal (ℓ : ℕ) [Fact ℓ.Prime] : (ratPrimeIdeal ℓ).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Fact.out).irreducible

variable {L}

omit [IsGalois ℚ L] in

theorem finite_quotient_of_ne_bot {Q : Ideal (𝓞 L)} (hQ : Q ≠ ⊥) : Finite (𝓞 L ⧸ Q) :=
  Ring.HasFiniteQuotients.finiteQuotient hQ

omit [IsGalois ℚ L] in

theorem ne_bot_of_liesOver_ratPrimeIdeal {ℓ : ℕ} (hℓ : ℓ.Prime) {Q : Ideal (𝓞 L)}
    [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] : Q ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hℓ) Q

variable (L)

theorem card_quotient_ratPrimeIdeal (ℓ : ℕ) :
    Nat.card (ℤ ⧸ ratPrimeIdeal ℓ) = ℓ := by
  rw [ratPrimeIdeal, Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv, Nat.card_zmod]

theorem card_quotient_under_int {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (Q : Ideal (𝓞 L)) [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
  rw [← Q.over_def (ratPrimeIdeal ℓ), card_quotient_ratPrimeIdeal]

end FrobeniusDensity

section

open NumberField Ideal
open scoped Pointwise
local instance (priority := 1001) integralAction {L : Type*} [Field L] [NumberField L]
    {G : Type*} [Group G] [MulSemiringAction G L] : MulSemiringAction G (𝓞 L) :=
  NumberField.RingOfIntegers.instMulSemiringAction L
noncomputable section
local instance residueFieldAt {R : Type*} [CommRing R]
    (I : Ideal R) [I.IsMaximal] : Field (R ⧸ I) := Ideal.Quotient.field I

section OrderBound

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

open Polynomial in
private theorem card_le_of_forall_pow_eq {K : Type*} [CommRing K] [IsDomain K] [Finite K]
    {n : ℕ} (hn : 1 < n) (h : ∀ x : K, x ^ n = x) : Nat.card K ≤ n := by
  cases nonempty_fintype K
  have hdeg : (X ^ n - X : K[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have hne : (X ^ n - X : K[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hdeg]
  refine card_le_degree_of_subset_roots fun x _ ↦ ?_
  rw [mem_roots hne]
  simp [Polynomial.IsRoot, h x]

private theorem IsArithFrobAt.mk_pow_smul' {σ : G} {Q : Ideal S} (h : IsArithFrobAt R σ Q)
    (m : ℕ) (x : S) :
    Ideal.Quotient.mk Q (σ ^ m • x) =
      Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ m • x)) =
        Ideal.Quotient.mk Q (σ ^ m • x) ^ Nat.card (R ⧸ Q.under R) := by
      rw [← map_pow, Ideal.Quotient.eq]
      exact h (σ ^ m • x)
    rw [pow_succ' σ m, mul_smul, h1, ih, ← pow_mul, pow_succ]

private theorem IsArithFrobAt.card_quotient_le_pow' {σ : G} {Q : Ideal S} [Q.IsPrime]
    [Finite (S ⧸ Q)] (h : IsArithFrobAt R σ Q) {m : ℕ} (hm : m ≠ 0) (hσ : σ ^ m = 1) :
    Nat.card (S ⧸ Q) ≤ Nat.card (R ⧸ Q.under R) ^ m := by
  have hq : 1 < Nat.card (R ⧸ Q.under R) := by
    have h1 : Finite (R ⧸ Q.under R) := h.finite_quotient
    have h2 : (Q.under R).IsPrime := Ideal.IsPrime.comap _
    have h3 : Nontrivial (R ⧸ Q.under R) := Ideal.Quotient.nontrivial_iff.mpr h2.ne_top
    exact Finite.one_lt_card
  refine card_le_of_forall_pow_eq (Nat.one_lt_pow hm hq) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← IsArithFrobAt.mk_pow_smul' h m x, hσ, one_smul]

end OrderBound

namespace FrobeniusDensity
open FrobeniusDensity

private theorem isSeparable_residue' {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Algebra.IsSeparable (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  haveI : Finite (ℤ ⧸ ratPrimeIdeal ℓ) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimeIdeal_ne_bot hℓ)
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hQbot
  haveI : (ratPrimeIdeal ℓ).IsMaximal := isMaximal_ratPrimeIdeal ℓ
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.stabilizer_eq_zpowers_arithFrobAt
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (FrobeniusDensity.ratPrimeIdeal ℓ)] (hinertia : Q.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    haveI : Finite ((𝓞 L) ⧸ Q) :=
      FrobeniusDensity.finite_quotient_of_ne_bot
        (FrobeniusDensity.ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    MulAction.stabilizer (L ≃ₐ[ℚ] L) Q
      = Subgroup.zpowers (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hQbot
  haveI : (ratPrimeIdeal ℓ).IsMaximal := isMaximal_ratPrimeIdeal ℓ
  haveI : Finite (ℤ ⧸ ratPrimeIdeal ℓ) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimeIdeal_ne_bot hℓ)
  haveI := isSeparable_residue' (L := L) hℓ Q
  have hfrob : IsArithFrobAt ℤ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) Q :=
    IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  have hle : Subgroup.zpowers (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)
      ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q :=
    Subgroup.zpowers_le.mpr hfrob.mem_stabilizer
  have hcard : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q)
      = Module.finrank (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q) := by
    rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (ratPrimeIdeal ℓ) Q, hinertia]
    simp [Ideal.inertiaDeg_eq_of_isMaximal (ratPrimeIdeal ℓ) Q]
  have hord : Module.finrank (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q)
      ≤ orderOf (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) := by
    have hbound := IsArithFrobAt.card_quotient_le_pow' hfrob
      (orderOf_pos (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)).ne' (pow_orderOf_eq_one _)
    rw [card_quotient_under_int (ℓ := ℓ) Q, Module.natCard_eq_pow_finrank
      (K := ℤ ⧸ ratPrimeIdeal ℓ) (V := (𝓞 L) ⧸ Q), card_quotient_ratPrimeIdeal] at hbound
    exact (Nat.pow_le_pow_iff_right hℓ.one_lt).mp hbound
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_zpowers]
  exact hord

namespace FrobeniusDensity
open FrobeniusDensity

variable {L : Type*} [Field L] [NumberField L]

variable {H : Subgroup (L ≃ₐ[ℚ] L)} {E : IntermediateField ℚ L} [IsGaloisGroup H E L]

scoped instance : SMulCommClass H (𝓞 E) (𝓞 L) := IsGaloisGroup.commutes

private theorem split_norm [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal p)]
    {σ : L ≃ₐ[ℚ] L} (hσ : IsArithFrobAt ℤ σ Q) (hm : σ ∈ H) :
    absNorm (Q.under (𝓞 E)) = p := by
  haveI hq : (Q.under (𝓞 E)).LiesOver (ratPrimeIdeal p) := Ideal.LiesOver.tower_bot Q _ _
  have hn : Q.under (𝓞 E) ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hp) _
  haveI : Finite ((𝓞 E) ⧸ Q.under (𝓞 E)) := finite_quotient_of_ne_bot hn
  apply le_antisymm
  · change Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) ≤ p
    apply card_le_of_forall_pow_eq hp.one_lt
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_comap]
    have hfix : (MulSemiringAction.toAlgHom ℤ (𝓞 L) σ) (algebraMap (𝓞 E) (𝓞 L) x)
        = algebraMap (𝓞 E) (𝓞 L) x := smul_algebraMap (⟨σ, hm⟩ : H) x
    have hcong := hσ (algebraMap (𝓞 E) (𝓞 L) x)
    rw [card_quotient_under_int (ℓ := p) Q, hfix] at hcong
    simpa using hcong
  · rw [← Ideal.pow_inertiaDeg p (Q.under (𝓞 E))]
    exact Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p ((Q.under (𝓞 E)).inertiaDeg_pos ℤ).ne')

private theorem same_norm {K : Type*} [Field K] [NumberField K] {A B : Ideal (𝓞 K)}
    (h : A ≤ B) (he : absNorm A = absNorm B) (hn : absNorm A ≠ 0) : A = B := by
  obtain ⟨U, hu⟩ := Ideal.dvd_iff_le.mpr h
  have hb : absNorm B ≠ 0 := by rw [← he]; exact hn
  have hone : absNorm U = 1 := by
    apply mul_left_cancel₀ hb
    rw [← map_mul, ← hu, mul_one, he]
  rw [hu, Ideal.absNorm_eq_one_iff.mp hone, ← Ideal.one_eq_top, mul_one]

end FrobeniusDensity

open FrobeniusDensity

set_option maxHeartbeats 1500000 in
private theorem split_symbol :
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    r ∉ H →
    let K := IntermediateField.fixedField H
    Module.finrank ℚ K = 2 → ∀ (p : ℕ), p.Prime →
    ∀ ψ : Ideal (𝓞 K) →* ℂ,
      (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        let J := Q.under (𝓞 K)
        ∀ h : H, (∀ x : 𝓞 L, h.val • x - x ^ absNorm J ∈ Q) →
          ψ J = χ h) →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        Q.inertia (L ≃ₐ[ℚ] L) = ⊥ →
        ∀ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ Q →
        let D := span {(p : 𝓞 K)}
        ∀ h : σ ∈ H, ψ D = χ ⟨σ,h⟩ * χ (MulAut.conjNormal r (⟨σ,h⟩ : H)) := by
  intro L _ _ _ H _ r χ hr K hK p hp ψ hψ Q hQ hq hI σ hσ D h
  haveI : IsGaloisGroup H K L := IsGaloisGroup.subgroup (L ≃ₐ[ℚ] L) ℚ L H
  haveI : IsGaloisGroup H (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 K) (𝓞 L) K L
  have hQ0 : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hp
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQ0
  have hd : absNorm D = p^2 := by
    change absNorm (Ideal.span {(p : 𝓞 K)}) = p^2
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hK]
  have hd0 : absNorm D ≠ 0 := by rw [hd]; exact pow_ne_zero _ hp.ne_zero
  have above (J : Ideal (𝓞 K)) [J.LiesOver (ratPrimeIdeal p)] : D ≤ J := by
    have hm : (p : ℤ) ∈ J.under ℤ := by
      rw [← J.over_def (ratPrimeIdeal p)]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at hm
    change Ideal.span {(p : 𝓞 K)} ≤ J
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [map_natCast] using hm
  have symbol (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (ratPrimeIdeal p)]
      (y : H) (hy : IsArithFrobAt ℤ y.val P) (hn : absNorm (P.under (𝓞 K)) = p) :
      ψ (P.under (𝓞 K)) = χ y := by
    refine hψ P y ?_
    intro x
    have he := hy x
    rw [card_quotient_under_int (ℓ := p) P] at he
    rw [hn]
    exact he
  let A := Q.under (𝓞 K)
  haveI hAq : A.LiesOver (ratPrimeIdeal p) := Ideal.LiesOver.tower_bot Q A _
  haveI hApr : A.IsPrime := inferInstanceAs ((Q.under (𝓞 K)).IsPrime)
  have hst : MulAction.stabilizer (L ≃ₐ[ℚ] L) Q ≤ H := by
    rw [stabilizer_eq_zpowers_arithFrobAt hp Q hI, Subgroup.zpowers_le]
    have he := (IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q).mul_inv_mem_inertia hσ
    rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at he
    rw [he]
    exact h
  let B := (r • Q).under (𝓞 K)
  haveI hBq : B.LiesOver (ratPrimeIdeal p) := Ideal.LiesOver.tower_bot (r • Q) B _
  haveI hBpr : B.IsPrime := inferInstanceAs (((r • Q).under (𝓞 K)).IsPrime)
  have hne : A ≠ B := by
    intro hab
    haveI : (r • Q).LiesOver A := ⟨hab⟩
    obtain ⟨u, hu⟩ := Ideal.exists_smul_eq_of_isGaloisGroup A Q (r • Q) H
    change u.val • Q = r • Q at hu
    have hm : u.val⁻¹ * r ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hu, inv_smul_smul]
    have hh := H.mul_mem u.property (hst hm)
    rw [mul_inv_cancel_left] at hh
    exact hr hh
  have hA : absNorm A = p := split_norm (E := K) (H := H) hp Q hσ h
  have hB : absNorm B = p :=
    split_norm (E := K) (H := H) hp (r • Q) (hσ.conj r)
      (MulAut.conjNormal r (⟨σ,h⟩ : H)).property
  have ma := hApr.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hp) A)
  have mb := hBpr.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hp) B)
  have hc : IsCoprime A B := Ideal.isCoprime_iff_sup_eq.mpr (ma.coprime_of_ne mb hne)
  have hle := Ideal.dvd_iff_le.mp
    (hc.mul_dvd (Ideal.dvd_iff_le.mpr (above A)) (Ideal.dvd_iff_le.mpr (above B)))
  have hprod : D = A * B := same_norm hle (by rw [hd, map_mul, hA, hB, pow_two]) hd0
  have hχA : ψ A = χ ⟨σ,h⟩ := symbol Q ⟨σ,h⟩ hσ hA
  have hχB : ψ B = χ (MulAut.conjNormal r (⟨σ,h⟩ : H)) :=
    symbol (r • Q) (MulAut.conjNormal r (⟨σ,h⟩ : H)) (hσ.conj r) hB
  rw [hprod, map_mul, hχA, hχB]

end

end

open NumberField

private theorem quadratic_real {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (he : Nonempty (K →+* ℝ)) : IsTotallyReal K := by
  classical
  obtain ⟨e⟩ := he
  have hr : ComplexEmbedding.IsReal (Complex.ofRealHom.comp e) := by
    apply ComplexEmbedding.isReal_iff.mpr
    apply RingHom.ext
    intro x
    exact Complex.conj_ofReal (e x)
  have hpos : 0 < InfinitePlace.nrRealPlaces K := by
    rw [← InfinitePlace.card_real_embeddings]
    exact Fintype.card_pos_iff.mpr ⟨⟨Complex.ofRealHom.comp e, hr⟩⟩
  apply nrComplexPlaces_eq_zero_iff.mp
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hK] at h
  omega

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro L _ _ H _ r χ hi hr hχ K N _ ψ hψ he p hp hd Q _ _ hI c hc hf
  have hK : Module.finrank ℚ K = 2 := by
    change Module.finrank ℚ (IntermediateField.fixedField H) = 2
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
    exact hi
  haveI : IsTotallyReal K := quadratic_real hK he
  have hm : c ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H,
      IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    apply Subtype.ext
    let w : K →+* ℂ := L.subtype.comp (algebraMap K L)
    have hw := IsTotallyReal.complexEmbedding_isReal w
    exact (hc z).trans (RingHom.congr_fun hw (⟨z, hz⟩ : K))
  have hn : ¬ p ∣ N := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr (h.trans hd))
  exact (split_symbol L H r χ hr hK p hp ψ (hψ p hp hn) Q hI c hf hm).trans
    (hχ ⟨c, hm⟩ hc)
