import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-
Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R2.H1`:
uniform bound on `∑ n < N, |E.LFunction n| / n^3` over any number field `K`, using the
trivial point count bound `|a_v| ≤ q + 1`, the local power-series bound `|c_k| ≤ (q + 2)^k`,
submultiplicativity under Dirichlet convolution, and the Euler product estimate `exp(8 * d)`.
-/

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R2.H1
-- Credit: @benfavre

noncomputable section

namespace OMA_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2_H1

open Filter Topology Set ArithmeticFunction IsDedekindDomain NumberField
open scoped WithZero

/- ### Part 1: Trivial point count bound over a finite field -/

private lemma eq_of_three_roots {κ : Type*} [Field κ] (W : WeierstrassCurve.Affine κ)
    (x y₁ y₂ y₃ : κ) (h₁ : W.Equation x y₁) (h₂ : W.Equation x y₂) (h₃ : W.Equation x y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) : y₂ = y₃ := by
  rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂ h₃
  have h12' : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x + W.a₃) = 0 := by linear_combination h₁ - h₂
  have h13' : (y₁ - y₃) * (y₁ + y₃ + W.a₁ * x + W.a₃) = 0 := by linear_combination h₁ - h₃
  have s12 : y₁ + y₂ + W.a₁ * x + W.a₃ = 0 :=
    (mul_eq_zero.mp h12').resolve_left (sub_ne_zero.mpr h12)
  have s13 : y₁ + y₃ + W.a₁ * x + W.a₃ = 0 :=
    (mul_eq_zero.mp h13').resolve_left (sub_ne_zero.mpr h13)
  linear_combination s12 - s13

private lemma card_fiber_le_two {κ : Type*} [Field κ] [Finite κ] (W : WeierstrassCurve.Affine κ)
    (x : κ) : Nat.card {y : κ // W.Nonsingular x y} ≤ 2 := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card]
  by_contra h
  push Not at h
  obtain ⟨a, -, b, -, c, -, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (show 2 < (Finset.univ : Finset {y : κ // W.Nonsingular x y}).card by
      rw [Finset.card_univ]; omega)
  have heq := eq_of_three_roots W x a.1 b.1 c.1 a.2.1 b.2.1 c.2.1
    (fun he => hab (Subtype.ext he)) (fun he => hac (Subtype.ext he))
  exact hbc (Subtype.ext heq)

private lemma card_point_le {κ : Type*} [Field κ] [Finite κ] (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point ≤ 2 * Nat.card κ + 1 := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let e : W.toAffine.Point ≃ Option (Σ x : κ, {y : κ // W.toAffine.Nonsingular x y}) :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨x, ⟨y, h⟩⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨x, ⟨y, h⟩⟩ => .some x y h
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | ⟨x, ⟨y, h⟩⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma,
    Nat.card_eq_fintype_card]
  have hsum : (∑ x : κ, Fintype.card {y : κ // W.toAffine.Nonsingular x y}) ≤ ∑ _x : κ, 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    simpa [Nat.card_eq_fintype_card] using card_fiber_le_two W.toAffine x
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/- ### Part 2: Tight local power series bound |c_k| ≤ (q + 2)^k -/

private lemma abs_coeff_invOfUnit_q_add_two {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1) (h1 : |P.coeff 1| ≤ (q : ℤ) + 1) (h2 : |P.coeff 2| ≤ (q : ℤ))
    (h3 : ∀ m, 3 ≤ m → P.coeff m = 0) :
    ∀ k : ℕ, |(PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff k| ≤ ((q : ℤ) + 2) ^ k := by
  let g : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  have hconst : PowerSeries.constantCoeff (P : PowerSeries ℤ) = (1 : ℤˣ) := by
    simp [Polynomial.constantCoeff_coe, h0]
  have hmul : (P : PowerSeries ℤ) * g = 1 := PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hconst
  have hg0 : g.coeff 0 = 1 := by
    have := congrArg (PowerSeries.coeff 0) hmul
    simpa [PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.constantCoeff_coe, h0] using this
  have hrec : ∀ k : ℕ, g.coeff (k + 1) =
      -(P.coeff 1 * g.coeff k + if k = 0 then 0 else P.coeff 2 * g.coeff (k - 1)) := by
    intro k
    have hcoeff := congrArg (PowerSeries.coeff (k + 1)) hmul
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (P : PowerSeries ℤ).coeff i * g.coeff j)] at hcoeff
    have hsum : ∑ i ∈ Finset.range (k + 2),
        (P : PowerSeries ℤ).coeff i * g.coeff (k + 1 - i) =
        g.coeff (k + 1) + P.coeff 1 * g.coeff k +
          if k = 0 then 0 else P.coeff 2 * g.coeff (k - 1) := by
      cases k with
      | zero =>
        simp [Finset.sum_range_succ, Polynomial.coeff_coe, h0]
      | succ m =>
        rw [Finset.sum_range_succ']
        simp only [Polynomial.coeff_coe, h0, one_mul, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [Finset.sum_range_succ']
        have hzero' : ∑ i ∈ Finset.range m, P.coeff (i + 1 + 1 + 1) *
            g.coeff (m - (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [h3 (i + 1 + 1 + 1) (by omega), zero_mul]
        rw [hzero']
        simp only [Nat.sub_zero, zero_add]
        ring
    rw [hsum] at hcoeff
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      change |g.coeff 0| ≤ ((q : ℤ) + 2) ^ 0
      rw [hg0]; norm_num
    | succ m =>
      change |g.coeff (m + 1)| ≤ ((q : ℤ) + 2) ^ (m + 1)
      rw [hrec m, abs_neg]
      cases m with
      | zero =>
        simp only [↓reduceIte, add_zero, hg0, mul_one, zero_add, pow_one]
        linarith
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have ih1 := ih (j + 1) (by omega)
        have ih0 := ih j (by omega)
        have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
        have hbase0 : (0 : ℤ) ≤ ((q : ℤ) + 2) ^ j := by positivity
        have htri : |P.coeff 1 * g.coeff (j + 1) + P.coeff 2 * g.coeff j| ≤
            |P.coeff 1| * |g.coeff (j + 1)| + |P.coeff 2| * |g.coeff j| := by
          simpa [abs_mul] using abs_add_le (P.coeff 1 * g.coeff (j + 1)) (P.coeff 2 * g.coeff j)
        have hb1 : |P.coeff 1| * |g.coeff (j + 1)| ≤ ((q : ℤ) + 1) * ((q : ℤ) + 2) ^ (j + 1) :=
          mul_le_mul h1 ih1 (abs_nonneg _) (by positivity)
        have hb2 : |P.coeff 2| * |g.coeff j| ≤ (q : ℤ) * ((q : ℤ) + 2) ^ j :=
          mul_le_mul h2 ih0 (abs_nonneg _) (by positivity)
        have hstep : ((q : ℤ) + 1) * ((q : ℤ) + 2) ^ (j + 1) + (q : ℤ) * ((q : ℤ) + 2) ^ j ≤
            ((q : ℤ) + 2) ^ (j + 2) := by
          have : ((q : ℤ) + 2) ^ (j + 2) -
              (((q : ℤ) + 1) * ((q : ℤ) + 2) ^ (j + 1) + (q : ℤ) * ((q : ℤ) + 2) ^ j) =
              2 * ((q : ℤ) + 2) ^ j := by ring
          linarith
        linarith

private lemma abs_localPowerSeries_coeff_le (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve F) :
    (W.localPowerSeries R).constantCoeff = 1 ∧
    ∀ k : ℕ, |(W.localPowerSeries R).coeff k| ≤
      ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 2) ^ k := by
  classical
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq : 2 ≤ q := by
    have h1 : 1 < q := Finite.one_lt_card
    omega
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  refine ⟨hconst, ?_⟩
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  set W' := W.minimal R
  set a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
  have ha : |a| ≤ (q : ℤ) + 1 := by
    have hpt : Nat.card (W'.reduction R).toAffine.Point ≤ 2 * q + 1 := card_point_le (W'.reduction R)
    have hpt' : (Nat.card (W'.reduction R).toAffine.Point : ℤ) ≤ 2 * (q : ℤ) + 1 := by
      exact_mod_cast hpt
    have h0 : (0 : ℤ) ≤ (Nat.card (W'.reduction R).toAffine.Point : ℤ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> dsimp [a] <;> omega
  split_ifs
  · apply abs_coeff_invOfUnit_q_add_two hq
    · simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, ha]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]
      simp [q]
    · intro m hm
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, show m ≠ 0 by omega, show 1 ≠ m by omega, show m ≠ 2 by omega]
  · apply abs_coeff_invOfUnit_q_add_two hq
    · simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    · intro m hm
      simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        show m ≠ 0 by omega, show 1 ≠ m by omega]
  · apply abs_coeff_invOfUnit_q_add_two hq
    · simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    · intro m hm
      simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        show m ≠ 0 by omega, show 1 ≠ m by omega]
  · apply abs_coeff_invOfUnit_q_add_two hq
    · simp
    · rw [Polynomial.coeff_one]; norm_num; omega
    · rw [Polynomial.coeff_one]; norm_num
    · intro m hm
      simp [Polynomial.coeff_one, show m ≠ 0 by omega]

/- ### Part 3: Residue field of adicCompletionIntegers and Northcott / primes above r -/

private lemma residueField_adicCompletionIntegers_equiv
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  let ψ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hker : RingHom.ker ψ = v.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, ψ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    have hmem_max : algebraMap (𝓞 K) (v.adicCompletionIntegers K) r ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔
        Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 := by
      unfold HeightOneSpectrum.adicCompletionIntegers
      rw [Valuation.mem_maximalIdeal_iff]
      rfl
    rw [hmem_max]
    have heq := (HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := K) v r).trans
      (HeightOneSpectrum.valuation_of_algebraMap v r)
    rw [show Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) = v.intValuation r from heq,
      HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (w - (x : v.adicCompletion K)) < 1} := by
      rw [isOpen_iff_mem_nhds]
      intro w hw
      rw [Valued.mem_nhds]
      refine ⟨1, fun u hu => ?_⟩
      change Valued.v (u - (x : v.adicCompletion K)) < 1
      have hu' : Valued.v (u - w) < 1 := by
        have h1 : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).restrict (u - w) < 1 := hu
        rwa [Valuation.restrict_lt_iff_lt_embedding, map_one] at h1
      have hsplit : u - (x : v.adicCompletion K) = (u - w) + (w - (x : v.adicCompletion K)) := by
        ring
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hu' hw)
    have hmem : (x : v.adicCompletion K) ∈
        {w : v.adicCompletion K | Valued.v (w - (x : v.adicCompletion K)) < 1} := by
      simp
    obtain ⟨y, hy⟩ := (v.denseRange_algebraMap K).exists_mem_open hopen ⟨_, hmem⟩
    have hy' : Valued.v (algebraMap K (v.adicCompletion K) y - (x : v.adicCompletion K)) < 1 := hy
    have hvx : Valued.v (x : v.adicCompletion K) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp x.2
    have hvy_comp : Valued.v (algebraMap K (v.adicCompletion K) y) ≤ 1 := by
      have hadd : algebraMap K (v.adicCompletion K) y =
          (algebraMap K (v.adicCompletion K) y - (x : v.adicCompletion K)) + (x : v.adicCompletion K) := by
        ring
      rw [hadd]
      exact (Valuation.map_add _ _ _).trans (max_le hy'.le hvx)
    have hvy : v.valuation K y ≤ 1 := by
      have heq := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v y
      exact heq ▸ hvy_comp
    have hy_mem : y ∈ v.valuationSubringAtPrime K := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hvy
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl
      (⟨y, hy_mem⟩ : v.valuationSubringAtPrime K)
    have habK : algebraMap (𝓞 K) K b * y = algebraMap (𝓞 K) K a := by
      have h2 : algebraMap (𝓞 K) (v.valuationSubringAtPrime K) b *
          (⟨y, hy_mem⟩ : v.valuationSubringAtPrime K) =
          algebraMap (𝓞 K) (v.valuationSubringAtPrime K) a := by
        rw [← hab]
        exact IsLocalization.mk'_spec' (v.valuationSubringAtPrime K) a b
      have h3 := congrArg (algebraMap (v.valuationSubringAtPrime K) K) h2
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h3
      exact h3
    have hb_not_mem : (b : 𝓞 K) ∉ v.asIdeal := b.2
    have : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hb_ne : Ideal.Quotient.mk v.asIdeal (b : 𝓞 K) ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 K, c * (b : 𝓞 K) - 1 ∈ v.asIdeal := by
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal (b : 𝓞 K))⁻¹
      refine ⟨c, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hc, inv_mul_cancel₀ hb_ne,
        sub_self]
    refine ⟨c * a, ?_⟩
    change IsLocalRing.residue (v.adicCompletionIntegers K)
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (c * a)) =
      IsLocalRing.residue (v.adicCompletionIntegers K) x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    have hmem_sub : algebraMap (𝓞 K) (v.adicCompletionIntegers K) (c * a) - x ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔
        Valued.v ((algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (c * a))) -
          (x : v.adicCompletion K)) < 1 := by
      unfold HeightOneSpectrum.adicCompletionIntegers
      rw [Valuation.mem_maximalIdeal_iff]
      rfl
    rw [hmem_sub]
    have hsplit : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (c * a)) - (x : v.adicCompletion K) =
        (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (c * a)) - algebraMap K (v.adicCompletion K) y) +
        (algebraMap K (v.adicCompletion K) y - (x : v.adicCompletion K)) := by ring
    rw [hsplit]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hy')
    rw [← map_sub]
    have heq := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K (c * a) - y)
    rw [show Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (c * a) - y)) =
        v.valuation K (algebraMap (𝓞 K) K (c * a) - y) from heq]
    have hbmul : algebraMap (𝓞 K) K (b : 𝓞 K) * (algebraMap (𝓞 K) K (c * a) - y) =
        algebraMap (𝓞 K) K (a * (c * (b : 𝓞 K) - 1)) := by
      rw [mul_sub, habK]
      simp only [map_mul, map_sub, map_one]
      ring
    have hvb : v.valuation K (algebraMap (𝓞 K) K (b : 𝓞 K)) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff]
      exact hb_not_mem
    have hvdiff : v.valuation K (algebraMap (𝓞 K) K (a * (c * (b : 𝓞 K) - 1))) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact v.asIdeal.mul_mem_left a hc
    have hmulv := congrArg (v.valuation K) hbmul
    rw [Valuation.map_mul, hvb, one_mul] at hmulv
    rwa [hmulv]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma finite_residueField_adicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  obtain ⟨e⟩ := residueField_adicCompletionIntegers_equiv v
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  exact Finite.of_equiv _ e.toEquiv

private lemma card_residueField_adicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  obtain ⟨e⟩ := residueField_adicCompletionIntegers_equiv v
  rw [← Nat.card_congr e.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
  rfl

private lemma dvd_span_of_prime_dvd_absNorm
    {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : r.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (h : r ∣ Ideal.absNorm v.asIdeal) :
    v.asIdeal ∣ Ideal.span {(r : 𝓞 K)} := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard : r ∣ Fintype.card (𝓞 K ⧸ v.asIdeal) := by
    rw [← Nat.card_eq_fintype_card]
    have habs : Ideal.absNorm v.asIdeal = Nat.card (𝓞 K ⧸ v.asIdeal) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]; rfl
    rwa [← habs]
  obtain ⟨p, _⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  obtain ⟨k, hp, hpk⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) p
  have hrp : r = p := by
    rw [hpk] at hcard
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hcard)
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast, hrp, CharP.cast_eq_zero]

private lemma card_primes_above_le {K : Type*} [Field K] [NumberField K]
    {r : ℕ} (hr : r.Prime) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∈ s, r ∣ Ideal.absNorm v.asIdeal) :
    s.card ≤ Module.finrank ℚ K := by
  have hne : Ideal.span {(r : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact hr.ne_zero
  have hdvd : (∏ v ∈ s, v.asIdeal) ∣ Ideal.span {(r : 𝓞 K)} := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have ha_dvd := dvd_span_of_prime_dvd_absNorm hr a (hs a (Finset.mem_insert_self a t))
      have ht_dvd := ih (fun v hv => hs v (Finset.mem_insert_of_mem hv))
      refine IsCoprime.mul_dvd ?_ ha_dvd ht_dvd
      refine IsCoprime.prod_right fun b hb => ?_
      have : a.asIdeal.IsMaximal := a.isMaximal
      have : b.asIdeal.IsMaximal := b.isMaximal
      have hne_ab : a.asIdeal ≠ b.asIdeal := fun h => ha (by
        have : a = b := HeightOneSpectrum.ext h
        rwa [this])
      exact Ideal.isCoprime_iff_sup_eq.mpr (a.isMaximal.coprime_of_ne b.isMaximal hne_ab)
  have hnorm_le : Ideal.absNorm (∏ v ∈ s, v.asIdeal) ≤ Ideal.absNorm (Ideal.span {(r : 𝓞 K)}) := by
    obtain ⟨J, hJ⟩ := hdvd
    rw [hJ, map_mul]
    have hJpos : 0 < Ideal.absNorm J := by
      rw [Nat.pos_iff_ne_zero, Ideal.absNorm_ne_zero_iff]
      have hJne : J ≠ ⊥ := by
        rintro rfl
        rw [Ideal.mul_bot] at hJ
        exact hne hJ
      exact J.finiteQuotientOfFreeOfNeBot hJne
    exact Nat.le_mul_of_pos_right _ hJpos
  rw [map_prod] at hnorm_le
  have hspan : Ideal.absNorm (Ideal.span {(r : 𝓞 K)}) = r ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast,
      NumberField.RingOfIntegers.rank K]
  have hpow : r ^ s.card ≤ ∏ v ∈ s, Ideal.absNorm v.asIdeal := by
    calc r ^ s.card = ∏ _v ∈ s, r := by simp
      _ ≤ ∏ v ∈ s, Ideal.absNorm v.asIdeal := by
        refine Finset.prod_le_prod' fun v hv => ?_
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by
          have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega)) (hs v hv)
  have hle : r ^ s.card ≤ r ^ Module.finrank ℚ K := hpow.trans (hnorm_le.trans_eq hspan)
  exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hle

private lemma northcott_absNorm (K : Type*) [Field K] [NumberField K] :
    Northcott (fun v : HeightOneSpectrum (𝓞 K) => Ideal.absNorm v.asIdeal) := by
  constructor
  intro B
  let M : ℕ := B.factorial
  have hM : 0 < M := Nat.factorial_pos B
  have hne : Ideal.span {(M : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact hM.ne'
  have hsub : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ B} ⊆
      {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(M : 𝓞 K)}} := by
    intro v hv
    have hpos : 0 < Ideal.absNorm v.asIdeal := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega
    have hdvdM : Ideal.absNorm v.asIdeal ∣ M := Nat.dvd_factorial hpos hv
    have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    have habs : Ideal.absNorm v.asIdeal = Fintype.card (𝓞 K ⧸ v.asIdeal) := by
      rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot,
        AddSubgroup.index_eq_card]
      rfl
    have hzero : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
      rw [habs, ← nsmul_one, card_nsmul_eq_zero]
    have hmem : (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ v.asIdeal := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    obtain ⟨t, ht⟩ := hdvdM
    change v.asIdeal ∣ Ideal.span {(M : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ht, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ hmem
  have hfin : {I : Ideal (𝓞 K) | I.IsPrime ∧ I ∣ Ideal.span {(M : 𝓞 K)}}.Finite := by
    refine (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(M : 𝓞 K)})).toFinset.finite_toSet.subset ?_
    intro I ⟨hIp, hIdvd⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    obtain ⟨q, hq, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne
      (Ideal.prime_of_isPrime (fun hbot => by
        rw [hbot, ← Ideal.zero_eq_bot, zero_dvd_iff, Ideal.zero_eq_bot] at hIdvd
        exact hne hIdvd) hIp).irreducible hIdvd
    rwa [associated_iff_eq.mp hq_assoc]
  refine (hfin.preimage (fun a _ b _ h => HeightOneSpectrum.ext h)).subset ?_
  intro v hv
  exact ⟨v.isPrime, hsub hv⟩

/- ### Part 4: Submultiplicativity and Real Analysis Euler Product Bound -/

private lemma sum_abs_div_cube_mul_le (h₁ h₂ : ArithmeticFunction ℤ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (|(h₁ * h₂) n| : ℝ) / (n : ℝ) ^ 3) ≤
      (∑ a ∈ Finset.range N, (|h₁ a| : ℝ) / (a : ℝ) ^ 3) *
      (∑ b ∈ Finset.range N, (|h₂ b| : ℝ) / (b : ℝ) ^ 3) := by
  have hstep : ∀ n ∈ Finset.range N,
      (|(h₁ * h₂) n| : ℝ) / (n : ℝ) ^ 3 ≤
      ∑ p ∈ n.divisorsAntidiagonal, ((|h₁ p.1| : ℝ) / (p.1 : ℝ) ^ 3) *
        ((|h₂ p.2| : ℝ) / (p.2 : ℝ) ^ 3) := by
    intro n _
    by_cases hn : n = 0
    · subst hn; simp
    rw [ArithmeticFunction.mul_apply]
    have habs : (|(∑ p ∈ n.divisorsAntidiagonal, h₁ p.1 * h₂ p.2 : ℤ)| : ℝ) ≤
        ∑ p ∈ n.divisorsAntidiagonal, (|h₁ p.1| : ℝ) * (|h₂ p.2| : ℝ) := by
      have hz : |∑ p ∈ n.divisorsAntidiagonal, h₁ p.1 * h₂ p.2| ≤
          ∑ p ∈ n.divisorsAntidiagonal, |h₁ p.1 * h₂ p.2| := Finset.abs_sum_le_sum_abs _ _
      have hr : (|∑ p ∈ n.divisorsAntidiagonal, h₁ p.1 * h₂ p.2| : ℝ) ≤
          ∑ p ∈ n.divisorsAntidiagonal, (|h₁ p.1 * h₂ p.2| : ℝ) := by exact_mod_cast hz
      simpa only [abs_mul, Int.cast_mul, Int.cast_abs, Int.cast_sum] using hr
    have hdiv := div_le_div_of_nonneg_right habs (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
    rw [Finset.sum_div] at hdiv
    simpa only [Int.cast_abs] using hdiv.trans_eq (Finset.sum_congr rfl fun p hp => by
      obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hcast : (n : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hmul.symm
      rw [hcast, mul_pow]
      ring)
  calc (∑ n ∈ Finset.range N, (|(h₁ * h₂) n| : ℝ) / (n : ℝ) ^ 3)
      ≤ ∑ n ∈ Finset.range N, ∑ p ∈ n.divisorsAntidiagonal,
          ((|h₁ p.1| : ℝ) / (p.1 : ℝ) ^ 3) * ((|h₂ p.2| : ℝ) / (p.2 : ℝ) ^ 3) :=
        Finset.sum_le_sum hstep
    _ = ∑ x ∈ (Finset.range N).sigma (fun n => n.divisorsAntidiagonal),
          ((|h₁ x.2.1| : ℝ) / (x.2.1 : ℝ) ^ 3) * ((|h₂ x.2.2| : ℝ) / (x.2.2 : ℝ) ^ 3) := by
        rw [Finset.sum_sigma]
    _ = ∑ p ∈ ((Finset.range N).sigma (fun n => n.divisorsAntidiagonal)).image (fun x => x.2),
          ((|h₁ p.1| : ℝ) / (p.1 : ℝ) ^ 3) * ((|h₂ p.2| : ℝ) / (p.2 : ℝ) ^ 3) := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        have hxm := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
        have hym := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
        dsimp only at hxy
        have h1 : x.1 = y.1 := by rw [← hxm, ← hym, hxy]
        cases x; cases y; simp only at h1 hxy; subst h1; subst hxy; rfl
    _ ≤ ∑ p ∈ (Finset.range N) ×ˢ (Finset.range N),
          ((|h₁ p.1| : ℝ) / (p.1 : ℝ) ^ 3) * ((|h₂ p.2| : ℝ) / (p.2 : ℝ) ^ 3) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        obtain ⟨⟨n, q⟩, hnq, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hn, hq⟩ := Finset.mem_sigma.mp hnq
        obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hq
        rw [Finset.mem_range] at hn
        have hq1_pos : 0 < q.1 := Nat.pos_of_ne_zero fun h => by
          rw [h, zero_mul] at hmul; exact hn0 hmul.symm
        have hq2_pos : 0 < q.2 := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hmul; exact hn0 hmul.symm
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right q.1 hq2_pos) (hmul.symm ▸ hn),
          lt_of_le_of_lt (Nat.le_mul_of_pos_left q.2 hq1_pos) (hmul.symm ▸ hn)⟩
    _ = (∑ a ∈ Finset.range N, (|h₁ a| : ℝ) / (a : ℝ) ^ 3) *
        (∑ b ∈ Finset.range N, (|h₂ b| : ℝ) / (b : ℝ) ^ 3) := by
        rw [Finset.sum_product]
        simp only [← Finset.sum_mul_sum]

private lemma sum_abs_div_cube_finsetProd_le {ι : Type*} (g : ι → ArithmeticFunction ℤ)
    (s : Finset ι) (N : ℕ) :
    (∑ n ∈ Finset.range N, (|(∏ i ∈ s, g i) n| : ℝ) / (n : ℝ) ^ 3) ≤
      ∏ i ∈ s, (∑ n ∈ Finset.range N, (|g i n| : ℝ) / (n : ℝ) ^ 3) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    by_cases hN : 1 < N
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hn1
        rw [ArithmeticFunction.one_apply_ne hn1]; simp
      · intro hnot; exact (hnot (Finset.mem_range.mpr hN)).elim
    · have h0 : ∑ n ∈ Finset.range N, (|(1 : ArithmeticFunction ℤ) n| : ℝ) / (n : ℝ) ^ 3 = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n = 0 := by
          rw [Finset.mem_range] at hn; omega
        subst hn0; simp
      rw [h0]; norm_num
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (sum_abs_div_cube_mul_le (g a) (∏ i ∈ t, g i) N).trans ?_
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)

private lemma sum_localEulerFactor_div_cube_le {q : ℕ} (hq : 2 ≤ q) (P : PowerSeries ℤ)
    (hP : ∀ k : ℕ, |P.coeff k| ≤ ((q : ℤ) + 2) ^ k) (N : ℕ) :
    (∑ n ∈ Finset.range N, (|ofPowerSeries q P n| : ℝ) / (n : ℝ) ^ 3) ≤
      Real.exp (2 * (((q : ℝ) + 2) / (q : ℝ) ^ 3)) := by
  have hq1 : 1 < q := by omega
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let x : ℝ := ((q : ℝ) + 2) / (q : ℝ) ^ 3
  have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hfact : (q : ℝ) ^ 3 - 2 * ((q : ℝ) + 2) =
        ((q : ℝ) - 2) * ((q : ℝ) ^ 2 + 2 * (q : ℝ) + 2) := by ring
    have hnn : 0 ≤ ((q : ℝ) - 2) * ((q : ℝ) ^ 2 + 2 * (q : ℝ) + 2) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hterm : ∀ n ∈ Finset.range N,
      (|ofPowerSeries q P n| : ℝ) / (n : ℝ) ^ 3 ≤
      if ∃ k < N, q ^ k = n then x ^ (Nat.log q n) else 0 := by
    intro n hn
    rw [ofPowerSeries_apply hq1]
    by_cases hpow : ∃ k : ℕ, q ^ k = n
    · obtain ⟨k, rfl⟩ := hpow
      have hkN : k < N := by
        have hlt : q ^ k < N := Finset.mem_range.mp hn
        have hk1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2q : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq k
        omega
      rw [if_pos ⟨k, hkN, rfl⟩, Nat.log_pow hq1, (Nat.pow_right_injective hq1).extend_apply]
      have hc : (|P.coeff k| : ℝ) ≤ ((q : ℝ) + 2) ^ k := by exact_mod_cast hP k
      calc (|P.coeff k| : ℝ) / ((q ^ k : ℕ) : ℝ) ^ 3
          ≤ ((q : ℝ) + 2) ^ k / ((q : ℝ) ^ 3) ^ k := by
            rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
            exact div_le_div_of_nonneg_right hc (by positivity)
        _ = x ^ k := by rw [← div_pow]
    · rw [Function.extend_apply' _ _ _ hpow, Pi.zero_apply]
      simp only [Int.cast_zero, abs_zero, zero_div]
      split_ifs <;> positivity
  have hsum_le : (∑ n ∈ Finset.range N, (|ofPowerSeries q P n| : ℝ) / (n : ℝ) ^ 3) ≤
      ∑ k ∈ Finset.range N, x ^ k := by
    calc (∑ n ∈ Finset.range N, (|ofPowerSeries q P n| : ℝ) / (n : ℝ) ^ 3)
        ≤ ∑ n ∈ Finset.range N, if ∃ k < N, q ^ k = n then x ^ (Nat.log q n) else 0 :=
          Finset.sum_le_sum hterm
      _ = ∑ n ∈ (Finset.range N).filter (fun n => ∃ k < N, q ^ k = n), x ^ (Nat.log q n) :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ n ∈ (Finset.range N).image (fun k => q ^ k), x ^ (Nat.log q n) := by
          have hsub : ((Finset.range N).filter fun n => ∃ k < N, q ^ k = n) ⊆
              (Finset.range N).image (fun k => q ^ k) := by
            intro n hn
            obtain ⟨-, k, hk, rfl⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range N, x ^ k := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hq1 h)]
          refine Finset.sum_congr rfl fun k _ => by rw [Nat.log_pow hq1]
  have hgeom : ∑ k ∈ Finset.range N, x ^ k ≤ 1 / (1 - x) := by
    rw [geom_sum_eq (by linarith)]
    have h1mx : 0 < 1 - x := by linarith
    have hrew : (x ^ N - 1) / (x - 1) = (1 - x ^ N) / (1 - x) := by
      have hxne : x - 1 ≠ 0 := by linarith
      field_simp [h1mx.ne', hxne]
      ring
    rw [hrew, div_le_div_iff_of_pos_right h1mx]
    have hxN : 0 ≤ x ^ N := pow_nonneg hx0 N
    linarith
  have hinv : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
    nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  exact hsum_le.trans (hgeom.trans (hinv.trans hexp))

private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  cases M with
  | zero => simp
  | succ k =>
    suffices h : ∀ j : ℕ, ∑ m ∈ Finset.Icc 1 (j + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / ((j + 1 : ℕ) : ℝ) by
      have hj := h k
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    intro j
    induction j with
    | zero => norm_num
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith

private lemma sum_abs_LFunction_div_cube_le {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (N : ℕ) :
    (∑ n ∈ Finset.range N, (|W.LFunction n| : ℝ) / (n : ℝ) ^ 3) ≤
      Real.exp (8 * (Module.finrank ℚ K : ℝ)) := by
  classical
  let g (v : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
    (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    finite_residueField_adicCompletionIntegers
  have hcard : ∀ v : HeightOneSpectrum (𝓞 K),
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal :=
    card_residueField_adicCompletionIntegers
  have : Northcott (fun v : HeightOneSpectrum (𝓞 K) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
    convert northcott_absNorm K using 1
    funext v; exact hcard v
  have hconst : ∀ v : HeightOneSpectrum (𝓞 K),
      ((W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)).constantCoeff = 1 :=
    fun v => (abs_localPowerSeries_coeff_le (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K))).1
  have hev_all : ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      ∀ n ∈ Finset.range N, (∏ v ∈ s, g v) n = W.LFunction n := by
    rw [Filter.eventually_all_finset]
    intro n _
    exact ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
      (fun v : HeightOneSpectrum (𝓞 K) =>
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
      (fun v => (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
      hconst n
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hev_all
  have hs' := hs s le_rfl
  have heq : (∑ n ∈ Finset.range N, (|W.LFunction n| : ℝ) / (n : ℝ) ^ 3) =
      ∑ n ∈ Finset.range N, (|(∏ v ∈ s, g v) n| : ℝ) / (n : ℝ) ^ 3 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hs' n hn]
  rw [heq]
  have hprod_le : (∑ n ∈ Finset.range N, (|(∏ v ∈ s, g v) n| : ℝ) / (n : ℝ) ^ 3) ≤
      ∏ v ∈ s, Real.exp (2 * (((Ideal.absNorm v.asIdeal : ℝ) + 2) / (Ideal.absNorm v.asIdeal : ℝ) ^ 3)) := by
    refine (sum_abs_div_cube_finsetProd_le g s N).trans ?_
    refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun v _ => ?_
    have hq : 2 ≤ Ideal.absNorm v.asIdeal := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega
    have hP := (abs_localPowerSeries_coeff_le (v.adicCompletionIntegers K)
      (W.baseChange (v.adicCompletion K))).2
    rw [hcard v] at hP
    dsimp [g, WeierstrassCurve.localEulerFactor]
    rw [hcard v]
    exact sum_localEulerFactor_div_cube_le hq _ hP N
  rw [← Real.exp_sum] at hprod_le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  let mf (v : HeightOneSpectrum (𝓞 K)) : ℕ := (Ideal.absNorm v.asIdeal).minFac
  let P : Finset ℕ := s.image mf
  have hmf_prime : ∀ v ∈ s, (mf v).Prime := fun v _ =>
    Nat.minFac_prime (by have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega)
  have hmf_dvd : ∀ v ∈ s, mf v ∣ Ideal.absNorm v.asIdeal := fun v _ => Nat.minFac_dvd _
  have hterm_le : ∀ v ∈ s,
      2 * (((Ideal.absNorm v.asIdeal : ℝ) + 2) / (Ideal.absNorm v.asIdeal : ℝ) ^ 3) ≤
      4 / (mf v : ℝ) ^ 2 := by
    intro v hv
    have hq2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm v; exact_mod_cast (show 2 ≤ _ by omega)
    have hmp : (0 : ℝ) < (mf v : ℝ) := by exact_mod_cast (hmf_prime v hv).pos
    have hle_q : (mf v : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      have hpos : 0 < Ideal.absNorm v.asIdeal := by
        have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega
      exact_mod_cast Nat.le_of_dvd hpos (hmf_dvd v hv)
    have h1 : 2 * (((Ideal.absNorm v.asIdeal : ℝ) + 2) / (Ideal.absNorm v.asIdeal : ℝ) ^ 3) ≤
        4 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 4 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 ≤ 4 / (mf v : ℝ) ^ 2 := by
      gcongr
    exact h1.trans h2
  calc ∑ v ∈ s, 2 * (((Ideal.absNorm v.asIdeal : ℝ) + 2) / (Ideal.absNorm v.asIdeal : ℝ) ^ 3)
      ≤ ∑ v ∈ s, (4 : ℝ) / (mf v : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
    _ = ∑ p ∈ P, ∑ v ∈ s with mf v = p, (4 : ℝ) / (mf v : ℝ) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem mf hv)]
    _ ≤ ∑ p ∈ P, (Module.finrank ℚ K : ℝ) * ((4 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hp
        have hprime := hmf_prime v₀ hv₀
        have hcard_fib : (s.filter fun v => mf v = mf v₀).card ≤ Module.finrank ℚ K := by
          refine card_primes_above_le hprime _ fun v hv => ?_
          obtain ⟨hvs, hveq⟩ := Finset.mem_filter.mp hv
          rw [← hveq]
          exact hmf_dvd v hvs
        have hcongr : ∑ v ∈ s with mf v = mf v₀, (4 : ℝ) / (mf v : ℝ) ^ 2 =
            ((s.filter fun v => mf v = mf v₀).card : ℝ) * ((4 : ℝ) / (mf v₀ : ℝ) ^ 2) := by
          rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
          simp [Finset.sum_const]
        rw [hcongr]
        have hcard_R : ((s.filter fun v => mf v = mf v₀).card : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
          exact_mod_cast hcard_fib
        exact mul_le_mul_of_nonneg_right hcard_R (by positivity)
    _ = 4 * (Module.finrank ℚ K : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 4 * (Module.finrank ℚ K : ℝ) * ∑ m ∈ Finset.Icc 1 (P.sup id + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
        have hsub : P ⊆ Finset.Icc 1 (P.sup id + 1) := by
          intro p hp
          obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hp
          rw [Finset.mem_Icc]
          refine ⟨(hmf_prime v₀ hv₀).pos, ?_⟩
          have hle : mf v₀ ≤ P.sup id := Finset.le_sup (f := id) hp
          omega
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ 4 * (Module.finrank ℚ K : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two _) (by positivity)
    _ = 8 * (Module.finrank ℚ K : ℝ) := by ring

end OMA_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2_H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro K _ _ _ E _
  refine ⟨⌈Real.exp (8 * (Module.finrank ℚ K : ℝ))⌉₊, fun N => ?_⟩
  have hR := OMA_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2_H1.sum_abs_LFunction_div_cube_le
    (E : WeierstrassCurve K) N
  have hceil : Real.exp (8 * (Module.finrank ℚ K : ℝ)) ≤
      (⌈Real.exp (8 * (Module.finrank ℚ K : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  have hcomb : (∑ n ∈ Finset.range N, (|(E.LFunction n : ℚ)| : ℝ) / (n : ℝ) ^ 3) ≤
      (⌈Real.exp (8 * (Module.finrank ℚ K : ℝ))⌉₊ : ℝ) := by
    have hcast : ∀ n : ℕ, (|(E.LFunction n : ℚ)| : ℝ) = (|E.LFunction n| : ℝ) := fun n => by
      simp
    simp_rw [hcast]
    exact hR.trans hceil
  exact_mod_cast hcomb
