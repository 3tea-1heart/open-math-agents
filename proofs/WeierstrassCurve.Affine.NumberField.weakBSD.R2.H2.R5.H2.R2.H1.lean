import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R2
import Mathlib

/-
Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R2.H1`:
absolute convergence of the Hasse-Weil L-series at `s = 7/4` from its meromorphic continuation
on `ℂ` agreeing with `E.LSeries` for `Re s > 3/2`, via a trivial polynomial coefficient bound
and the meromorphic identity theorem.
-/

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R2.H1
-- Credit: @benfavre

noncomputable section

namespace OMA_weakBSD_R2_H2_R5_H2_R2_H1

open Filter Topology Set Complex MeasureTheory ArithmeticFunction IsDedekindDomain NumberField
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

/- ### Part 2: Local power series coefficient bound -/

private lemma abs_coeff_invOfUnit_quadratic {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1) (h1 : |P.coeff 1| ≤ (q : ℤ) + 1) (h2 : |P.coeff 2| ≤ (q : ℤ))
    (h3 : ∀ m, 3 ≤ m → P.coeff m = 0) :
    ∀ k : ℕ, |(PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff k| ≤ (2 * (q : ℤ)) ^ k := by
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
      change |g.coeff 0| ≤ (2 * (q : ℤ)) ^ 0
      rw [hg0]; norm_num
    | succ m =>
      change |g.coeff (m + 1)| ≤ (2 * (q : ℤ)) ^ (m + 1)
      rw [hrec m, abs_neg]
      cases m with
      | zero =>
        simp only [↓reduceIte, add_zero, hg0, mul_one, zero_add, pow_one]
        have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
        linarith
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have ih1 := ih (j + 1) (by omega)
        have ih0 := ih j (by omega)
        have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
        have h2q0 : (0 : ℤ) ≤ (2 * (q : ℤ)) ^ j := by positivity
        have htri : |P.coeff 1 * g.coeff (j + 1) + P.coeff 2 * g.coeff j| ≤
            |P.coeff 1| * |g.coeff (j + 1)| + |P.coeff 2| * |g.coeff j| := by
          simpa [abs_mul] using abs_add_le (P.coeff 1 * g.coeff (j + 1)) (P.coeff 2 * g.coeff j)
        have hb1 : |P.coeff 1| * |g.coeff (j + 1)| ≤ ((q : ℤ) + 1) * (2 * (q : ℤ)) ^ (j + 1) :=
          mul_le_mul h1 ih1 (abs_nonneg _) (by positivity)
        have hb2 : |P.coeff 2| * |g.coeff j| ≤ (q : ℤ) * (2 * (q : ℤ)) ^ j :=
          mul_le_mul h2 ih0 (abs_nonneg _) (by positivity)
        have hstep : ((q : ℤ) + 1) * (2 * (q : ℤ)) ^ (j + 1) + (q : ℤ) * (2 * (q : ℤ)) ^ j ≤
            (2 * (q : ℤ)) ^ (j + 2) := by
          have : (2 * (q : ℤ)) ^ (j + 2) -
              (((q : ℤ) + 1) * (2 * (q : ℤ)) ^ (j + 1) + (q : ℤ) * (2 * (q : ℤ)) ^ j) =
              (2 * (q : ℤ) ^ 2 - 3 * (q : ℤ)) * (2 * (q : ℤ)) ^ j := by ring
          have hpos : 0 ≤ 2 * (q : ℤ) ^ 2 - 3 * (q : ℤ) := by nlinarith
          have hmulpos : 0 ≤ (2 * (q : ℤ) ^ 2 - 3 * (q : ℤ)) * (2 * (q : ℤ)) ^ j :=
            mul_nonneg hpos h2q0
          linarith
        linarith

private lemma abs_localEulerFactor_le (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve F) :
    (W.localPowerSeries R).constantCoeff = 1 ∧
    ∀ n : ℕ, |W.localEulerFactor R n| ≤ (n : ℤ) ^ 2 := by
  classical
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq : 2 ≤ q := by
    have h1 : 1 < q := Finite.one_lt_card
    omega
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  refine ⟨hconst, fun n => ?_⟩
  have hcoeff : ∀ k : ℕ, |(W.localPowerSeries R).coeff k| ≤ (2 * (q : ℤ)) ^ k := by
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
    · apply abs_coeff_invOfUnit_quadratic hq
      · simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, ha]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C]
        simp [q]
      · intro m hm
        simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, show m ≠ 0 by omega, show 1 ≠ m by omega, show m ≠ 2 by omega]
    · apply abs_coeff_invOfUnit_quadratic hq
      · simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      · intro m hm
        simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
          show m ≠ 0 by omega, show 1 ≠ m by omega]
    · apply abs_coeff_invOfUnit_quadratic hq
      · simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      · intro m hm
        simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
          show m ≠ 0 by omega, show 1 ≠ m by omega]
    · apply abs_coeff_invOfUnit_quadratic hq
      · simp
      · rw [Polynomial.coeff_one]; norm_num; omega
      · rw [Polynomial.coeff_one]; norm_num
      · intro m hm
        simp [Polynomial.coeff_one, show m ≠ 0 by omega]
  unfold WeierstrassCurve.localEulerFactor
  rw [ofPowerSeries_apply (show 1 < q by omega)]
  by_cases hn : ∃ k : ℕ, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [(Nat.pow_right_injective (show 1 < q by omega)).extend_apply]
    have h2q : (2 * (q : ℤ)) ^ k ≤ ((q : ℤ) ^ 2) ^ k := by
      gcongr
      have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith
    calc |(W.localPowerSeries R).coeff k| ≤ (2 * (q : ℤ)) ^ k := hcoeff k
      _ ≤ ((q : ℤ) ^ 2) ^ k := h2q
      _ = ((q ^ k : ℕ) : ℤ) ^ 2 := by push_cast; ring
  · rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply, abs_zero]
    positivity

/- ### Part 3: Residue field of adicCompletionIntegers equals 𝓞 K ⧸ v.asIdeal -/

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

/- ### Part 4: Primes above a rational prime and Northcott property -/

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
  obtain ⟨p, hp_char⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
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
      rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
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

/- ### Part 5: Polynomial growth bound for E.LFunction -/

private lemma card_divisorsAntidiagonal_primePow {r : ℕ} (hr : r.Prime) (k : ℕ) :
    (r ^ k).divisorsAntidiagonal.card = k + 1 := by
  have hbij : (r ^ k).divisorsAntidiagonal.card = (r ^ k).divisors.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      exact Nat.fst_mem_divisors_of_mem_antidiagonal hx
    · intro x hx y hy hxy
      obtain ⟨hx1, hx2⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      obtain ⟨hy1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hy
      have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx1; exact hx2 hx1.symm
      ext
      · exact hxy
      · rw [← hxy] at hy1
        exact Nat.eq_of_mul_eq_mul_left hx1_pos (hx1.trans hy1.symm)
    · intro d hd
      obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hd
      obtain ⟨b, hb⟩ := hdvd
      exact ⟨(d, b), Nat.mem_divisorsAntidiagonal.mpr ⟨hb.symm, hne⟩, rfl⟩
  rw [hbij, Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]

private lemma abs_finsetProd_primePow_le {ι : Type*} (g : ι → ArithmeticFunction ℤ)
    (hg : ∀ i n, |g i n| ≤ (n : ℤ) ^ 2) {r : ℕ} (hr : r.Prime) :
    ∀ (t : Finset ι) (k : ℕ), |(∏ i ∈ t, g i) (r ^ k)| ≤ ((k + 1 : ℕ) : ℤ) ^ t.card * ((r ^ k : ℕ) : ℤ) ^ 2 := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    by_cases hk : r ^ k = 1
    · rw [hk]; simp
    · rw [ArithmeticFunction.one_apply_ne hk, abs_zero]; positivity
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Finset.card_insert_of_notMem ha]
    calc |∑ x ∈ (r ^ k).divisorsAntidiagonal, g a x.1 * (∏ i ∈ s, g i) x.2|
        ≤ ∑ x ∈ (r ^ k).divisorsAntidiagonal, |g a x.1 * (∏ i ∈ s, g i) x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ (r ^ k).divisorsAntidiagonal,
            ((k + 1 : ℕ) : ℤ) ^ s.card * ((r ^ k : ℕ) : ℤ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [abs_mul]
          obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
          have hx2dvd : x.2 ∣ r ^ k := ⟨x.1, by linarith⟩
          obtain ⟨j, hjle, hx2⟩ := (Nat.dvd_prime_pow hr).mp hx2dvd
          have hga := hg a x.1
          have hgs := ih j
          rw [← hx2] at hgs
          have hj1 : ((j + 1 : ℕ) : ℤ) ^ s.card ≤ ((k + 1 : ℕ) : ℤ) ^ s.card := by
            gcongr
          have hgs' : |(∏ i ∈ s, g i) x.2| ≤ ((k + 1 : ℕ) : ℤ) ^ s.card * (x.2 : ℤ) ^ 2 :=
            hgs.trans (mul_le_mul_of_nonneg_right hj1 (by positivity))
          calc |g a x.1| * |(∏ i ∈ s, g i) x.2|
              ≤ (x.1 : ℤ) ^ 2 * (((k + 1 : ℕ) : ℤ) ^ s.card * (x.2 : ℤ) ^ 2) :=
                mul_le_mul hga hgs' (abs_nonneg _) (by positivity)
            _ = ((k + 1 : ℕ) : ℤ) ^ s.card * ((x.1 * x.2 : ℕ) : ℤ) ^ 2 := by push_cast; ring
            _ = ((k + 1 : ℕ) : ℤ) ^ s.card * ((r ^ k : ℕ) : ℤ) ^ 2 := by rw [hmul]
      _ = ((r ^ k).divisorsAntidiagonal.card : ℤ) *
            (((k + 1 : ℕ) : ℤ) ^ s.card * ((r ^ k : ℕ) : ℤ) ^ 2) := by
          simp [Finset.sum_const]
      _ = ((k + 1 : ℕ) : ℤ) ^ (s.card + 1) * ((r ^ k : ℕ) : ℤ) ^ 2 := by
          rw [card_divisorsAntidiagonal_primePow hr k, pow_succ']
          ring

private lemma abs_LFunction_primePow_le {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) {r : ℕ} (hr : r.Prime) (k : ℕ) :
    |W.LFunction (r ^ k)| ≤ ((r ^ k : ℕ) : ℤ) ^ (Module.finrank ℚ K + 2) := by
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
    fun v => (abs_localEulerFactor_le (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K))).1
  have hbound : ∀ v n, |g v n| ≤ (n : ℤ) ^ 2 :=
    fun v => (abs_localEulerFactor_le (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K))).2
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
    (fun v : HeightOneSpectrum (𝓞 K) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    (fun v => (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
    hconst (r ^ k)
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hev
  have hprod_eq : W.LFunction (r ^ k) = (∏ v ∈ s, g v) (r ^ k) := (hs s le_rfl).symm
  let sr : Finset (HeightOneSpectrum (𝓞 K)) := s.filter (fun v => r ∣ Ideal.absNorm v.asIdeal)
  have hrest_one : ∀ v ∈ s \ sr, ∀ m : ℕ, m ∣ r ^ k → g v m = (1 : ArithmeticFunction ℤ) m := by
    intro v hv m hm
    have hvnot : ¬ r ∣ Ideal.absNorm v.asIdeal := by
      simp [sr] at hv; exact hv.2 hv.1
    have hq : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
    by_cases hm1 : m = 1
    · subst hm1
      change ofPowerSeries _ _ 1 = 1
      rw [ofPowerSeries_apply_one, hconst v]
    · rw [ArithmeticFunction.one_apply_ne hm1]
      change ofPowerSeries _ _ m = 0
      rw [hcard v, ofPowerSeries_apply hq, Function.extend_apply', Pi.zero_apply]
      rintro ⟨j, hj⟩
      have hj0 : j ≠ 0 := by
        rintro rfl; exact hm1 (by simpa using hj.symm)
      obtain ⟨t, -, hmt⟩ := (Nat.dvd_prime_pow hr).mp hm
      have hdvdr : Ideal.absNorm v.asIdeal ∣ r ^ t := by
        rw [← hmt, ← hj]; exact dvd_pow_self _ hj0
      have hprime_dvd : ∃ p, p.Prime ∧ p ∣ Ideal.absNorm v.asIdeal :=
        Nat.exists_prime_and_dvd (by omega)
      obtain ⟨p, hp, hpdvd⟩ := hprime_dvd
      have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (hpdvd.trans hdvdr))
      exact hvnot (hpr ▸ hpdvd)
  have hdrop : (∏ v ∈ s, g v) (r ^ k) = (∏ v ∈ sr, g v) (r ^ k) := by
    rw [← Finset.prod_sdiff (Finset.filter_subset (fun v => r ∣ Ideal.absNorm v.asIdeal) s),
      ArithmeticFunction.mul_apply]
    have h1 : ∀ w : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ w, ∀ m, m ∣ r ^ k → g v m = (1 : ArithmeticFunction ℤ) m) →
        ∀ m, m ∣ r ^ k → (∏ v ∈ w, g v) m = (1 : ArithmeticFunction ℤ) m := by
      intro w
      induction w using Finset.induction_on with
      | empty => intro _ m _; simp
      | insert a u hau ih =>
        intro hw m hm
        rw [Finset.prod_insert hau, ArithmeticFunction.mul_apply, ← one_mul (1 : ArithmeticFunction ℤ),
          ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hxm, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        rw [hw a (Finset.mem_insert_self a u) x.1 (dvd_trans ⟨x.2, hxm.symm⟩ hm),
          ih (fun v hv => hw v (Finset.mem_insert_of_mem hv)) x.2 (dvd_trans ⟨x.1, by linarith⟩ hm)]
    rw [Finset.sum_eq_single (1, r ^ k)]
    · rw [h1 (s \ sr) hrest_one 1 (one_dvd _)]
      simp [sr]
    · intro x hx hne
      obtain ⟨hxm, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 1 := by
        intro h
        apply hne
        ext
        · exact h
        · rw [h, one_mul] at hxm; exact hxm
      rw [h1 (s \ sr) hrest_one x.1 ⟨x.2, hxm.symm⟩, ArithmeticFunction.one_apply_ne hx1, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨one_mul _, pow_ne_zero k hr.ne_zero⟩
  rw [hprod_eq, hdrop]
  have hcard_le : sr.card ≤ Module.finrank ℚ K :=
    card_primes_above_le hr sr (fun v hv => (Finset.mem_filter.mp hv).2)
  have hstep := abs_finsetProd_primePow_le g hbound hr sr k
  have hk1 : ((k + 1 : ℕ) : ℤ) ≤ ((r ^ k : ℕ) : ℤ) := by
    have : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have h2r : 2 ^ k ≤ r ^ k := Nat.pow_le_pow_left hr.two_le k
    exact_mod_cast this.trans h2r
  have hpow_le : ((k + 1 : ℕ) : ℤ) ^ sr.card ≤ ((r ^ k : ℕ) : ℤ) ^ Module.finrank ℚ K := by
    have h1 : ((k + 1 : ℕ) : ℤ) ^ sr.card ≤ ((r ^ k : ℕ) : ℤ) ^ sr.card := by gcongr
    have h2 : ((r ^ k : ℕ) : ℤ) ^ sr.card ≤ ((r ^ k : ℕ) : ℤ) ^ Module.finrank ℚ K :=
      pow_le_pow_right₀ (by exact_mod_cast (Nat.one_le_pow k r hr.pos)) hcard_le
    exact h1.trans h2
  calc |(∏ v ∈ sr, g v) (r ^ k)|
      ≤ ((k + 1 : ℕ) : ℤ) ^ sr.card * ((r ^ k : ℕ) : ℤ) ^ 2 := hstep
    _ ≤ ((r ^ k : ℕ) : ℤ) ^ Module.finrank ℚ K * ((r ^ k : ℕ) : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = ((r ^ k : ℕ) : ℤ) ^ (Module.finrank ℚ K + 2) := by rw [pow_add]

private lemma isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : W.LFunction.IsMultiplicative := by
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro v
  have := finite_residueField_adicCompletionIntegers v
  have : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
  have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
    obtain ⟨p, _⟩ := CharP.exists (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
    obtain ⟨k, hp, hcard⟩ := FiniteField.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) p
    rw [Nat.card_eq_fintype_card, hcard]
    exact hp.isPrimePow.pow k.ne_zero
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
    (abs_localEulerFactor_le (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K))).1

private lemma abs_LFunction_le {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (n : ℕ) :
    |W.LFunction n| ≤ (n : ℤ) ^ (Module.finrank ℚ K + 2) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hmult := isMultiplicative_LFunction W
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  rw [← hfac]
  have hprod : W.LFunction (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, W.LFunction (p ^ n.factorization p) := by
    refine hmult.map_prod (fun p => p ^ n.factorization p) n.primeFactors ?_
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [hprod, Finset.abs_prod]
  calc ∏ p ∈ n.primeFactors, |W.LFunction (p ^ n.factorization p)|
      ≤ ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℤ) ^ (Module.finrank ℚ K + 2) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
        exact abs_LFunction_primePow_le W (Nat.prime_of_mem_primeFactors hp) _
    _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℤ) ^ (Module.finrank ℚ K + 2) := by
        rw [Nat.cast_prod, Finset.prod_pow]

/- ### Part 6: Complex analysis finale -/

private lemma LSeriesSummable_at_seven_fourths {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    LSeriesSummable (fun k : ℕ => (E.LFunction k : ℂ)) (7 / 4) := by
  let f : ℕ → ℂ := fun k => (E.LFunction k : ℂ)
  have hmult := isMultiplicative_LFunction E
  have hf1 : f 1 = 1 := by simp [f, hmult.map_one]
  let d : ℕ := Module.finrank ℚ K
  have hsum4 : LSeriesSummable f ((d + 4 : ℕ) : ℂ) := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := (d + 3 : ℝ)) (s := ((d + 4 : ℕ) : ℂ))
      (by simp; linarith) ⟨1, fun n _ => ?_⟩
    simp only [one_mul, f, Complex.norm_intCast]
    have hb : (|E.LFunction n| : ℝ) ≤ (n : ℝ) ^ (d + 2) := by
      exact_mod_cast abs_LFunction_le E n
    calc (|E.LFunction n| : ℝ) ≤ (n : ℝ) ^ (d + 2) := hb
      _ = (n : ℝ) ^ ((d + 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (n : ℝ) ^ ((d + 3 : ℝ) - 1) := by
          congr 1; push_cast; ring
  have habs_lt : LSeries.abscissaOfAbsConv f < ⊤ :=
    hsum4.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  by_contra hnot
  have hzero_strip : ∀ s : ℂ, 3 / 2 < s.re → s.re < 7 / 4 → L s = 0 := by
    intro s hs1 hs2
    rw [hL.2 s hs1]
    change LSeries f s = 0
    apply LSeries.eq_zero_of_not_LSeriesSummable
    intro hs_sum
    exact hnot (hs_sum.of_re_le_re (by norm_num; linarith))
  have hord_mid : meromorphicOrderAt L ((13 / 8 : ℝ) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re ∧ s.re < 7 / 4} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hmem : ((13 / 8 : ℝ) : ℂ) ∈ {s : ℂ | (3 / 2 : ℝ) < s.re ∧ s.re < 7 / 4} := by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      constructor <;> norm_num
    refine Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) ?_
    intro s hs
    exact hzero_strip s hs.1 hs.2
  have hord_all : ∀ z : ℂ, meromorphicOrderAt L z = ⊤ := by
    by_contra hne
    push Not at hne
    have hne_all := hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp hne
    exact hne_all ((13 / 8 : ℝ) : ℂ) hord_mid
  have hL_ev_zero : ∀ x : ℝ, max 2 (d + 4 : ℝ) < x → LSeries f (x : ℂ) = 0 := by
    intro x hx
    have hx_gt : (3 / 2 : ℝ) < (x : ℂ).re := by
      simp only [Complex.ofReal_re]; linarith [le_max_left 2 (d + 4 : ℝ)]
    have hsum_x : LSeries.abscissaOfAbsConv f < ((x : ℂ).re : EReal) := by
      have hle := hsum4.abscissaOfAbsConv_le
      have hlt : (((d + 4 : ℕ) : ℂ).re : EReal) < ((x : ℂ).re : EReal) := by
        exact_mod_cast (show (d + 4 : ℝ) < x by linarith [le_max_right 2 (d + 4 : ℝ)])
      exact hle.trans_lt hlt
    have hcont : ContinuousAt (LSeries f) (x : ℂ) :=
      (LSeries_hasDerivAt hsum_x).differentiableAt.continuousAt
    have hevL : L =ᶠ[𝓝[≠] (x : ℂ)] 0 := (meromorphicOrderAt_eq_top_iff.mp (hord_all (x : ℂ)))
    have hev_eq : (fun s => LSeries f s) =ᶠ[𝓝[≠] (x : ℂ)] 0 := by
      have hopen : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hevL, nhdsWithin_le_nhds (hopen.mem_nhds hx_gt)] with s hs1 hs2
      have hLs : L s = LSeries f s := hL.2 s hs2
      rw [← hLs]
      exact hs1
    have htend0 : Tendsto (LSeries f) (𝓝[≠] (x : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' hev_eq.symm
    have htendx : Tendsto (LSeries f) (𝓝[≠] (x : ℂ)) (𝓝 (LSeries f (x : ℂ))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique htendx htend0
  have htend1 : Tendsto (fun x : ℝ => LSeries f (x : ℂ)) atTop (𝓝 1) := by
    simpa [hf1] using LSeries.tendsto_atTop habs_lt
  have htend0 : Tendsto (fun x : ℝ => LSeries f (x : ℂ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (d + 4 : ℝ))] with x hx
    exact (hL_ev_zero x hx).symm
  exact one_ne_zero (tendsto_nhds_unique htend1 htend0)

end OMA_weakBSD_R2_H2_R5_H2_R2_H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R2.H1 := by
  intro K _ _ _ E _ L hL _
  let f : ℕ → ℂ := fun k => (((E : WeierstrassCurve K).LFunction k : ℤ) : ℂ)
  have hsum : LSeriesSummable f (7 / 4) :=
    OMA_weakBSD_R2_H2_R5_H2_R2_H1.LSeriesSummable_at_seven_fourths (E : WeierstrassCurve K) L hL
  refine ⟨∑' k : ℕ, ‖LSeries.term f (7 / 4) k‖, fun M => ?_⟩
  exact hsum.norm.sum_le_tsum (Finset.range M) (fun _ _ => norm_nonneg _)
