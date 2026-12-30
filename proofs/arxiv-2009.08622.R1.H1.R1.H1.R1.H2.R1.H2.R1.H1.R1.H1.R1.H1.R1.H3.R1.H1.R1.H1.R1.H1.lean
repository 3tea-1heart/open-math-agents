import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the rational constants leaf: a rational constant `q = e v²` in `L = K[θ]/(g)` with
`e` a Gauss `p`-unit has even `p`-adic valuation.  Take norms `N = N_{L/K}` (`L` is free of
rank `3` over `K = ℚ(T)`): `q³ = N(e) N(v)²`.
H1 (norm integrality): norms of elements integral over `ℤ[T]` lie in `ℤ[T]`.
H2 (Gauss parity in `ℚ(T)`): `h² b³ = q³ f` with `b, f` nonzero modulo `p` forces
`v_p(q)` even.
The file proves the leaf from the two parts: `b³ N(e) = f₁`, `b³ N(e') = f₂`, so
`b⁶ = f₁ f₂` and `f₂` is nonzero modulo `p`; then `N(v)² b³ = q³ f₂`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Norm integrality: the norm from `L = K[θ]/(g)` to `K = ℚ(T)` of an element integral
over `ℤ[T]` lies in `ℤ[T]` (`ℤ[T]` is integrally closed with fraction field `K`, and the
eigenvalues of multiplication by an integral element are integral). -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ))

/-- Gauss parity in `ℚ(T)`: if `h² b³ = q³ f` with `b, f ∈ ℤ[T]` nonzero modulo `p`, then
the `p`-adic valuation of the rational number `q` is even (Gauss lemma for contents). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ q : ℚ, q ≠ 0 → ∀ f b : ℤ[X],
    f.map (Int.castRingHom (ZMod p)) ≠ 0 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
    ∀ h : RatFunc ℚ,
      h ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 3 =
        (q : RatFunc ℚ) ^ 3 * (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) →
      Even (padicValRat p q)

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 P hP g φ p hp q hq0 e e' v b hee hb hi hi' hcv
  have hn := h1 P hP
  dsimp only at hn
  have hmon : g.Monic := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).Monic
    monicity!
  have hdeg : g.natDegree = 3 := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).natDegree = 3
    compute_degree!
  have := hmon.free_adjoinRoot
  have hfr : Module.finrank (RatFunc ℚ) (AdjoinRoot g) = 3 := by
    rw [(AdjoinRoot.powerBasis' hmon).finrank]
    exact hdeg
  set ι : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) with hι
  have hιinj : Function.Injective ι := by
    rw [hι, RingHom.coe_comp]
    exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hφ : ∀ y : ℤ[X], φ y = algebraMap (RatFunc ℚ) (AdjoinRoot g) (ι y) := fun y => rfl
  obtain ⟨f₁, hf₁⟩ := hn (φ b * e) hi
  obtain ⟨f₂, hf₂⟩ := hn (φ b * e') hi'
  have hNb : Algebra.norm (RatFunc ℚ) (φ b) = ι b ^ 3 := by
    rw [hφ, Algebra.norm_algebraMap, hfr]
  rw [map_mul, hNb] at hf₁ hf₂
  have hee' : Algebra.norm (RatFunc ℚ) e * Algebra.norm (RatFunc ℚ) e' = 1 := by
    rw [← map_mul, hee, map_one]
  have hq : algebraMap ℚ (AdjoinRoot g) q =
      algebraMap (RatFunc ℚ) (AdjoinRoot g) (q : RatFunc ℚ) := by
    rw [← eq_ratCast (algebraMap ℚ (RatFunc ℚ)) q, ← RingHom.comp_apply,
      RingHom.ext_rat ((algebraMap (RatFunc ℚ) (AdjoinRoot g)).comp (algebraMap ℚ (RatFunc ℚ)))
        (algebraMap ℚ (AdjoinRoot g))]
  have hNq : Algebra.norm (RatFunc ℚ) (algebraMap ℚ (AdjoinRoot g) q) = (q : RatFunc ℚ) ^ 3 := by
    rw [hq, Algebra.norm_algebraMap, hfr]
  rw [hcv, map_mul, map_pow] at hNq
  have hprod : ι (b ^ 6) = ι (f₁ * f₂) := by
    rw [map_mul, map_pow]
    change _ = (algebraMap ℚ[X] (RatFunc ℚ)) (f₁.map (Int.castRingHom ℚ)) *
      (algebraMap ℚ[X] (RatFunc ℚ)) (f₂.map (Int.castRingHom ℚ))
    rw [← hf₁, ← hf₂]
    linear_combination (ι b ^ 6) * hee'.symm
  have hprod' := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (hιinj hprod)
  rw [Polynomial.map_mul, Polynomial.map_pow] at hprod'
  have hf₂p : f₂.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    have := Fact.mk hp
    intro h0
    rw [h0, mul_zero] at hprod'
    exact hb (pow_eq_zero_iff (by norm_num) |>.mp hprod')
  apply h2 p hp q hq0 f₂ b hf₂p hb (Algebra.norm (RatFunc ℚ) v)
  change _ = _ * (algebraMap ℚ[X] (RatFunc ℚ)) (f₂.map (Int.castRingHom ℚ))
  rw [← hf₂, ← hNq]
  change Algebra.norm (RatFunc ℚ) v ^ 2 * ι b ^ 3 = _
  linear_combination (Algebra.norm (RatFunc ℚ) v ^ 2 * ι b ^ 3) * hee'.symm

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

section

-- Composed from the merged reduction and its child proofs.

/-!
Credit: @bigdegenenergy

Split of the norm integrality leaf (norms from `L = K[θ]/(g)` to `K = ℚ(T)` of elements
integral over `ℤ[T]` lie in `ℤ[T]`) by the roots of `g` in `K`.
H1 (no root): `L` is a field; `Algebra.isIntegral_norm` and `ℤ[T]` integrally closed in its
fraction field `ℚ(T)`.
H2 (some root): `L` is not a field (`K × K[θ]/(q)` or `K³`); norms factor over the parts.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- No root of `g`: `L` is a cubic field over `K`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ))

/-- Some root of `g`: `L` splits as a product. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots ≠ 0 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ))

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 P hP g φ x hx
  by_cases h0 : g.roots = 0
  · exact h1 P hP h0 x hx
  · exact h2 P hP h0 x hx

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1


namespace Child0

-- Credit: @bigdegenenergy

/-! Field case of norm integrality: `Algebra.isIntegral_norm`, and `ℤ[T]` is integrally closed
with fraction field `ℚ(T)` (the `IsFractionRing` structure is built by hand: clear denominators). -/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Polynomial
open OMA.S_arxiv_2009_08622

lemma clear (F : ℚ[X]) : ∃ m : ℤ, m ≠ 0 ∧ ∃ F₀ : ℤ[X], F₀.map (Int.castRingHom ℚ) = C (m : ℚ) * F := by
  obtain ⟨m, hm, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) F
  refine ⟨m, nonZeroDivisors.ne_zero hm, IsLocalization.integerNormalization (nonZeroDivisors ℤ) F, ?_⟩
  rw [← algebraMap_int_eq, h]
  simp

lemma iota_inj : Function.Injective
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
  rw [RingHom.coe_comp]
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

lemma frac (alg : Algebra ℤ[X] (RatFunc ℚ))
    (halg : algebraMap ℤ[X] (RatFunc ℚ) =
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :
    IsFractionRing ℤ[X] (RatFunc ℚ) where
  map_units y := by
    rw [halg]
    exact IsUnit.mk0 _ (fun h0 => nonZeroDivisors.ne_zero y.2 (iota_inj (h0.trans (map_zero _).symm)))
  surj z := by
    obtain ⟨m₁, hm₁, N₀, hN₀⟩ := clear z.num
    obtain ⟨m₂, hm₂, D₀, hD₀'⟩ := clear z.denom
    have hD : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hD₀ : C (m₁ : ℤ) * D₀ ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
      rw [Polynomial.map_mul, Polynomial.map_C, hD₀', Polynomial.map_zero] at this
      simp only [eq_intCast] at this
      rcases mul_eq_zero.mp this with h | h
      · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₁ h
      · rcases mul_eq_zero.mp h with h | h
        · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₂ h
        · exact hD h
    refine ⟨⟨C m₂ * N₀, ⟨C m₁ * D₀, mem_nonZeroDivisors_of_ne_zero hD₀⟩⟩, ?_⟩
    have hDa : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 := by
      intro h0; exact hD (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (h0.trans (map_zero _).symm))
    simp only [halg, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hN₀, hD₀', Int.coe_castRingHom, map_mul]
    nth_rewrite 1 [← RatFunc.num_div_denom z]
    field_simp
  exists_of_eq {x y} h := ⟨1, by rw [halg] at h; simp [iota_inj h]⟩

theorem field_case : ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) := by
  intro P hP g h0 φ x hx
  have hmon : g.Monic := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).Monic
    monicity!
  have hdeg : g.natDegree = 3 := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).natDegree = 3
    compute_degree!
  have hirr : Irreducible g := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]; norm_num) (by rw [hdeg])]
    exact h0
  haveI := Fact.mk hirr
  letI alg1 : Algebra ℤ[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))).toAlgebra
  haveI := frac alg1 rfl
  have hxi : IsIntegral ℤ[X] x := by
    have hφ : algebraMap ℤ[X] (AdjoinRoot g) = φ := by
      ext y
      · rfl
      · rfl
    unfold IsIntegral; rw [hφ]; exact hx
  have hn := Algebra.isIntegral_norm (RatFunc ℚ) hxi
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  exact ⟨f, hf.symm⟩

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem result : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.field_case

end Child0

namespace Child1

-- Credit: @bigdegenenergy

/-! Norm integrality for any free finite algebra over a field: the norm is the product of the
eigenvalues of the left multiplication matrix over the algebraic closure, and each eigenvalue is a
root of the monic relation of `x` (spectral mapping); `ℤ[T]` is integrally closed in `ℚ(T)`. -/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial
open OMA.S_arxiv_2009_08622

lemma clear (F : ℚ[X]) : ∃ m : ℤ, m ≠ 0 ∧ ∃ F₀ : ℤ[X], F₀.map (Int.castRingHom ℚ) = C (m : ℚ) * F := by
  obtain ⟨m, hm, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) F
  refine ⟨m, nonZeroDivisors.ne_zero hm, IsLocalization.integerNormalization (nonZeroDivisors ℤ) F, ?_⟩
  rw [← algebraMap_int_eq, h]
  simp

lemma iota_inj : Function.Injective
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
  rw [RingHom.coe_comp]
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

lemma frac (alg : Algebra ℤ[X] (RatFunc ℚ))
    (halg : algebraMap ℤ[X] (RatFunc ℚ) =
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :
    IsFractionRing ℤ[X] (RatFunc ℚ) where
  map_units y := by
    rw [halg]
    exact IsUnit.mk0 _ (fun h0 => nonZeroDivisors.ne_zero y.2 (iota_inj (h0.trans (map_zero _).symm)))
  surj z := by
    obtain ⟨m₁, hm₁, N₀, hN₀⟩ := clear z.num
    obtain ⟨m₂, hm₂, D₀, hD₀'⟩ := clear z.denom
    have hD : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hD₀ : C (m₁ : ℤ) * D₀ ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
      rw [Polynomial.map_mul, Polynomial.map_C, hD₀', Polynomial.map_zero] at this
      simp only [eq_intCast] at this
      rcases mul_eq_zero.mp this with h | h
      · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₁ h
      · rcases mul_eq_zero.mp h with h | h
        · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₂ h
        · exact hD h
    refine ⟨⟨C m₂ * N₀, ⟨C m₁ * D₀, mem_nonZeroDivisors_of_ne_zero hD₀⟩⟩, ?_⟩
    have hDa : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 := by
      intro h0; exact hD (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (h0.trans (map_zero _).symm))
    simp only [halg, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hN₀, hD₀', Int.coe_castRingHom, map_mul]
    nth_rewrite 1 [← RatFunc.num_div_denom z]
    field_simp
  exists_of_eq {x y} h := ⟨1, by rw [halg] at h; simp [iota_inj h]⟩


theorem norm_int {R K L : Type*} [CommRing R] [Field K] [CommRing L] [Algebra R K] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K L) (x : L) (hx : IsIntegral R x) :
    IsIntegral R (Algebra.norm K x) := by
  classical
  obtain ⟨m, hm, hmx⟩ := hx
  set Ω := AlgebraicClosure K
  set ψ := algebraMap K Ω
  set M := Algebra.leftMulMatrix b x
  set M' := ψ.mapMatrix M
  have hdet : ψ (Algebra.norm K x) = M'.det := by
    rw [Algebra.norm_eq_matrix_det b x, RingHom.map_det]
  rw [← isIntegral_algebraMap_iff ψ.injective, hdet,
    Matrix.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_prod (fun r hr => ?_)
  have hroot : IsRoot M'.charpoly r := (mem_roots (Matrix.charpoly_monic _).ne_zero).mp hr
  rcases isEmpty_or_nonempty n with hn | hn
  · exfalso
    simp [Matrix.charpoly, Matrix.det_isEmpty] at hroot
  have hspec := Matrix.mem_spectrum_of_isRoot_charpoly hroot
  set mΩ := m.map (algebraMap R Ω) with hmΩ
  have h0 : aeval M' mΩ = 0 := by
    have hK : aeval x (m.map (algebraMap R K)) = 0 := by
      rw [aeval_map_algebraMap]; exact hmx
    have hM : aeval M (m.map (algebraMap R K)) = 0 := by
      rw [show M = Algebra.leftMulMatrix b x from rfl, aeval_algHom_apply, hK, map_zero]
    have : aeval M' mΩ = ψ.mapMatrix (aeval M (m.map (algebraMap R K))) := by
      rw [hmΩ, IsScalarTower.algebraMap_eq R K Ω, ← Polynomial.map_map, aeval_map_algebraMap]
      simp only [aeval_def, M']
      rw [Polynomial.hom_eval₂]
      congr 1
      ext a i j
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, ψ]
      split_ifs <;> simp
    rw [this, hM, map_zero]
  have hev := spectrum.subset_polynomial_aeval M' mΩ ⟨r, hspec, rfl⟩
  rw [h0, spectrum.zero_eq] at hev
  refine ⟨m, hm, ?_⟩
  show eval₂ (algebraMap R Ω) r m = 0
  rw [← eval_map]
  exact hev

theorem root_case : ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots ≠ 0 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) := by
  intro P hP g h0 φ x hx
  have hmon : g.Monic := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).Monic
    monicity!
  letI alg1 : Algebra ℤ[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))).toAlgebra
  haveI := frac alg1 rfl
  have hxi : IsIntegral ℤ[X] x := by
    have hφ : algebraMap ℤ[X] (AdjoinRoot g) = φ := by
      ext y
      · rfl
      · rfl
    unfold IsIntegral; rw [hφ]; exact hx
  have hn := norm_int (AdjoinRoot.powerBasis' hmon).basis x hxi
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  exact ⟨f, hf.symm⟩

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem result : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.root_case

end Child1

theorem omaChildProof0 : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.main Child0.result Child1.result

end

section

-- Credit: @bigdegenenergy

/-! Gauss parity in `ℚ(T)`: clear denominators to `ℤ[T]`, take contents (Gauss lemma
`Polynomial.content_mul`) and `p`-adic valuations: `3 v_p(q)` is even. -/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial

lemma cont_ne {F : ℤ[X]} (h : F ≠ 0) : F.content ≠ 0 := by
  rwa [Ne, Polynomial.content_eq_zero_iff]

lemma pval_cont_zero (p : ℕ) (b : ℤ[X]) (hb : b.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ¬ (p : ℤ) ∣ b.content := by
  intro hd
  apply hb
  rw [Polynomial.dvd_content_iff_C_dvd, Polynomial.C_dvd_iff_dvd_coeff] at hd
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hd i

lemma clear (F : ℚ[X]) : ∃ m : ℤ, m ≠ 0 ∧ ∃ F₀ : ℤ[X], F₀.map (Int.castRingHom ℚ) = C (m : ℚ) * F := by
  obtain ⟨m, hm, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) F
  refine ⟨m, nonZeroDivisors.ne_zero hm, IsLocalization.integerNormalization (nonZeroDivisors ℤ) F, ?_⟩
  rw [← algebraMap_int_eq, h]
  simp [Polynomial.smul_eq_C_mul]


lemma nat_val (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem gauss_parity : ∀ p : ℕ, p.Prime → ∀ q : ℚ, q ≠ 0 → ∀ f b : ℤ[X],
    f.map (Int.castRingHom (ZMod p)) ≠ 0 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
    ∀ h : RatFunc ℚ,
      h ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 3 =
        (q : RatFunc ℚ) ^ 3 * (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) →
      Even (padicValRat p q) := by
  intro p hp q hq f b hf hb h heq
  have := Fact.mk hp
  have hinj := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  set N := h.num with hNdef
  set D := h.denom with hDdef
  set B := b.map (Int.castRingHom ℚ) with hBdef
  set F := f.map (Int.castRingHom ℚ) with hFdef
  have hD : D ≠ 0 := RatFunc.denom_ne_zero h
  have haD : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := by
    intro h0; exact hD (hinj (h0.trans (map_zero _).symm))
  have hh : h = algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D :=
    (RatFunc.num_div_denom h).symm
  have hqC : (q : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (C q) := by
    rw [RatFunc.algebraMap_C]; exact (eq_ratCast RatFunc.C q).symm
  have hx : (algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 *
      algebraMap ℚ[X] (RatFunc ℚ) D ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) N ^ 2 := by
    field_simp
  have heq2 : algebraMap ℚ[X] (RatFunc ℚ) (N ^ 2 * B ^ 3) =
      algebraMap ℚ[X] (RatFunc ℚ) (C q ^ 3 * F * D ^ 2) := by
    rw [hh, hqC] at heq
    simp only [map_mul, map_pow]
    linear_combination (algebraMap ℚ[X] (RatFunc ℚ) D ^ 2) * heq -
      (algebraMap ℚ[X] (RatFunc ℚ) B ^ 3) * hx
  have heq3 : N ^ 2 * B ^ 3 = C q ^ 3 * F * D ^ 2 := hinj heq2
  have hf0 : f ≠ 0 := by rintro rfl; exact hf (Polynomial.map_zero _)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (Polynomial.map_zero _)
  have hF0 : F ≠ 0 := fun h0 => hf0 (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    (h0.trans (Polynomial.map_zero _).symm))
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at heq3
    have : C q ^ 3 * F * D ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by rwa [Ne, Polynomial.C_eq_zero])) hF0)
        (pow_ne_zero _ hD)
    exact this heq3.symm
  obtain ⟨m₁, hm₁, N₀, hN₀⟩ := clear N
  obtain ⟨m₂, hm₂, D₀, hD₀⟩ := clear D
  have key : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hZ : C (m₂ ^ 2 * (q.den : ℤ) ^ 3) * N₀ ^ 2 * b ^ 3 =
      C (m₁ ^ 2 * q.num ^ 3) * f * D₀ ^ 2 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hN₀, hD₀,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hBdef, ← hFdef, key]
    simp only [map_mul, map_pow]
    linear_combination (C (m₁ : ℚ) ^ 2 * C (m₂ : ℚ) ^ 2 * C (q.den : ℚ) ^ 3) * heq3
  have hN₀0 : N₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hN₀
    exact mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]) hN0 hN₀.symm
  have hD₀0 : D₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hD₀
    exact mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]) hD hD₀.symm
  have hc := congrArg (fun P => (Polynomial.content P).natAbs) hZ
  simp only [Polynomial.content_mul, Polynomial.content_C_mul, Polynomial.content_C, pow_succ, pow_zero,
    one_mul, Int.natAbs_mul, ← Int.abs_eq_normalize, Int.natAbs_abs] at hc
  have hden0 : (q.den : ℤ).natAbs ≠ 0 := by simp [q.den_nz]
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have h1 : m₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm₁
  have h2 : m₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm₂
  have c1 : N₀.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hN₀0)
  have c2 : D₀.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hD₀0)
  have c3 : b.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hb0)
  have c4 : f.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hf0)
  have v3 : padicValNat p b.content.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => pval_cont_zero p b hb (Int.ofNat_dvd_left.mpr hd))
  have v4 : padicValNat p f.content.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => pval_cont_zero p f hf (Int.ofNat_dvd_left.mpr hd))
  have hv := congrArg (padicValNat p) hc
  have hden1 : q.den ≠ 0 := q.den_nz
  have hm₁' : m₁.natAbs ≠ 0 := h1
  simp only [Int.natAbs_natCast] at hv hden0
  repeat rw [padicValNat.mul (by first | positivity | assumption | simp [*]) (by first | positivity | assumption | simp [*])] at hv
  have hr : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  rw [hr, nat_val]
  rw [v3, v4] at hv
  rw [Int.even_iff]
  omega

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.gauss_parity

end

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1
