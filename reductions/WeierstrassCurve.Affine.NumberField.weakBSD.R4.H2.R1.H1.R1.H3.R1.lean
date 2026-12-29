import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H3_R1

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open scoped nonZeroDivisors

/-
Use Kramer's parity formula in the case where the archimedean,
dyadic and bad places split. At a ramified odd place of good
reduction the parity contribution comes from the dimension of the
local 2-torsion. Its three nonzero geometric points are unramified,
so the local permutation group is cyclic. The odd case is exactly
a transposition, detected by fixing one of the three roots.

We prove the comparison with the discriminant by Galois descent
of the Vandermonde product. This separates the global reciprocity
input entirely from elliptic curves. The finiteness required to
use Mordell-Weil rank in place of Selmer rank is a separate input.

Reference for the norm-index method: K. Kramer, Arithmetic of
elliptic curves upon quadratic extension, Trans. AMS 264 (1981).
-/

/-- Conditional Kramer formula with the good odd local terms expressed
as permutations of the roots of the two-division cubic. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F] [DecidableEq F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : K),
    ¬ IsSquare d → IsSquare (algebraMap K F d) →
    (∀ v : K →+* ℝ, 0 < v d) →
    (∀ p : HeightOneSpectrum (𝓞 K), IsSquare (algebraMap K (p.adicCompletion K) d) ∨
      (p.valuation K 2 = 1 ∧ p.valuation K E.Δ = 1 ∧
       p.valuation K E.a₁ ≤ 1 ∧ p.valuation K E.a₂ ≤ 1 ∧ p.valuation K E.a₃ ≤ 1 ∧
       p.valuation K E.a₄ ≤ 1 ∧ p.valuation K E.a₆ ≤ 1)) →
    Finite {x : (E⁄F).tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} →
    (Module.finrank ℤ (E⁄F).Point : ℤ) % 2 =
      ({p : HeightOneSpectrum (𝓞 K) | ¬ IsSquare (p.valuation K d) ∧
        let L := p.adicCompletion K
        let P := E.twoTorsionPolynomial.map (algebraMap K L)
        let M := P.toPoly.SplittingField
        ∃ σ : M ≃ₐ[L] M, ∃! w : M, w ∈ (P.map (algebraMap L M)).roots ∧ σ w = w}.ncard : ℤ) % 2

/-- Quadratic reciprocity for two elements of K. The real signs and the
square conditions remove every possible contribution except a nonsquare
unit a at a place where d has odd valuation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a d : K), a ≠ 0 → d ≠ 0 →
    (∀ v : K →+* ℝ, 0 < v d) →
    (∀ p : HeightOneSpectrum (𝓞 K), p.valuation K 2 ≠ 1 ∨ p.valuation K a ≠ 1 →
      IsSquare (algebraMap K (p.adicCompletion K) d)) →
    ({p : HeightOneSpectrum (𝓞 K) | ¬ IsSquare (p.valuation K d) ∧
      ¬ IsSquare (algebraMap K (p.adicCompletion K) a)}.ncard : ℤ) % 2 = 0

/-- Finiteness just for the 2-primary subgroup of Tate-Shafarevich. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic],
    Finite {x : W.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

/-- Exactly the transpositions of a three-element set fix one element.
They are also exactly the permutations changing the Vandermonde sign. -/
lemma three_sign {L : Type} [Field L] [CharZero L] {x y z : L}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (σ : L → L) (hi : Function.Injective σ)
    (hm : ∀ w ∈ ({x, y, z} : Multiset L), σ w ∈ ({x, y, z} : Multiset L)) :
    (∃! w : L, w ∈ ({x, y, z} : Multiset L) ∧ σ w = w) ↔
      (σ x - σ y) * (σ x - σ z) * (σ y - σ z) ≠ (x - y) * (x - z) * (y - z) := by
  have hneg : -((x-y)*(x-z)*(y-z)) ≠ (x-y)*(x-z)*(y-z) := by
    have hn := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))
      (sub_ne_zero.mpr hyz)
    intro h
    exact hn (by linear_combination -h / 2)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm ⊢
  have h1 := hi.ne hxy
  have h2 := hi.ne hxz
  have h3 := hi.ne hyz
  have cases3 :
      (σ x = x ∧ σ y = y ∧ σ z = z) ∨ (σ x = y ∧ σ y = z ∧ σ z = x) ∨
      (σ x = z ∧ σ y = x ∧ σ z = y) ∨ (σ x = y ∧ σ y = x ∧ σ z = z) ∨
      (σ x = z ∧ σ y = y ∧ σ z = x) ∨ (σ x = x ∧ σ y = z ∧ σ z = y) := by
    have := hm x (by simp)
    have := hm y (by simp)
    have := hm z (by simp)
    grind
  rcases cases3 with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  all_goals rw [a,b,c]
  · simp only [ne_eq, not_true_eq_false, iff_false, ExistsUnique]
    grind
  · rw [show (y-z)*(y-x)*(z-x) = (x-y)*(x-z)*(y-z) by ring]
    simp only [ne_eq, not_true_eq_false, iff_false, ExistsUnique]
    grind
  · rw [show (z-x)*(z-y)*(x-y) = (x-y)*(x-z)*(y-z) by ring]
    simp only [ne_eq, not_true_eq_false, iff_false, ExistsUnique]
    grind
  · rw [show (y-x)*(y-z)*(x-z) = -((x-y)*(x-z)*(y-z)) by ring, iff_true_intro hneg, iff_true]
    exact ⟨z, by simp [c], by grind⟩
  · rw [show (z-y)*(z-x)*(y-x) = -((x-y)*(x-z)*(y-z)) by ring, iff_true_intro hneg, iff_true]
    exact ⟨y, by simp [b], by grind⟩
  · rw [show (x-z)*(x-y)*(z-y) = -((x-y)*(x-z)*(y-z)) by ring, iff_true_intro hneg, iff_true]
    exact ⟨x, by simp [a], by grind⟩

lemma fixed_sqrt {k L : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [IsGalois k L] {a : k} {v : L} (h : algebraMap k L a = v ^ 2) :
    IsSquare a ↔ ∀ σ : L ≃ₐ[k] L, σ v = v := by
  rw [← IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · rintro ⟨t, rfl⟩
    rw [← pow_two, map_pow] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · exact ⟨t, e⟩
    · exact ⟨-t, by rw [map_neg, e, neg_neg]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, (algebraMap k L).injective (by rw [map_mul, h, pow_two])⟩

lemma cubic_sign {k : Type} [Field k] [CharZero k] (P : Cubic k)
    (ha : P.a ≠ 0) (hD : P.discr ≠ 0) :
    (let L := P.toPoly.SplittingField
     ∃ σ : L ≃ₐ[k] L, ∃! w : L, w ∈ (P.map (algebraMap k L)).roots ∧ σ w = w) ↔
      ¬ IsSquare P.discr := by
  let L := P.toPoly.SplittingField
  let i := algebraMap k L
  have : IsGalois k L := ⟨⟩
  have : CharZero L := charZero_of_injective_algebraMap i.injective
  obtain ⟨x,y,z,h⟩ := (Cubic.splits_iff_roots_eq_three (φ := i) ha).mp
    (Polynomial.SplittingField.splits P.toPoly)
  obtain ⟨hxy,hxz,hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h).mp hD
  rw [fixed_sqrt (Cubic.discr_eq_prod_three_roots ha h), not_forall]
  change (∃ σ : L ≃ₐ[k] L, ∃! w : L, w ∈ (P.map i).roots ∧ σ w = w) ↔ _
  apply exists_congr
  intro σ
  have hp : (P.map i).toPoly ≠ 0 :=
    Cubic.ne_zero_of_a_ne_zero (show i P.a ≠ 0 from (map_ne_zero i).mpr ha)
  have hs (w : L) (hw : w ∈ ({x,y,z} : Multiset L)) : σ w ∈ ({x,y,z} : Multiset L) := by
    rw [← h, Cubic.mem_roots_iff hp] at hw ⊢
    simpa only [Cubic.map, i, map_add, map_mul, map_pow, AlgEquiv.commutes, map_zero]
      using congrArg σ hw
  change (∃! w : L, w ∈ (P.map i).roots ∧ σ w = w) ↔ _
  rw [h, three_sign hxy hxz hyz σ σ.injective hs]
  have hc : algebraMap k L P.a ≠ 0 := (map_ne_zero _).mpr ha
  simp only [map_mul, map_sub, AlgEquiv.commutes, mul_assoc, ne_eq, mul_right_inj' hc]

/-- The invariant of the 2-division cubic differs from Δ by a square. -/
lemma odd_local {K L : Type} [Field K] [Field L] [CharZero L]
    (E : WeierstrassCurve K) [E.IsElliptic] (i : K →+* L) :
    (let P := E.twoTorsionPolynomial.map i
     let M := P.toPoly.SplittingField
     ∃ σ : M ≃ₐ[L] M, ∃! w : M, w ∈ (P.map (algebraMap L M)).roots ∧ σ w = w) ↔
      ¬ IsSquare (i E.Δ) := by
  let P := E.twoTorsionPolynomial.map i
  have ha : P.a ≠ 0 := by
    change i 4 ≠ 0
    rw [map_ofNat]
    norm_num
  have hd : P.discr = 16 * i E.Δ := by
    rw [← map_ofNat i 16, ← map_mul, ← E.twoTorsionPolynomial_discr]
    simp only [P, Cubic.discr, Cubic.map, map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hd' : P.discr ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (by norm_num) ((map_ne_zero _).mpr E.isUnit_Δ.ne_zero)
  refine (cubic_sign P ha hd').trans (not_congr ?_)
  rw [hd]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z / 4, by field_simp; linear_combination hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨4 * z, by rw [hz]; ring⟩

lemma integral_almost_all {K : Type} [Field K] [NumberField K] (x : K) :
    ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, p.valuation K x ≤ 1 := by
  rw [eventually_cofinite]
  simp only [not_le]
  exact HeightOneSpectrum.Support.finite (𝓞 K) x

lemma unit_almost_all {K : Type} [Field K] [NumberField K] {x : K} (h : x ≠ 0) :
    ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, p.valuation K x = 1 := by
  filter_upwards [integral_almost_all x, integral_almost_all x⁻¹] with p hp hq
  rw [Valuation.map_inv] at hq
  have hv : p.valuation K x ≠ 0 := (map_ne_zero _).mpr h
  exact le_antisymm hp ((inv_le_one₀ (pos_of_ne_zero hv)).mp hq)

/-- Collect all dyadic places, all places of nonunit discriminant, and
all denominators of the five coefficients in one finite exceptional set. -/
lemma exclusions {K : Type} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧ ∀ p ∉ S,
      p.valuation K 2 = 1 ∧ p.valuation K E.Δ = 1 ∧
      p.valuation K E.a₁ ≤ 1 ∧ p.valuation K E.a₂ ≤ 1 ∧ p.valuation K E.a₃ ≤ 1 ∧
      p.valuation K E.a₄ ≤ 1 ∧ p.valuation K E.a₆ ≤ 1 := by
  have hp := (unit_almost_all (show (2 : K) ≠ 0 by norm_num)).and
    ((unit_almost_all E.isUnit_Δ.ne_zero).and ((integral_almost_all E.a₁).and
    ((integral_almost_all E.a₂).and ((integral_almost_all E.a₃).and
    ((integral_almost_all E.a₄).and (integral_almost_all E.a₆))))))
  exact ⟨_, eventually_cofinite.mp hp, fun _ h => not_not.mp h⟩

lemma square_positive {K : Type} [Field K] {d : K} (hd : ¬ IsSquare d)
    (v : K →+* ℝ) (h : IsSquare (v d)) : 0 < v d := by
  have hn : d ≠ 0 := fun e => hd ⟨0, by simp [e]⟩
  have hv : v d ≠ 0 := (map_ne_zero _).mpr hn
  obtain ⟨r, hr⟩ := h
  exact lt_of_le_of_ne (hr.symm ▸ mul_self_nonneg r) (Ne.symm hv)

section Quadratic
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [Algebra.IsQuadraticExtension K F]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa38904c67d93ec37ba194511ec02f77a1c13c28/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H2.R1.lean (my radical lemma)
/-- Produce an anti-invariant square root by subtracting a conjugate. -/
lemma radical (σ : F ≃ₐ[K] F) (hn : σ ≠ 1)
    (hs : ∀ τ : F ≃ₐ[K] F, τ ≠ 1 → τ = σ) :
    ∃ (d : K) (r : F), ¬ IsSquare d ∧ r ≠ 0 ∧ σ r = -r ∧
      algebraMap K F d = r ^ 2 := by
  have hσ : σ * σ = 1 := by
    by_contra h
    exact hn (mul_left_cancel (show σ * σ = σ * 1 by rw [hs (σ * σ) h, mul_one]))
  obtain ⟨x, hx⟩ : ∃ x : F, σ x ≠ x := by
    by_contra! h
    exact hn (AlgEquiv.ext h)
  let r := σ x - x
  have hr : r ≠ 0 := sub_ne_zero.mpr hx
  have hrσ : σ r = -r := by
    have h : σ (σ x) = x := DFunLike.congr_fun hσ x
    simp [r, h]
  have hf : r ^ 2 ∈ Set.range (algebraMap K F) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    by_cases he : τ = 1
    · rw [he]; rfl
    rw [hs τ he, map_pow, hrσ, neg_sq]
  obtain ⟨d, hd⟩ := hf
  refine ⟨d, r, ?_, hr, hrσ, hd⟩
  rintro ⟨t, rfl⟩
  rw [← pow_two, map_pow] at hd
  have h : σ r = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd.symm with e | e <;> simp [e]
  exact hr (by linear_combination (hrσ - h) / 2)

end Quadratic

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1.H3 := by
  intro hk hr hfin K _ _ E _
  obtain ⟨S, hS, good⟩ := exclusions E
  refine ⟨S, hS, ?_⟩
  intro F _ _ _ _ _ hreal hsplit
  obtain ⟨σ, hσ, gen⟩ := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1.quadratic_generator (K := K) (F := F)
  obtain ⟨d, r, hd, _, _, he⟩ := radical σ hσ gen
  have hsq : IsSquare (algebraMap K F d) := ⟨r, by rw [he, pow_two]⟩
  have hpos (v : K →+* ℝ) : 0 < v d := by
    obtain ⟨w, hw⟩ := hreal v
    apply square_positive hd
    rw [← hw, RingHom.comp_apply]
    exact IsSquare.map w hsq
  have hs (p) (hp : p ∈ S) : IsSquare (algebraMap K (p.adicCompletion K) d) := by
    obtain ⟨w⟩ := hsplit p hp
    rw [← w.commutes d]
    exact IsSquare.map w hsq
  have hEF : (E⁄F).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map E (algebraMap K F)).IsElliptic
  have hkr := hk K F E d hd hsq hpos
    (fun p => (em (p ∈ S)).imp (hs p) (good p)) (hfin F (E⁄F))
  have hrec := hr K E.Δ d E.isUnit_Δ.ne_zero (fun h => hd ⟨0, by simp [h]⟩) hpos
    (fun p hp => hs p (by
      by_contra hn
      exact hp.elim (fun h => h (good p hn).1) (fun h => h (good p hn).2.1)))
  have hsets : {p : HeightOneSpectrum (𝓞 K) | ¬ IsSquare (p.valuation K d) ∧
        let L := p.adicCompletion K
        let P := E.twoTorsionPolynomial.map (algebraMap K L)
        let M := P.toPoly.SplittingField
        ∃ σ : M ≃ₐ[L] M, ∃! w : M, w ∈ (P.map (algebraMap L M)).roots ∧ σ w = w} =
      {p : HeightOneSpectrum (𝓞 K) | ¬ IsSquare (p.valuation K d) ∧
        ¬ IsSquare (algebraMap K (p.adicCompletion K) E.Δ)} := by
    ext p
    have : CharZero (p.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
    exact and_congr_right fun _ => odd_local E (algebraMap K (p.adicCompletion K))
  rw [hkr, hsets]
  exact hrec

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H3_R1
