import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4
import Mathlib

-- Credit: @wcwishson
-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/278389
-- Original formalization by @wcwishson, commit bc70b5813ec9413758b18fff487c3d64eb29ba45.
-- Apache License 2.0. 本版改写了归约与证明接口，将二次曲面的公共引理移至 R4。
/-!
# Incidence parity

Test a totally isotropic three-space A against three-spaces U needing at
most seven independent parameters over the base. When they meet in a
plane, require their common field over the test field to have even degree.
A nonzero isotropic vector would violate this criterion.

Reduction modulo two establishes the criterion for the generic form.
An odd-degree failure over a ten-form quadric gives an incident pair
of frames with a prescribed transcendence degree. Hyperplane sections
and comparison of zero and pole degrees reduce these possibilities to
Witt bounds supplied by the joint extension.

Parts of this file adapt the following Open Math Agents contributions
under the Apache License, Version 2.0.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R2.lean (via LTS Wiki)
-- Source: https://lefttosolve.com/p/KaplanskyUInvariant.u_invariant_values.variants.nine/agent.txt (subgoal 749201)

namespace Nine

/-- A polynomial in an independent tuple whose evaluation vanishes also
vanishes at every tuple in the base field. -/
private theorem specialize_zero {F E : Type} [Field F] [Field E] [Algebra F E]
    {t : Fin 8 → E} (ht : AlgebraicIndependent F t)
    (P : MvPolynomial (Fin 8) F) (hp : MvPolynomial.aeval t P = 0) (x : Fin 8 → F) :
    MvPolynomial.eval x P = 0 := by
  have h : P = 0 := ht (hp.trans (map_zero _).symm)
  rw [h, map_zero]

/-- No nonzero affine linear polynomial vanishes on an independent tuple. -/
private theorem affine_vanishes {F E : Type} [Field F] [Field E] [Algebra F E]
    {t : Fin 8 → E} (ht : AlgebraicIndependent F t) (a : Fin 8 → F) (c : F)
    (h : (∑ i, algebraMap F E (a i) * t i) + algebraMap F E c = 0) :
    c = 0 ∧ ∀ i, a i = 0 := by
  let P : MvPolynomial (Fin 8) F :=
    (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i) + MvPolynomial.C c
  have hp : MvPolynomial.aeval t P = 0 := by simpa [P] using h
  have hc : c = 0 := by simpa [P] using specialize_zero ht P hp 0
  refine ⟨hc, fun i => ?_⟩
  simpa [P, Pi.single_apply, hc] using specialize_zero ht P hp (Pi.single i 1)

/-- Choose a square root so that the resulting point avoids the given hyperplane.
If both signs fail, the linear equation vanishes on all eight free coordinates
and on both remaining axes. -/
private theorem choose_root {F E : Type} [Field F] [Field E] [Algebra F E]
    [NeZero (2 : E)] {t : Fin 8 → E} (ht : AlgebraicIndependent F t)
    (a : Fin 10 → F) (ha : a ≠ 0) (z : E) (hz : z ≠ 0) :
    ∃ w : E, w ^ 2 = z ^ 2 ∧
      (∑ i : Fin 8, algebraMap F E (a i.castSucc.castSucc) * t i) +
        algebraMap F E (a 8) * w + algebraMap F E (a 9) ≠ 0 := by
  let s := ∑ i : Fin 8, algebraMap F E (a i.castSucc.castSucc) * t i
  by_contra! h
  have hp : s + algebraMap F E (a 8) * z + algebraMap F E (a 9) = 0 := h z rfl
  have hn : s + algebraMap F E (a 8) * -z + algebraMap F E (a 9) = 0 := h (-z) (by ring)
  have hprod : 2 * (algebraMap F E (a 8) * z) = 0 := by linear_combination hp - hn
  have h8' : algebraMap F E (a 8) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (NeZero.ne _))).resolve_right hz
  have h8 : a 8 = 0 := by simpa using h8'
  rw [h8', zero_mul, add_zero] at hp
  obtain ⟨h9, hv⟩ := affine_vanishes ht (fun i => a i.castSucc.castSucc) (a 9) hp
  apply ha
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact h9
  · exact Fin.lastCases h8 (fun k => hv k) i

/-- An affine point on the ten-dimensional diagonal quadric with eight
independent coordinates and nonzero pairing against a prescribed vector. -/
theorem generic_point {F : Type} [Field F] [NeZero (2 : F)] (b : Fin 10 → F)
    (hb : ∀ j, b j ≠ 0) (v : Fin 10 → F) (hv : v ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (y : Fin 10 → E),
      (∑ j, algebraMap F E (b j) * y j ^ 2 = 0) ∧ y 9 = 1 ∧
      AlgebraicIndependent F (fun i : Fin 8 => y i.castSucc.castSucc) ∧
      (∑ j, algebraMap F E (b j * v j) * y j ≠ 0) := by
  let R := MvPolynomial (Fin 8) F
  let L := FractionRing R
  let E := AlgebraicClosure L
  let _ : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) (algebraMap F E).injective
  let t : Fin 8 → E := fun i => algebraMap R E (MvPolynomial.X i)
  have ht : AlgebraicIndependent F t := by
    have hinj : Function.Injective (algebraMap R E) := by
      rw [IsScalarTower.algebraMap_eq R L E]
      exact (algebraMap L E).injective.comp (IsFractionRing.injective R L)
    exact (MvPolynomial.algebraicIndependent_X (Fin 8) F).map'
      (f := IsScalarTower.toAlgHom F R E) hinj
  let A := (∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) * t i ^ 2) +
    algebraMap F E (b 9)
  have hA : A ≠ 0 := by
    intro h0
    let P : R := (∑ i : Fin 8, MvPolynomial.C (b i.castSucc.castSucc) *
      MvPolynomial.X i ^ 2) + MvPolynomial.C (b 9)
    have hp : MvPolynomial.aeval t P = 0 := by simpa [P, A] using h0
    exact hb 9 (by simpa [P] using specialize_zero ht P hp 0)
  have h8 : algebraMap F E (b 8) ≠ 0 := by simpa using hb 8
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (-A / algebraMap F E (b 8)) (n := 2) (by decide)
  have hz0 : z ≠ 0 := by
    intro h0
    exact div_ne_zero (neg_ne_zero.mpr hA) h8 (by rw [← hz, h0]; simp)
  have hpair : (fun j => b j * v j) ≠ 0 := by
    intro heq
    apply hv
    funext j
    exact (mul_eq_zero.mp (congrFun heq j)).resolve_left (hb j)
  obtain ⟨w, hw, havoid⟩ := choose_root ht (fun j => b j * v j) hpair z hz0
  let y : Fin 10 → E := Fin.snoc (Fin.snoc t w : Fin 9 → E) 1
  have hy (i : Fin 8) : y i.castSucc.castSucc = t i := by simp [y]
  have hy8 : y 8 = w := by
    change y (Fin.last 8).castSucc = w
    simp only [y, Fin.snoc_castSucc, Fin.snoc_last]
  have hy9 : y 9 = 1 := by
    change y (Fin.last 9) = 1
    simp only [y, Fin.snoc_last]
  have split (f : Fin 10 → E) :
      (∑ j, f j) = (∑ i : Fin 8, f i.castSucc.castSucc) + f 8 + f 9 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  refine ⟨E, inferInstance, inferInstance, y, ?_, hy9, ?_, ?_⟩
  · rw [split]
    simp only [hy, hy8, hy9, one_pow, mul_one, hw, hz]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ h8]
    dsimp [A]
    ring
  · simpa only [hy] using ht
  · rw [split]
    simpa only [hy, hy8, hy9, mul_one] using havoid

end Nine

namespace Nine

/-- Algebraic independence specializes backwards through fractions with a
common denominator that is nonzero at the chosen point. -/
lemma independent_of_evaluation {F R L E I : Type} [Field F] [CommRing R] [Field L] [Field E]
    [Algebra F R] [Algebra F L] [Algebra F E] (j : R →ₐ[F] L) (hj : Function.Injective j)
    (f : R →ₐ[F] E) (n : I → R) (d : R) (hd : f d ≠ 0)
    (hi : AlgebraicIndependent F (fun i => f (n i) / f d)) :
    AlgebraicIndependent F (fun i => j (n i) / j d) := by
  let T := Submonoid.powers d
  let A := Localization T
  let denom : T := ⟨d, Submonoid.mem_powers d⟩
  have hdj : j d ≠ 0 := (map_ne_zero_iff j hj).mpr (fun h => hd (by rw [h, map_zero]))
  have hJ (t : T) : IsUnit (j t) := by
    obtain ⟨k, hk⟩ := t.2
    rw [← hk, map_pow]
    exact (isUnit_iff_ne_zero.mpr hdj).pow k
  have hF (t : T) : IsUnit (f t) := by
    obtain ⟨k, hk⟩ := t.2
    rw [← hk, map_pow]
    exact (isUnit_iff_ne_zero.mpr hd).pow k
  let inc : A →ₐ[F] L := IsLocalization.liftAlgHom hJ
  let ev : A →ₐ[F] E := IsLocalization.liftAlgHom hF
  let a : I → A := fun i => IsLocalization.mk' A (n i) denom
  have hinj : Function.Injective inc := by
    apply (IsLocalization.lift_injective_iff (g := j.toRingHom) hJ).mpr
    intro x y
    constructor
    · intro h
      have h' := congrArg inc h
      simpa only [inc, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq] using h'
    · intro h
      exact congrArg (algebraMap R A) (hj h)
  have hcomp (B : Type) [Field B] [Algebra F B] (g : R →ₐ[F] B)
      (hg : ∀ t : T, IsUnit (g t)) (hgd : g d ≠ 0) :
      (IsLocalization.liftAlgHom hg : A →ₐ[F] B) ∘ a = (fun i => g (n i) / g d) := by
    funext i
    apply (IsLocalization.lift_mk'_spec (g := g.toRingHom) hg (n i) _ denom).mpr
    change g (n i) = g d * (g (n i) / g d)
    rw [mul_div_cancel₀ _ hgd]
  have hai : AlgebraicIndependent F a := by
    apply AlgebraicIndependent.of_comp ev
    rwa [show ev ∘ a = _ from hcomp E f hF hd]
  rw [← hcomp L j hJ hdj]
  exact hai.map' (f := inc) hinj

/-- Reflection of an isotropic vector, with the denominator cleared. -/
lemma reflected_zero {R : Type} [CommRing R] (b v x : Fin 10 → R)
    (hv : ∑ i, b i * v i ^ 2 = 0) :
    let q := ∑ i, b i * x i ^ 2
    let p := ∑ i, b i * v i * x i
    (∑ i, b i * (q * v i - 2 * p * x i) ^ 2) = 0 := by
  intro q p
  calc
    _ = q ^ 2 * (∑ i, b i * v i ^ 2) - 4 * q * p * (∑ i, b i * v i * x i) +
        4 * p ^ 2 * (∑ i, b i * x i ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [hv]; change q ^ 2 * 0 - 4 * q * p * p + 4 * p ^ 2 * q = 0; ring

/-- Reflection in the difference of two isotropic points recovers the
second point up to scale. -/
lemma reflected_difference {R : Type} [CommRing R] (b v y : Fin 10 → R)
    (hv : ∑ i, b i * v i ^ 2 = 0) (hy : ∑ i, b i * y i ^ 2 = 0) (j : Fin 10) :
    (∑ i, b i * (y i - v i) ^ 2) * v j -
      2 * (∑ i, b i * v i * (y i - v i)) * (y j - v j) =
        (-2 * ∑ i, b i * v i * y i) * y j := by
  have hp : (∑ i, b i * v i * (y i - v i)) = (∑ i, b i * v i * y i) -
      ∑ i, b i * v i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hq : (∑ i, b i * (y i - v i) ^ 2) = (∑ i, b i * y i ^ 2) -
      2 * (∑ i, b i * v i * y i) + ∑ i, b i * v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hp, hq, hv, hy]
  ring

/-- If the quadric contains a rational point pairing nontrivially with a
generic point of its chart, the chart has a generic point in a purely
transcendental extension. -/
theorem rational_point {F : Type} [Field F] [NeZero (2 : F)] (b : Fin 10 → F)
    (_hb : ∀ j, b j ≠ 0) (v : Fin 10 → F) (_hv : v ≠ 0) (hq : ∑ j, b j * v j ^ 2 = 0)
    (E : Type) [Field E] [Algebra F E] (y : Fin 10 → E)
    (hy : ∑ j, algebraMap F E (b j) * y j ^ 2 = 0) (hy9 : y 9 = 1)
    (hind : AlgebraicIndependent F (fun i : Fin 8 => y i.castSucc.castSucc))
    (hpair : ∑ j, algebraMap F E (b j * v j) * y j ≠ 0) :
    let L := FractionRing (MvPolynomial (Fin 10) F)
    ∃ w : Fin 10 → L, (∑ j, algebraMap F L (b j) * w j ^ 2 = 0) ∧ w 9 = 1 ∧
      AlgebraicIndependent F (fun i : Fin 8 => w i.castSucc.castSucc) := by
  intro L
  let R := MvPolynomial (Fin 10) F
  let X : Fin 10 → R := MvPolynomial.X
  let q := ∑ j, algebraMap F R (b j) * X j ^ 2
  let p := ∑ j, algebraMap F R (b j) * algebraMap F R (v j) * X j
  let W (j : Fin 10) := q * algebraMap F R (v j) - 2 * p * X j
  let f : R →ₐ[F] E := MvPolynomial.aeval (fun j => y j - algebraMap F E (v j))
  let B := ∑ j, algebraMap F E (b j) * algebraMap F E (v j) * y j
  have hB : B ≠ 0 := by simpa only [B, map_mul] using hpair
  have h2 : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr
      (NeZero.ne (2 : F))
  have hspec (j : Fin 10) : f (W j) = (-2 * B) * y j := by
    have hqE : (∑ j, algebraMap F E (b j) * algebraMap F E (v j) ^ 2) = 0 := by
      simpa only [map_sum, map_mul, map_pow, map_zero] using congrArg (algebraMap F E) hq
    have hx (k) : f (X k) = y k - algebraMap F E (v k) := MvPolynomial.aeval_X _ _
    simp only [W, q, p, map_sub, map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, hx]
    exact reflected_difference (fun k => algebraMap F E (b k)) (fun k => algebraMap F E (v k))
      y hqE hy j
  have hs9 : f (W 9) ≠ 0 := by
    rw [hspec, hy9, mul_one]
    exact mul_ne_zero (neg_ne_zero.mpr h2) hB
  let g := IsScalarTower.toAlgHom F R L
  have hg : Function.Injective g := IsFractionRing.injective R L
  have hg9 : g (W 9) ≠ 0 :=
    (map_ne_zero_iff g hg).mpr (fun h => hs9 (by rw [h, map_zero]))
  refine ⟨(fun j => g (W j) / g (W 9)), ?_, div_self hg9, ?_⟩
  · have hqR : (∑ j, algebraMap F R (b j) * algebraMap F R (v j) ^ 2) = 0 := by
      simpa only [map_sum, map_mul, map_pow, map_zero] using congrArg (algebraMap F R) hq
    have hW : (∑ j, algebraMap F R (b j) * W j ^ 2) = 0 :=
      reflected_zero (fun j => algebraMap F R (b j)) (fun j => algebraMap F R (v j)) X hqR
    have hL : (∑ j, algebraMap F L (b j) * g (W j) ^ 2) = 0 := by
      simpa only [map_sum, map_mul, map_pow, map_zero, AlgHom.commutes] using congrArg g hW
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hL, zero_div]
  · apply independent_of_evaluation g hg f (fun i : Fin 8 => W i.castSucc.castSucc) (W 9) hs9
    have heq (j : Fin 10) : f (W j) / f (W 9) = y j := by
      apply (div_eq_iff hs9).mpr
      rw [hspec, hspec, hy9, mul_one, mul_comm]
    simpa only [heq] using hind

end Nine

namespace Nine

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

noncomputable def radicand {K : Type} [Field K] (b : Fin 10 → K) :
    FractionRing (MvPolynomial (Fin 8) K) :=
  let R := MvPolynomial (Fin 8) K
  let L := FractionRing R
  (-algebraMap K L (b 8)⁻¹) *
    (algebraMap K L (b 9) + ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
      (algebraMap R L (MvPolynomial.X k)) ^ 2)

end Nine

namespace Nine

theorem quadric_charZero {K : Type} [Field K] [CharZero K]
    (δ : FractionRing (MvPolynomial (Fin 8) K))
    [Fact (∀ r : FractionRing (MvPolynomial (Fin 8) K), r ^ 2 ≠ δ + 0 * r)] :
    CharZero (QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) δ 0) := by
  let L := FractionRing (MvPolynomial (Fin 8) K)
  let Q := QuadraticAlgebra L δ 0
  let _ : Field Q := inferInstanceAs (Field (QuadraticAlgebra L δ 0))
  exact charZero_of_injective_algebraMap (algebraMap K Q).injective

end Nine

namespace Nine

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

def NoZero {K : Type} [Field K] {n : ℕ} (a : Fin n → K) : Prop :=
  ∀ v : Fin n → K, (∑ i, a i * v i ^ 2) = 0 → v = 0

end Nine

namespace Nine

/-- Anisotropy persists over a purely transcendental extension. -/
theorem anisotropic_pure {K : Type} [Field K] [Infinite K] {m n : ℕ} (a : Fin n → K)
    (ha : ∀ v : Fin n → K, (∑ i, a i * v i ^ 2) = 0 → v = 0) :
    let L := FractionRing (MvPolynomial (Fin m) K)
    ∀ v : Fin n → L, (∑ i, algebraMap K L (a i) * v i ^ 2) = 0 → v = 0 := by
  classical
  intro L v he
  let R := MvPolynomial (Fin m) K
  let S := nonZeroDivisors R
  let D := IsLocalization.commonDenom S Finset.univ v
  let d : R := D
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero D.2
  let numer := fun i : Fin n =>
    IsLocalization.integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hn (i : Fin n) :
      algebraMap R L (numer i) = algebraMap R L d * v i := by
    simpa only [numer, d, D, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hC (c : K) : algebraMap R L (MvPolynomial.C c) = algebraMap K L c := by
    rw [IsScalarTower.algebraMap_apply K R L]
    rfl
  have hp : (∑ i, MvPolynomial.C (a i) * numer i ^ 2) = 0 := by
    apply IsFractionRing.injective R L
    simp only [map_zero, map_sum, map_mul, map_pow, hn, hC]
    rw [← mul_zero ((algebraMap R L d)^2), ← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext i
  have hz : numer i = 0 := by
    apply MvPolynomial.funext
    intro r
    rw [map_zero]
    have hr := congrArg (MvPolynomial.eval r) hp
    simp only [map_zero, map_sum, map_mul, map_pow, MvPolynomial.eval_C] at hr
    exact congrFun (ha (fun j => MvPolynomial.eval r (numer j)) hr) i
  have h := hn i
  rw [hz, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hd)

end Nine

namespace Nine

variable {K : Type} [Field K] {m n : ℕ}

def Frame (a : Fin m → K) (d : Fin n → K) : Prop :=
  (∀ i, d i ≠ 0) ∧ ∃ u : Fin n → Fin m → K,
    ∀ i j, (∑ k, a k * u i k * u j k) = if i = j then d i else 0

end Nine

namespace Nine

variable {K : Type} [Field K] {m n : ℕ}

namespace Five

def B (a x y : Fin m → K) : K := ∑ i, a i * x i * y i

lemma symm (a x y : Fin m → K) : B a x y = B a y x := by
  unfold B
  exact Finset.sum_congr rfl fun i _ => by ring

lemma self (a x : Fin m → K) : B a x x = ∑ i, a i * x i ^ 2 := by
  simp only [B, sq, mul_assoc]

lemma find (a : Fin m → K) (u : Fin n → Fin m → K) (h : n < m) :
    ∃ x : Fin m → K, x ≠ 0 ∧ ∀ i, B a (u i) x = 0 := by
  let f : (Fin m → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x i => B a (u i) x
      map_add' := by
        intro x y
        funext i
        simp [B, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext i
        simp only [B, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  by_contra! hn
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    obtain ⟨i, hi⟩ := hn x hne
    exact hi (congrFun (LinearMap.mem_ker.mp hx) i)
  have hm := LinearMap.finrank_le_finrank_of_injective hi
  simp at hm
  omega

def Gram (a : Fin m → K) (d : Fin n → K) (u : Fin n → Fin m → K) : Prop :=
  ∀ i j, B a (u i) (u j) = if i = j then d i else 0

lemma cons {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (hu : Gram a d u) {x : Fin m → K} {r : K} (hx : B a x x = r)
    (ho : ∀ i, B a (u i) x = 0) :
    Gram a (Fin.cons r d) (Fin.cons x u) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [hx]
  · next j => simp [symm a x, ho, (Fin.succ_ne_zero j).symm]
  · simp [ho]
  · simp [hu _ _]

def extend {E : Type} [Field E] (f : K →+* E) (u : Fin n → Fin m → K) :=
  fun i => f ∘ u i

lemma map_B {E : Type} [Field E] (f : K →+* E) (a x y : Fin m → K) :
    B (f ∘ a) (f ∘ x) (f ∘ y) = f (B a x y) := by
  simp only [B, map_sum, map_mul, Function.comp_apply]

lemma Gram.map {E : Type} [Field E] (f : K →+* E)
    {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) : Gram (f ∘ a) (f ∘ d) (extend f u) := by
  intro i j
  unfold extend
  rw [map_B, h i j, apply_ite f, map_zero]
  rfl

def comb (u : Fin n → Fin m → K) (x : Fin n → K) : Fin m → K :=
  fun k => ∑ i, x i * u i k

lemma comb_right (a y : Fin m → K) (u : Fin n → Fin m → K) (x : Fin n → K) :
    B a y (comb u x) = ∑ i, x i * B a y (u i) := by
  simp only [B, comb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma row {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) (x : Fin n → K) (j : Fin n) :
    B a (u j) (comb u x) = x j * d j := by
  rw [comb_right]
  simp [h j, mul_ite]

lemma comb_zero {a : Fin m → K} {d : Fin n → K} {u : Fin n → Fin m → K}
    (h : Gram a d u) (hd : ∀ i, d i ≠ 0)
    (x : Fin n → K) (hx : comb u x = 0) : x = 0 := by
  funext j
  have hz := row h x j
  rw [hx] at hz
  exact (mul_eq_zero.mp (show x j * d j = 0 from hz.symm.trans (by simp [B]))).resolve_right (hd j)

lemma right_add (a x y z : Fin m → K) : B a x (y + z) = B a x y + B a x z := by
  simp [B, mul_add, Finset.sum_add_distrib]

end Five

open Five

end Nine

open scoped TensorProduct

namespace Nine

noncomputable section

abbrev GenericField := FractionRing (MvPolynomial (Fin 9) ℚ)

def genericForm (i : Fin 9) : GenericField :=
  algebraMap (MvPolynomial (Fin 9) ℚ) GenericField (MvPolynomial.X i)

theorem generic_embed {E : Type} [Field E] [CharZero E] (b : Fin 9 → E)
    (h : AlgebraicIndependent ℚ b) :
    ∃ f : GenericField →+* E, f ∘ genericForm = b := by
  let g : GenericField →ₐ[ℚ] E := IsFractionRing.liftAlgHom
    (g := MvPolynomial.aeval b) (algebraicIndependent_iff_injective_aeval.mp h)
  refine ⟨g.toRingHom, funext fun i => ?_⟩
  change g (algebraMap _ GenericField (MvPolynomial.X i)) = _
  simp [g, IsFractionRing.liftAlgHom_apply]

end
end Nine

namespace Nine

open Five

lemma comb_pair {K : Type} [Field K] {m n : ℕ} {a : Fin m → K} {d : Fin n → K}
    {u : Fin n → Fin m → K} (hu : Gram a d u) (x y : Fin n → K) :
    B a (comb u x) (comb u y) = B d x y := by
  rw [comb_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Five.symm, row hu]
  ring

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m n l : ℕ}

lemma Gram_append {a : Fin m → K} {d : Fin n → K} {e : Fin l → K}
    {u : Fin n → Fin m → K} {v : Fin l → Fin m → K}
    (hu : Gram a d u) (hv : Gram a e v) (h : ∀ i j, B a (u i) (v j) = 0) :
    Gram a (Fin.append d e) (Fin.append u v) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp [hu _ _]
  · next i j =>
      rw [if_neg (by simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega)]
      simp [h i j]
  · next i j =>
      rw [if_neg (by simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega)]
      simp [Five.symm a (v i), h j i]
  · simp [hv _ _]

end Nine

namespace Nine

open Five

variable {K : Type} [Field K]

lemma B_add_norm {n : ℕ} (d x y : Fin n → K) :
    B d (x+y) (x+y) = B d x x + B d y y + 2 * B d x y := by
  rw [right_add, Five.symm d (x+y) x, Five.symm d (x+y) y,
    right_add, right_add, Five.symm d y x]
  ring

variable [NeZero (2 : K)]

end Nine

namespace Nine

open Five

lemma scale_norm {K : Type} [Field K] {n : ℕ} (b x : Fin n → K) (t : K) :
    B b (t • x) (t • x) = t^2 * B b x x := by
  simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Nine

namespace Nine.Spin

open Five
open scoped TensorProduct

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}

lemma map_head {L : Type} [Field L] (f : K →+* L) (a : K) (d : Fin n → K) :
    f ∘ (Fin.cons a d : Fin (n+1) → K) = Fin.cons (f a) (f ∘ d) := by
  funext i
  cases i using Fin.cases <;> simp

end Nine.Spin

namespace Nine.Spin

open Five

variable {K : Type} [Field K] {n : ℕ} {a s : K} {d : Fin n → K}

lemma head_ne (ha : a ≠ 0) (hd : ∀ i, d i ≠ 0) :
    ∀ i, (Fin.cons a d : Fin (n+1) → K) i ≠ 0 := by
  intro i
  cases i using Fin.cases <;> simp [ha, hd]

end Nine.Spin

namespace Nine.Spin

open scoped TensorProduct

variable {K : Type} [Field K] {n : ℕ}

lemma coeff_ne {b : Fin n → K} (hb : NoZero b) (i : Fin n) : b i ≠ 0 := by
  intro hi
  have he : (Pi.single i 1 : Fin n → K) = 0 :=
    hb _ (by simp [Pi.single_apply, hi])
  exact (one_ne_zero (α := K)) (by simpa using congrFun he i)

variable [NeZero (2 : K)]

end Nine.Spin

namespace Nine

open Five

variable {K : Type} [Field K] {n m l : ℕ} {a : Fin m → K} {d : Fin n → K}

lemma Frame.map {L : Type} [Field L] (h : Frame a d) (f : K →+* L) :
    Frame (f ∘ a) (f ∘ d) := by
  obtain ⟨hd, u, hu⟩ := h
  exact ⟨fun i => (map_ne_zero_iff _ f.injective).mpr (hd i), extend f u,
    Gram.map f (show Gram a d u from hu)⟩

lemma B_sub_right (a x y z : Fin m → K) :
    B a x (y-z) = B a x y - B a x z := by
  simp [B, mul_sub, Finset.sum_sub_distrib]

lemma B_smul_right (a x y : Fin m → K) (t : K) :
    B a x (t • y) = t * B a x y := by
  simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma orthog_point (ha : ∀ i, a i ≠ 0) (x : Fin m → K) (hx : x ≠ 0) :
    ∃ y, B a x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨Pi.single i 1, ?_⟩
  simpa [B, Pi.single_apply, mul_ite] using mul_ne_zero (ha i) hi

variable [NeZero (2 : K)]

lemma orthog_regular (ha : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    {u : Fin n → Fin m → K} (hu : Gram a d u) (hn : n < m) :
    ∃ z, B a z z ≠ 0 ∧ ∀ i, B a (u i) z = 0 := by
  obtain ⟨x, hx, ho⟩ := Five.find a u hn
  obtain ⟨y, hy⟩ := orthog_point ha x hx
  let k (i) := B a (u i) y / d i
  let w := y - comb u k
  have hw (i) : B a (u i) w = 0 := by
    unfold w
    rw [B_sub_right, row hu, show k i = _ from rfl, div_mul_cancel₀ _ (hd i), sub_self]
  have hr : B a x w ≠ 0 := by
    unfold w
    rw [B_sub_right, comb_right]
    simpa only [fun i => (Five.symm a x (u i)).trans (ho i), mul_zero,
      Finset.sum_const_zero, sub_zero] using hy
  by_contra! h
  have qx : B a x x = 0 := by
    by_contra hn'
    obtain ⟨i, hi⟩ := h x hn'
    exact hi (ho i)
  have qw : B a w w = 0 := by
    by_contra hn'
    obtain ⟨i, hi⟩ := h w hn'
    exact hi (hw i)
  have q : B a (x+w) (x+w) ≠ 0 := by
    rw [B_add_norm, qx, qw, zero_add, zero_add]
    exact mul_ne_zero (two_ne_zero' K) hr
  obtain ⟨i, hi⟩ := h _ q
  exact hi (by rw [right_add, ho, hw, zero_add])

lemma extend_regular (ha : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    {u : Fin n → Fin m → K} (hu : Gram a d u) (l : ℕ) (hn : n + l ≤ m) :
    ∃ (e : Fin l → K) (v : Fin l → Fin m → K), (∀ i, e i ≠ 0) ∧ Gram a e v ∧
      ∀ i j, B a (u i) (v j) = 0 := by
  induction l with
  | zero =>
    exact ⟨0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ j => Fin.elim0 j⟩
  | succ l ih =>
    obtain ⟨e, v, he, hv, h⟩ := ih (by omega)
    have hde (i) : Fin.append d e i ≠ 0 := by
      cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> first
        | apply hd
        | apply he
    obtain ⟨z, hz, ho⟩ := orthog_regular ha hde (Gram_append hu hv h) (by omega)
    have hzu (i) : B a (u i) z = 0 := by simpa only [Fin.append_left] using ho (Fin.castAdd l i)
    have hzv (i) : B a (v i) z = 0 := by simpa only [Fin.append_right] using ho (Fin.natAdd n i)
    refine ⟨_, _, Spin.head_ne hz he, Five.cons hv rfl hzv, fun i j => ?_⟩
    cases j using Fin.cases <;> simp [hzu, h]

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m n : ℕ}

def hyp (c : K) (r : Fin n → K) : Fin (n+2) → K := Fin.cons c (Fin.cons (-c) r)

lemma hyp_map {L : Type} [Field L] (f : K →+* L) (c : K) (r : Fin n → K) :
    f ∘ hyp c r = hyp (f c) (f ∘ r) := by
  unfold hyp
  rw [Spin.map_head, Spin.map_head, map_neg]

lemma frame_hyp_ne {a : Fin m → K} {d : Fin n → K} {c : K}
    (h : Frame a (hyp c d)) : c ≠ 0 ∧ ∀ i, d i ≠ 0 :=
  ⟨h.1 0, fun i => h.1 i.succ.succ⟩

lemma B_sub_norm (a x y : Fin m → K) :
    B a (x-y) (x-y) = B a x x + B a y y - 2*B a x y := by
  rw [B_sub_right, Five.symm a (x-y) x, Five.symm a (x-y) y,
    B_sub_right, B_sub_right, Five.symm a y x]
  ring

lemma hyp_pair (a : Fin m → K) (ha : ∀ i, a i ≠ 0) (h : ¬ NoZero a) :
    ∃ (c : K) (y z : Fin m → K), c ≠ 0 ∧ B a y y = c ∧ B a z z = -c ∧ B a y z = 0 := by
  unfold NoZero at h
  push Not at h
  obtain ⟨x, hx, hn⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let y := (Pi.single i 1 : Fin m → K)
  have hy : B a y y = a i := by simp [B, y, Pi.single_apply]
  have hxy : B a x y ≠ 0 := by
    simpa [B, y, Pi.single_apply, mul_ite] using mul_ne_zero (ha i) hi
  let t := a i / B a x y
  have he : B a (t • x) y = a i := by
    rw [Five.symm, B_smul_right, Five.symm]
    exact div_mul_cancel₀ _ hxy
  refine ⟨a i, y, t • x - y, ha i, hy, ?_, ?_⟩
  · rw [B_sub_norm, he, hy, scale_norm, Five.self, hx]
    ring
  · rw [B_sub_right, Five.symm, he, hy, sub_self]

theorem split_hyp [NeZero (2 : K)] (a : Fin (n+2) → K)
    (ha : ∀ i, a i ≠ 0) (h : ¬ NoZero a) :
    ∃ c : K, ∃ d : Fin n → K, Frame a (hyp c d) := by
  obtain ⟨c, y, z, hc, hy, hz, ho⟩ := hyp_pair a ha h
  have hnc := neg_ne_zero.mpr hc
  have hu : Gram a ![c, -c] ![y,z] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hy, hz, ho, (Five.symm a z y).trans ho]
  have hd (i : Fin 2) : ![c, -c] i ≠ 0 := by
    fin_cases i <;> simp [hc]
  obtain ⟨d, v, hd', hv, hv'⟩ := extend_regular ha hd hu n (by omega)
  have hzy : B a z y = 0 := (Five.symm _ _ _).trans ho
  have hzy' (j) : B a (v j) z = 0 := (Five.symm _ _ _).trans (hv' 1 j)
  have hyy' (j) : B a (v j) y = 0 := (Five.symm _ _ _).trans (hv' 0 j)
  refine ⟨c, d, Spin.head_ne hc (Spin.head_ne hnc hd'), _,
    Five.cons (Five.cons hv hz hzy') hy ?_⟩
  intro i
  cases i using Fin.cases <;> simp [hzy, hyy']

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m : ℕ}

lemma map_ne_diag {L : Type} [Field L] (f : K →+* L) {v : Fin m → K}
    (hv : ∀ i, v i ≠ 0) (i) : (f ∘ v) i ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hv i)

variable [NeZero (2 : K)]

end Nine

namespace Nine

open Polynomial

variable {K : Type} [Field K] {n : ℕ} {a : Fin n → K}

/-- The norm of a polynomial vector with a unit coordinate has degree
twice the largest coordinate degree if the scalar form is anisotropic. -/
theorem NoZero.degree (ha : NoZero a) (u : Fin n → K[X]) (j : Fin n) (hj : u j = 1) :
    ∃ k, (∑ i, C (a i) * u i ^ 2) ≠ 0 ∧
      (∑ i, C (a i) * u i ^ 2).natDegree = 2 * (u k).natDegree := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨j, Finset.mem_univ j⟩ (fun i => (u i).natDegree)
  have top (i : Fin n) : (u i).natDegree ≤ (u k).natDegree :=
    hk ▸ Finset.le_sup (f := fun t => (u t).natDegree) (Finset.mem_univ i)
  let f := ∑ i, C (a i) * u i ^ 2
  have htop : f.coeff (2 * (u k).natDegree) ≠ 0 := by
    intro he
    unfold f at he
    rw [finsetSum_coeff] at he
    have he' : (∑ i, a i * (u i).coeff (u k).natDegree ^ 2) = 0 := by
      rw [← he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_pow_of_natDegree_le (top i)]
    have hz := ha (fun i => (u i).coeff (u k).natDegree) he'
    have hz' : (u k).coeff (u k).natDegree = 0 := congrFun hz k
    rw [coeff_natDegree, leadingCoeff_eq_zero] at hz'
    have hj' : (u j).coeff (u k).natDegree = 0 := congrFun hz j
    simp [hj, hz'] at hj'
  refine ⟨k, ?_, le_antisymm ?_ (le_of_not_gt fun h => htop (coeff_eq_zero_of_natDegree_lt h))⟩
  · change f ≠ 0
    exact fun hf => htop (by rw [hf, coeff_zero])
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (top i)

theorem NoZero.no_odd_divisor (ha : NoZero a) (p : K[X]) (hp : Odd p.natDegree)
    (u : Fin n → K[X]) (j : Fin n) (hj : u j = 1) :
    ¬ p ∣ ∑ i, C (a i) * u i ^ 2 := by
  intro h
  have hp' := Nat.odd_iff.mp hp
  have hp0 : p.natDegree ≠ 0 := by omega
  have hpne : p ≠ 0 := by rintro rfl; simp at hp0
  let v (i : Fin n) := u i % p
  have hv : v j = 1 := by
    rw [show v j = u j % p from rfl, hj, mod_eq_self_iff hpne, degree_one]
    exact natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp0)
  have hvd : p ∣ ∑ i, C (a i) * v i ^ 2 := by
    apply (dvd_sub_left h).mp
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub, sq_sub_sq]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    unfold v
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    exact ⟨-(u i / p), by ring⟩
  obtain ⟨k, hne, hdeg⟩ := ha.degree v j hv
  obtain ⟨g, hg⟩ := hvd
  have hgne : g ≠ 0 := by rintro rfl; simp [hg] at hne
  rw [hg, natDegree_mul hpne hgne] at hdeg
  have hk : (v k).natDegree < p.natDegree := natDegree_mod_lt _ hp0
  have hlt : g.natDegree < p.natDegree := by omega
  have hgo : Odd g.natDegree := Nat.odd_iff.mpr (by omega)
  exact ha.no_odd_divisor g hgo v j hv ⟨p, hg.trans (mul_comm _ _)⟩
termination_by p.natDegree
decreasing_by exact hlt

end Nine

namespace Nine

open Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} {a : Fin n → K}

/-- Even when the ambient extension is large, an isotropic vector cannot
have all its coordinates in a simple subextension of odd degree. -/
theorem NoZero.simple_odd (ha : NoZero a) (x : L) (hx : IsIntegral K x)
    (hd : Odd (minpoly K x).natDegree)
    (v : Fin n → L) (hv : ∀ i, v i ∈ K⟮x⟯) (he : (∑ i, algebraMap K L (a i) * v i ^ 2) = 0) :
    v = 0 := by
  by_contra hn
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hn
  have h (i : Fin n) : ∃ f : K[X], aeval x f = v i / v j := by
    have hm : v i / v j ∈ K⟮x⟯.toSubalgebra :=
      show v i / v j ∈ K⟮x⟯ from div_mem (hv i) (hv j)
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hm
    exact hm
  choose f hf using h
  let u (i : Fin n) := if i = j then (1 : K[X]) else f i
  have hu (i) : aeval x (u i) = v i / v j := by
    by_cases h' : i = j
    · subst i
      simp [u, div_self hj]
    · simp [u, h', hf]
  apply ha.no_odd_divisor _ hd u j (by simp [u])
  apply minpoly.dvd K x
  simp only [map_sum, map_mul, aeval_C, map_pow, hu, div_pow, ← mul_div_assoc,
    ← Finset.sum_div, he, zero_div]

end Nine

namespace Nine

open Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} {a : Fin n → K}

/-- Springer's odd-degree theorem for diagonal quadratic forms. No
separability assumption is needed. -/
theorem NoZero.odd (ha : NoZero a) [FiniteDimensional K L] (hd : Odd (Module.finrank K L)) :
    NoZero (algebraMap K L ∘ a) := by
  let P (E : IntermediateField K L) := ∀ v : Fin n → L, (∀ i, v i ∈ E) →
    (∑ i, algebraMap K L (a i) * v i ^ 2) = 0 → v = 0
  have base : P ⊥ := by
    intro v hv he
    exact ha.simple_odd 0 (isIntegral_zero) (by simp) v
      (fun i => (bot_le : (⊥ : IntermediateField K L) ≤ K⟮(0 : L)⟯) (hv i)) he
  have step (E : IntermediateField K L) (x : L) (ih : P E) : P ((↥E)⟮x⟯.restrictScalars K) := by
    have hE : NoZero (algebraMap K E ∘ a) := by
      intro u hu
      have he := congrArg (algebraMap E L) hu
      simp only [Function.comp_apply, map_zero, map_sum, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply K E L] at he
      have hz := ih (fun i => u i) (fun i => (u i).property) he
      exact funext fun i => Subtype.ext (congrFun hz i)
    have hi : IsIntegral E x := Algebra.IsIntegral.isIntegral _
    have hd' : Odd (minpoly E x).natDegree := by
      rw [← adjoin.finrank hi]
      apply (hd.of_dvd_nat (m := Module.finrank E L) ?_).of_dvd_nat
      · exact ⟨Module.finrank (↥E)⟮x⟯ L, (Module.finrank_mul_finrank E (↥E)⟮x⟯ L).symm⟩
      · exact ⟨Module.finrank K E, by rw [mul_comm, Module.finrank_mul_finrank]⟩
    intro v hv he
    apply hE.simple_odd x hi hd' v hv
    simpa only [Function.comp_apply, ← IsScalarTower.algebraMap_apply K E L] using he
  intro v he
  exact induction_on_adjoin P base step ⊤ v (fun _ => mem_top) he

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m n k : ℕ} {a : Fin m → K} {d : Fin n → K}

/-- A point of the orthogonal Grassmannian, given with an ordered basis. -/
def IsotropicSpace (a : Fin m → K) (k : ℕ) : Prop :=
  ∃ f : (Fin k → K) →ₗ[K] (Fin m → K), Function.Injective f ∧
    ∀ x y, B a (f x) (f y) = 0

def WittBound (a : Fin m → K) (k : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] (Fin m → K)), Function.Injective f →
    (∀ x y, B a (f x) (f y) = 0) → Module.finrank K V ≤ k

lemma WittBound.le (h : WittBound a k) (hs : IsotropicSpace a n) : n ≤ k := by
  obtain ⟨f, hi, hf⟩ := hs
  simpa using h _ f hi hf

lemma NoZero.witt (h : NoZero a) : WittBound a 0 := by
  intro V _ _ _ f hi hf
  have h0 (x : V) : x = 0 := hi ((h (f x) ((Five.self a (f x)).symm.trans (hf x x))).trans
    (map_zero f).symm)
  have _ : Subsingleton V := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  exact Module.finrank_zero_of_subsingleton.le

lemma B_hyp (c : K) (x y : Fin (m+2) → K) : B (hyp c a) x y =
    c * x 0 * y 0 + (-c) * x 1 * y 1 +
      B a (fun i => x i.succ.succ) (fun i => y i.succ.succ) := by
  unfold B hyp
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [add_assoc]

lemma WittBound.add_hyp (h : WittBound a k) {c : K} (hc : c ≠ 0) :
    WittBound (hyp c a) (k+1) := by
  intro V _ _ _ f hi hf
  classical
  let u := (LinearMap.proj (R := K) 0).comp f
  let w := (LinearMap.proj (R := K) 1).comp f
  let g : V →ₗ[K] (Fin m → K) := LinearMap.pi fun i =>
    (LinearMap.proj i.succ.succ).comp f
  have he (x y) : c * u x * u y + (-c) * w x * w y + B a (g x) (g y) = 0 := by
    exact (B_hyp (a := a) c (f x) (f y)).symm.trans (hf x y)
  let p := if u = w then u else u - w
  have hu (x : LinearMap.ker p) : u x = w x := by
    have hx := LinearMap.mem_ker.mp x.property
    by_cases h' : u = w
    · rw [h']
    · simpa only [p, if_neg h', LinearMap.sub_apply, sub_eq_zero] using hx
  have hg : Function.Injective (g.comp (LinearMap.ker p).subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hxg : g x = 0 := LinearMap.mem_ker.mp hx
    have hxu : u x = 0 := by
      by_cases h' : u = w
      · simpa only [p, if_pos h'] using LinearMap.mem_ker.mp x.property
      · by_contra hn
        apply h'
        ext y
        have hev := he x y
        rw [← hu x, hxg, show B a 0 (g y) = 0 by simp [B], add_zero] at hev
        apply mul_left_cancel₀ (mul_ne_zero hc hn)
        linear_combination hev
    apply Subtype.ext
    apply hi
    change f x.val = f 0
    rw [map_zero]
    funext i
    cases i using Fin.cases
    · exact hxu
    · next j =>
      cases j using Fin.cases
      · exact (hu x).symm.trans hxu
      · exact congrFun hxg _
  have hr := h _ _ hg (by
    intro x y
    have e := he x y
    rw [hu x, hu y] at e
    change B a (g x) (g y) = 0
    linear_combination e)
  have hb := Submodule.finrank_le (LinearMap.range p)
  rw [Module.finrank_self] at hb
  rw [← LinearMap.finrank_range_add_finrank_ker p]
  omega

end Nine

namespace Nine

open Five

variable {K : Type} [Field K] {m n k : ℕ} {a : Fin m → K} {d : Fin n → K}

theorem Frame.linear (h : Frame a d) :
    ∃ f : (Fin n → K) →ₗ[K] (Fin m → K), Function.Injective f ∧
      ∀ x y, B a (f x) (f y) = B d x y := by
  obtain ⟨hd, u, hu⟩ := h
  change Gram a d u at hu
  let T : (Fin n → K) →ₗ[K] (Fin m → K) :=
    { toFun := comb u
      map_add' := by
        intro x y
        funext i
        simp [comb, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext i
        simp [comb, Finset.mul_sum, mul_assoc] }
  refine ⟨T, ?_, comb_pair hu⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  exact comb_zero hu hd x (LinearMap.mem_ker.mp hx)

lemma Frame.space (h : Frame a d) (hs : IsotropicSpace d k) : IsotropicSpace a k := by
  obtain ⟨f, hi, hf⟩ := h.linear
  obtain ⟨g, hj, hg⟩ := hs
  exact ⟨f.comp g, hi.comp hj, fun x y => (hf _ _).trans (hg x y)⟩

lemma Frame.witt {b : Fin m → K} (h : Frame a b) (hw : WittBound b k) : WittBound a k := by
  obtain ⟨f, hi, hf⟩ := h.linear
  let e := LinearEquiv.ofBijective f ⟨hi, LinearMap.surjective_of_injective hi⟩
  intro V _ _ _ g hj hg
  refine hw V (e.symm.toLinearMap.comp g) (e.symm.injective.comp hj) ?_
  intro x y
  change B b (e.symm (g x)) (e.symm (g y)) = 0
  rw [← hf]
  change B a (e (e.symm (g x))) (e (e.symm (g y))) = 0
  rw [e.apply_symm_apply, e.apply_symm_apply, hg]

lemma IsotropicSpace.add_hyp (h : IsotropicSpace a k) (c : K) :
    IsotropicSpace (hyp c a) (k+1) := by
  obtain ⟨f, hi, hf⟩ := h
  let t : (Fin (k+1) → K) →ₗ[K] (Fin k → K) := LinearMap.pi fun i => LinearMap.proj i.succ
  let g : (Fin (k+1) → K) →ₗ[K] (Fin (m+2) → K) :=
    { toFun := fun x => Fin.cons (x 0) (Fin.cons (x 0) (f (t x)))
      map_add' := by
        intro x y
        funext i
        cases i using Fin.cases
        · simp
        · next j => cases j using Fin.cases <;> simp
      map_smul' := by
        intro r x
        funext i
        cases i using Fin.cases
        · simp
        · next j => cases j using Fin.cases <;> simp }
  have hl (x) (i : Fin m) : g x i.succ.succ = f (t x) i := by
    simp [g]
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy
    have he : t x = t y := hi (by
      funext i
      rw [← hl, ← hl, hxy])
    funext i
    cases i using Fin.cases
    · exact congrFun hxy 0
    · exact congrFun he _
  · intro x y
    rw [B_hyp]
    simp only [hl]
    change c * x 0 * y 0 + (-c) * x 0 * y 0 + B a (f (t x)) (f (t y)) = 0
    rw [hf]
    ring

end Nine

namespace Nine

open Five Module Submodule

variable {K : Type} [Field K] {m k : ℕ} {a : Fin m → K}

/-- Field-valued points of the orthogonal Grassmannian. -/
structure OGr (a : Fin m → K) (k : ℕ) where
  carrier : Submodule K (Fin m → K)
  dim : finrank K carrier = k
  perp : ∀ x ∈ carrier, ∀ y ∈ carrier, B a x y = 0

theorem space_iff : IsotropicSpace a k ↔ Nonempty (OGr a k) := by
  constructor
  · rintro ⟨f, hi, hf⟩
    refine ⟨f.range, by rw [LinearMap.finrank_range_of_inj hi]; simp, ?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hf x y
  · rintro ⟨A⟩
    let e := LinearEquiv.ofFinrankEq (R := K) (Fin k → K) A.carrier (by simp [A.dim])
    exact ⟨A.carrier.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective,
      fun x y => A.perp _ (e x).property _ (e y).property⟩

namespace OGr

theorem ext {A U : OGr a k} (h : A.carrier = U.carrier) : A = U := by
  cases A
  cases U
  congr

def Meets (A U : OGr a 3) : Prop := 2 ≤ finrank K (A.carrier ⊓ U.carrier : Submodule K _)

lemma Meets.symm {A U : OGr a 3} (h : A.Meets U) : U.Meets A := by
  unfold Meets at *
  rwa [inf_comm]

def pair (a x : Fin m → K) : (Fin m → K) →ₗ[K] K where
  toFun := B a x
  map_add' := right_add a x
  map_smul' c y := B_smul_right a x y c

lemma cut_dim (A : OGr a 3) (p : (Fin m → K) →ₗ[K] K)
    (hp : ∃ v ∈ A.carrier, p v ≠ 0) :
    finrank K (A.carrier ⊓ p.ker : Submodule K _) = 2 := by
  obtain ⟨v, hv, h⟩ := hp
  have hlt : finrank K (A.carrier ⊓ p.ker : Submodule K _) < 3 := by
    by_contra! h'
    have e := eq_of_le_of_finrank_le (inf_le_left (a := A.carrier) (b := p.ker))
      (A.dim.le.trans h')
    exact h (LinearMap.mem_ker.mp ((inf_eq_left.mp e) hv))
  have hu := finrank_sup_add_finrank_inf_eq A.carrier p.ker
  rw [A.dim] at hu
  have hf := LinearMap.finrank_range_add_finrank_ker p
  have hl := Submodule.finrank_le p.range
  rw [Module.finrank_self] at hl
  have ht := Submodule.finrank_le (A.carrier ⊔ p.ker : Submodule K _)
  omega

lemma adjoin_line {W : Submodule K (Fin m → K)} (hw : finrank K W = 2)
    (ho : ∀ z ∈ W, ∀ y ∈ W, B a z y = 0) (x : Fin m → K)
    (hx : x ∉ W) (hz : B a x x = 0) (hp : ∀ z ∈ W, B a x z = 0) :
    ∃ U : OGr a 3, U.carrier = W ⊔ K ∙ x := by
  have hd := disjoint_span_singleton_of_notMem hx
  have hn : x ≠ 0 := fun he => hx (he ▸ W.zero_mem)
  refine ⟨⟨W ⊔ K ∙ x, ?_, ?_⟩, rfl⟩
  · have h := finrank_sup_add_finrank_inf_eq W (K ∙ x)
    rw [hd.eq_bot, finrank_bot, hw, finrank_span_singleton hn] at h
    omega
  · intro u hu v hv
    obtain ⟨z, hzw, _, h1, rfl⟩ := mem_sup.mp hu
    obtain ⟨y, hyw, _, h2, rfl⟩ := mem_sup.mp hv
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp h1
    obtain ⟨d, rfl⟩ := mem_span_singleton.mp h2
    rw [right_add, B_smul_right, Five.symm, right_add, B_smul_right, Five.symm a y x,
      Five.symm a _ x, right_add, B_smul_right, hz, hp _ hzw, hp _ hyw, ho _ hyw _ hzw]
    ring

theorem incident_unique (A : OGr a 3) (x : Fin m → K) (hz : B a x x = 0)
    (h : ∃ v ∈ A.carrier, B a x v ≠ 0) :
    ∃! U : OGr a 3, x ∈ U.carrier ∧ A.Meets U := by
  let W := A.carrier ⊓ (pair a x).ker
  have hw : finrank K W = 2 := A.cut_dim _ h
  have hx : x ∉ A.carrier := by
    obtain ⟨v, hv, hn⟩ := h
    exact fun he => hn (A.perp x he v hv)
  obtain ⟨U, hU⟩ := adjoin_line hw (fun _ h1 _ h2 => A.perp _ h1.1 _ h2.1)
    x (fun he => hx he.1) hz (fun _ h1 => h1.2)
  refine ⟨U, ⟨hU ▸ ?_, ?_⟩, ?_⟩
  · exact Submodule.mem_sup_right (mem_span_singleton_self _)
  · unfold Meets
    rw [hU, ← hw]
    exact finrank_mono (le_inf inf_le_left le_sup_left)
  · rintro V ⟨hxV, hV⟩
    have he : V.carrier ⊓ A.carrier = W := by
      apply eq_of_le_of_finrank_le
      · exact fun y hy => ⟨hy.2, V.perp x hxV y hy.1⟩
      · rw [hw]
        exact hV.symm
    symm
    apply OGr.ext
    apply eq_of_le_of_finrank_le _ (by rw [V.dim, U.dim])
    rw [hU, ← he]
    exact sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxV))

/-- In the special position where A is perpendicular to x the intersection
can be larger. The field of definition does not need to change. -/
theorem incident (A : OGr a 3) (x : Fin m → K) (hz : B a x x = 0) :
    ∃ U : OGr a 3, x ∈ U.carrier ∧ A.Meets U := by
  by_cases h : ∃ v ∈ A.carrier, B a x v ≠ 0
  · exact (A.incident_unique x hz h).exists
  push Not at h
  by_cases hx : x ∈ A.carrier
  · exact ⟨A, hx, by unfold Meets; rw [inf_idem, A.dim]; decide⟩
  have hn : A.carrier ≠ ⊥ := by
    have hh := A.dim
    intro he
    rw [he, finrank_bot] at hh
    omega
  obtain ⟨v, hv, hv0⟩ := A.carrier.ne_bot_iff.mp hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  let p : (Fin m → K) →ₗ[K] K := LinearMap.proj i
  let W := A.carrier ⊓ p.ker
  have hw : finrank K W = 2 := A.cut_dim p ⟨v, hv, hi⟩
  obtain ⟨U, hU⟩ := adjoin_line hw (fun _ h1 _ h2 => A.perp _ h1.1 _ h2.1)
    x (fun he => hx he.1) hz (fun y hy => h y hy.1)
  refine ⟨U, hU ▸ Submodule.mem_sup_right (mem_span_singleton_self _), ?_⟩
  unfold Meets
  rw [hU, ← hw]
  exact finrank_mono (le_inf inf_le_left le_sup_left)

end OGr
end Nine

namespace Nine

open IntermediateField Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]

/-- A finite generating tuple has full transcendence degree only if it is independent. -/
lemma independent_of_trdeg [Finite ι] (x : ι → L)
    (h : #ι ≤ Algebra.trdeg K (adjoin K (Set.range x))) : AlgebraicIndependent K x := by
  let A := Algebra.adjoin K (Set.range x)
  let E := adjoin K (Set.range x)
  have he := trdeg_add_eq K A (A := E)
  rw [trdeg_eq_zero (R := ↥A), add_zero] at he
  let y : ι → A := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  have ht : Algebra.adjoin K (Set.range y) = ⊤ := by
    have hy : Set.range y = (Subtype.val : A → L) ⁻¹' Set.range x := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact Set.mem_range_self i
      · rintro ⟨i, hi⟩
        exact ⟨i, Subtype.ext hi⟩
    rw [hy]
    exact Algebra.adjoin_adjoin_coe_preimage
  have _ : Algebra.IsIntegral (Algebra.adjoin K (Set.range y)) A := by
    apply Algebra.isIntegral_of_surjective
    intro z
    exact ⟨⟨z, by rw [ht]; trivial⟩, rfl⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K y
    (h.trans he.ge)
  exact hb.1.map' (f := A.val) Subtype.val_injective

lemma trdeg_of_relation [Fintype ι] {n : ℕ} (hc : Fintype.card ι = n+1) (x : ι → L)
    (hx : ¬ AlgebraicIndependent K x) : Algebra.trdeg K (adjoin K (Set.range x)) ≤ n := by
  apply Cardinal.lt_natCast_add_one_iff.mp
  have hl := lt_of_not_ge (mt (independent_of_trdeg x) hx)
  simpa [Cardinal.mk_fintype, hc] using hl

lemma trdeg_tower_bound (E : IntermediateField K L) (D : IntermediateField E L)
    {m n : ℕ} (he : Algebra.trdeg K E ≤ m) (hd : Algebra.trdeg E D ≤ n) :
    Algebra.trdeg K (D.restrictScalars K) ≤ ((m + n : ℕ) : Cardinal) := by
  have _ : FaithfulSMul E D := (faithfulSMul_iff_algebraMap_injective E D).mpr
    (algebraMap E D).injective
  change Algebra.trdeg K D ≤ _
  rw [← trdeg_add_eq K E, Nat.cast_add]
  exact add_le_add he hd

end Nine

namespace Nine

open MvPolynomial IntermediateField

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι] {n : ℕ}

lemma quad_trdeg (hn : Fintype.card ι = n+1) (d : ι → K) {c : K} (hc : c ≠ 0)
    (x : ι → L) (h : algebraMap K L c + ∑ i, algebraMap K L (d i) * x i ^ 2 = 0) :
    Algebra.trdeg K (adjoin K (Set.range x)) ≤ n := by
  apply trdeg_of_relation hn
  intro hi
  let P : MvPolynomial ι K := C c + ∑ i, C (d i) * X i ^ 2
  have he : aeval x P = 0 := by simpa [P] using h
  have hp : P = 0 := hi (he.trans (map_zero _).symm)
  exact hc (by simpa [P] using congrArg (eval (0 : ι → K)) hp)

lemma sum_off [DecidableEq ι] (j : ι) (f : ι → L) :
    ∑ i, f i = f j + ∑ i : {i : ι // i ≠ j}, f i := by
  rw [Fintype.sum_eq_add_sum_compl j]
  exact congrArg _ (Finset.sum_subtype _ (fun _ => by simp) _)

lemma card_off [DecidableEq ι] (j : ι) :
    Fintype.card {i : ι // i ≠ j} = Fintype.card ι - 1 := by
  simp [Ne, Fintype.card_subtype_compl]

theorem quad_linear_trdeg (hn : Fintype.card ι = n+2) (d b : ι → K)
    {c : K} (hc : c ≠ 0) (x : ι → L) (hb : ∃ i, b i ≠ 0)
    (h : algebraMap K L c + ∑ i, algebraMap K L (d i) * x i ^ 2 = 0)
    (h' : ∑ i, algebraMap K L (b i) * x i = 0) :
    Algebra.trdeg K (adjoin K (Set.range x)) ≤ n := by
  classical
  obtain ⟨j, hj⟩ := hb
  let I := {i : ι // i ≠ j}
  let y (i : I) := x i
  let p : MvPolynomial I K := -C (b j)⁻¹ * ∑ i : I, C (b i) * X i
  have he : aeval y p = x j := by
    rw [sum_off j] at h'
    simp only [p, map_mul, map_sum, map_neg, aeval_X, aeval_C, map_inv₀, y]
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h')]
    have hn' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hj
    rw [neg_mul_neg, inv_mul_cancel_left₀ hn']
  have hxy : adjoin K (Set.range x) = adjoin K (Set.range y) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = j
      · subst i
        rw [← he]
        apply algebra_adjoin_le_adjoin K (Set.range y)
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, rfl⟩
      exact subset_adjoin K (Set.range y) ⟨⟨i, hi⟩, rfl⟩
    · apply adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin K (Set.range x) (Set.mem_range_self i.val)
  rw [hxy]
  apply trdeg_of_relation (show Fintype.card I = n+1 by rw [card_off, hn]; omega)
  intro hi
  let P : MvPolynomial I K := C c + (C (d j) * p^2 + ∑ i : I, C (d i) * X i ^ 2)
  have h0 : aeval y P = 0 := by
    rw [sum_off j] at h
    simpa only [P, map_add, map_mul, map_sum, map_pow, aeval_C, aeval_X, he] using h
  have hp : P = 0 := hi (h0.trans (map_zero _).symm)
  exact hc (by simpa [P, p] using congrArg (eval (0 : I → K)) hp)

end Nine

namespace Nine.OGr

open Module Submodule

variable {K : Type} [Field K] {m : ℕ} {a : Fin m → K}

lemma pivot {W : Submodule K (Fin m → K)} (hw : 0 < finrank K W) :
    ∃ (i : Fin m) (u : Fin m → K), u ∈ W ∧ u i = 1 := by
  obtain ⟨x, hx, hx0⟩ := W.ne_bot_iff.mp (by intro he; rw [he, finrank_bot] at hw; omega)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  refine ⟨i, (x i)⁻¹ • x, W.smul_mem _ hx, ?_⟩
  exact inv_mul_cancel₀ hi

lemma kill_coordinate {W : Submodule K (Fin m → K)} (i : Fin m) :
    finrank K W ≤ 1 + finrank K (W ⊓ (LinearMap.proj i).ker : Submodule K _) := by
  let p : (Fin m → K) →ₗ[K] K := LinearMap.proj i
  have hu := finrank_sup_add_finrank_inf_eq W p.ker
  have hf := LinearMap.finrank_range_add_finrank_ker p
  have hl := Submodule.finrank_le p.range
  rw [Module.finrank_self] at hl
  have ht := Submodule.finrank_le (W ⊔ p.ker : Submodule K _)
  change finrank K W ≤ 1 + finrank K (W ⊓ p.ker : Submodule K _)
  omega

lemma two_rows {W : Submodule K (Fin m → K)} (hw : finrank K W = 2) :
    ∃ (i j : Fin m) (u v : Fin m → K), i ≠ j ∧ u ∈ W ∧ v ∈ W ∧
      u i = 1 ∧ u j = 0 ∧ v i = 0 ∧ v j = 1 := by
  obtain ⟨i, y, hy, hyi⟩ := pivot (show 0 < finrank K W by omega)
  have hp := kill_coordinate (W := W) i
  rw [hw] at hp
  obtain ⟨j, v, hv, hvj⟩ := pivot (show
    0 < finrank K (W ⊓ (LinearMap.proj i).ker : Submodule K _) by omega)
  have hvi : v i = 0 := hv.2
  have hij : i ≠ j := by rintro rfl; exact zero_ne_one (hvi.symm.trans hvj)
  exact ⟨i, j, y - y j • v, v, hij, W.sub_mem hy (W.smul_mem _ hv.1), hv.1,
    by simp [hvi, hyi], by simp [hvj], hvi, hvj⟩

lemma lines_grow {W : Submodule K (Fin m → K)} {x : Fin m → K} (hx : x ∉ W) :
    finrank K (W ⊔ K ∙ x : Submodule K _) = finrank K W + 1 := by
  have hd := disjoint_span_singleton_of_notMem hx
  have hn : x ≠ 0 := fun he => hx (he ▸ W.zero_mem)
  have h := finrank_sup_add_finrank_inf_eq W (K ∙ x)
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hn] at h
  exact h

lemma basis_two {i j : Fin m} {u v : Fin m → K} (hui : u i = 1)
    (hvi : v i = 0) (hvj : v j = 1) :
    finrank K (K ∙ v ⊔ K ∙ u : Submodule K _) = 2 := by
  have hv : v ≠ 0 := by intro he; simp [he] at hvj
  have hu : u ∉ K ∙ v := by
    rintro h
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp h
    simp [hvi] at hui
  rw [lines_grow hu, finrank_span_singleton hv]

end Nine.OGr

namespace Nine.OGr

open Five Module Submodule IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : Fin 7 → K}

lemma seven_rows (hd : ∀ i, d i ≠ 0) {i j : Fin 7} (hij : i ≠ j)
    (u v : Fin 7 → L) (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1)
    (hu : B (algebraMap K L ∘ d) u u = 0) (hv : B (algebraMap K L ∘ d) v v = 0)
    (ho : B (algebraMap K L ∘ d) v u = 0) :
    ∃ T : IntermediateField K L, Algebra.trdeg K T ≤ 7 ∧ (∀ l, u l ∈ T) ∧ ∀ l, v l ∈ T := by
  let j' : {l : Fin 7 // l ≠ i} := ⟨j, hij.symm⟩
  let I := {l : {l : Fin 7 // l ≠ i} // l ≠ j'}
  let k (l : I) := l.val.val
  have hI : Fintype.card I = 5 := by rw [card_off, card_off, Fintype.card_fin]
  let y (l : I) := v (k l)
  let x (l : I) := u (k l)
  let c (l : I) := d (k l)
  let E := adjoin K (Set.range y)
  have sum' (f : Fin 7 → L) : ∑ l, f l = f i + (f j + ∑ l : I, f (k l)) := by
    rw [sum_off i, sum_off j']
  have hy : algebraMap K L (d j) + ∑ l, algebraMap K L (c l) * y l ^ 2 = 0 := by
    rw [Five.self, sum'] at hv
    simpa only [Function.comp_apply, hvi, hvj, zero_pow (by decide : 2 ≠ 0), one_pow,
      mul_zero, mul_one, zero_add] using hv
  have he : Algebra.trdeg K E ≤ 4 := quad_trdeg (n := 4) hI c (hd j) y hy
  let z (l : I) : E := ⟨y l, subset_adjoin K (Set.range y) (Set.mem_range_self _)⟩
  let b (l : I) := algebraMap K E (c l) * z l
  have hb (l : I) : algebraMap E L (b l) = algebraMap K L (c l) * y l := by
    unfold b
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
    rfl
  have hn : ∃ l, b l ≠ 0 := by
    by_contra! hz
    have hw (l : I) : algebraMap K L (c l) * y l ^ 2 = 0 := by
      rw [sq, ← mul_assoc, ← hb, hz, map_zero, zero_mul]
    rw [Finset.sum_eq_zero (fun l _ => hw l), add_zero] at hy
    exact hd j ((map_eq_zero_iff _ (algebraMap K L).injective).mp hy)
  have hx : algebraMap E L (algebraMap K E (d i)) +
      ∑ l, algebraMap E L (algebraMap K E (c l)) * x l ^ 2 = 0 := by
    rw [Five.self, sum'] at hu
    simpa only [Function.comp_apply, hui, huj, zero_pow (by decide : 2 ≠ 0), one_pow,
      mul_zero, mul_one, zero_add, ← IsScalarTower.algebraMap_apply K E L] using hu
  have hx' : ∑ l, algebraMap E L (b l) * x l = 0 := by
    unfold B at ho
    rw [sum'] at ho
    simpa only [Function.comp_apply, hvi, huj, mul_zero, zero_mul, zero_add, hb] using ho
  let D := adjoin E (Set.range x)
  have hd' : Algebra.trdeg E D ≤ 3 :=
    quad_linear_trdeg (n := 3) hI (fun l => algebraMap K E (c l)) b
      ((map_ne_zero_iff _ (algebraMap K E).injective).mpr (hd i)) x hn hx hx'
  let T := D.restrictScalars K
  have he' : Algebra.trdeg K T ≤ ((4 + 3 : ℕ) : Cardinal) := trdeg_tower_bound E D he hd'
  have coords (w : Fin 7 → L) (hi : w i ∈ T) (hj : w j ∈ T)
      (h : ∀ l : I, w (k l) ∈ T) (l : Fin 7) : w l ∈ T := by
    by_cases hli : l = i
    · exact hli ▸ hi
    by_cases hlj : l = j
    · exact hlj ▸ hj
    exact h ⟨⟨l,hli⟩, fun h' => hlj (congrArg Subtype.val h')⟩
  refine ⟨T, by simpa using he', coords u (hui ▸ one_mem T) (huj ▸ zero_mem T) ?_,
    coords v (hvi ▸ zero_mem T) (hvj ▸ one_mem T) ?_⟩
  · exact fun l => subset_adjoin E (Set.range x) (Set.mem_range_self l)
  · exact fun l => D.algebraMap_mem (z l)

theorem seven_plane (hd : ∀ i, d i ≠ 0) (A : OGr (algebraMap K L ∘ d) 2) :
    ∃ (T : IntermediateField K L) (u v : Fin 7 → L),
      Algebra.trdeg K T ≤ 7 ∧ (∀ l, u l ∈ T) ∧ (∀ l, v l ∈ T) ∧
      A.carrier = L ∙ v ⊔ L ∙ u := by
  obtain ⟨i, j, u, v, hij, hu, hv, hui, huj, hvi, hvj⟩ := two_rows A.dim
  obtain ⟨T, ht, hut, hvt⟩ := seven_rows hd hij u v hui huj hvi hvj
    (A.perp _ hu _ hu) (A.perp _ hv _ hv) (A.perp _ hv _ hu)
  refine ⟨T, u, v, ht, hut, hvt, Eq.symm (eq_of_le_of_finrank_le ?_ ?_)⟩
  · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
  · rw [A.dim, basis_two hui hvi hvj]

end Nine.OGr

namespace Nine.OGr

open Five Module Submodule

variable {K : Type} [Field K] {m k : ℕ}

def pad (K : Type) [Field K] (m : ℕ) : (Fin m → K) →ₗ[K] (Fin (m+2) → K) where
  toFun := fun v => Fin.cons 0 (Fin.cons 0 v)
  map_add' := by
    intro x y
    funext i
    cases i using Fin.cases
    · simp
    · next j => cases j using Fin.cases <;> simp
  map_smul' := by
    intro r x
    funext i
    cases i using Fin.cases
    · simp
    · next j => cases j using Fin.cases <;> simp

lemma pad_inj : Function.Injective (pad K m) := by
  intro x y h
  funext i
  simpa [pad] using congrFun h i.succ.succ

def pole (K : Type) [Field K] (m : ℕ) : Fin (m+2) → K :=
  Fin.cons 1 (Fin.cons 1 (0 : Fin m → K))

lemma pole_iso (c : K) (d : Fin m → K) : B (hyp c d) (pole K m) (pole K m) = 0 := by
  rw [B_hyp]
  simp [pole, B]

lemma pad_form (c : K) (d x y : Fin m → K) :
    B (hyp c d) (pad K m x) (pad K m y) = B d x y := by
  rw [B_hyp]
  simp [pad]

theorem residual {d : Fin m → K} {c : K} (hc : c ≠ 0)
    (A : OGr (hyp c d) (k+1)) (hp : pole K m ∈ A.carrier) :
    ∃ W : OGr d k, A.carrier = W.carrier.map (pad K m) ⊔ K ∙ pole K m := by
  let P := A.carrier.comap (pad K m)
  have hg : A.carrier = P.map (pad K m) ⊔ K ∙ pole K m := by
    apply le_antisymm
    · intro y hy
      have he : y 0 = y 1 := by
        have h := A.perp _ hp _ hy
        rw [B_hyp, show (1 : Fin (m+2)) = Fin.succ (0 : Fin (m+1)) from rfl] at h
        simp only [pole, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, B, mul_zero,
          zero_mul, Finset.sum_const_zero, add_zero, mul_one, neg_mul] at h
        exact mul_left_cancel₀ hc (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h))
      let x (i : Fin m) := y i.succ.succ
      have hx : pad K m x + y 0 • pole K m = y := by
        funext i
        cases i using Fin.cases
        · simp [pad, pole]
        · next j => cases j using Fin.cases <;> simp [pad, pole, x, he]
      have hm : pad K m x ∈ A.carrier := by
        rw [eq_sub_of_add_eq hx]
        exact A.carrier.sub_mem hy (A.carrier.smul_mem _ hp)
      exact mem_sup.mpr ⟨_, ⟨x, hm, rfl⟩, _, mem_span_singleton.mpr ⟨_, rfl⟩, hx⟩
    · exact sup_le (map_comap_le _ _) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))
  have hn : pole K m ∉ P.map (pad K m) := by
    rintro ⟨x, _, hx⟩
    have e := congrFun hx 0
    simp [pole, pad] at e
  have hd := A.dim
  rw [hg, lines_grow hn, ← (P.equivMapOfInjective (pad K m) pad_inj).finrank_eq] at hd
  refine ⟨⟨P, Nat.succ.inj hd, ?_⟩, hg⟩
  exact fun x hx y hy => (pad_form c d x y).symm.trans (A.perp _ hx _ hy)

end Nine.OGr

namespace Nine

open Module Submodule Five

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m n k : ℕ}
    {T : IntermediateField K L}

/-- A subspace is spanned by vectors whose coordinates belong to T. -/
def DefinedOver (U : Submodule L (Fin m → L)) (T : IntermediateField K L) : Prop :=
  U ≤ span L {x | x ∈ U ∧ ∀ i, x i ∈ T}

lemma DefinedOver.line {x : Fin m → L} (h : ∀ i, x i ∈ T) : DefinedOver (L ∙ x) T := by
  apply Submodule.span_le.mpr
  exact Set.singleton_subset_iff.mpr (subset_span ⟨mem_span_singleton_self _, h⟩)

lemma DefinedOver.sup {U V : Submodule L (Fin m → L)}
    (hu : DefinedOver U T) (hv : DefinedOver V T) : DefinedOver (U ⊔ V) T := by
  exact sup_le (hu.trans (Submodule.span_mono fun _ hx => ⟨mem_sup_left hx.1, hx.2⟩))
    (hv.trans (Submodule.span_mono fun _ hx => ⟨mem_sup_right hx.1, hx.2⟩))

lemma DefinedOver.map {U : Submodule L (Fin m → L)}
    (hu : DefinedOver U T) (f : (Fin m → L) →ₗ[L] (Fin n → L))
    (hf : ∀ x, (∀ i, x i ∈ T) → ∀ j, f x j ∈ T) : DefinedOver (U.map f) T := by
  apply (Submodule.map_mono (f := f) hu).trans
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨⟨x, hx, rfl⟩, hf _ hx'⟩

namespace OGr

theorem through_pole {d : Fin 7 → K} (hd : ∀ i, d i ≠ 0)
    {c : K} (hc : c ≠ 0) (A : OGr (algebraMap K L ∘ hyp c d) 3)
    (hp : pole L 7 ∈ A.carrier) :
    ∃ T : IntermediateField K L, Algebra.trdeg K T ≤ 7 ∧ DefinedOver A.carrier T := by
  revert A
  rw [hyp_map]
  intro A hp
  obtain ⟨W, hW⟩ := residual (k := 2) ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc) A hp
  obtain ⟨T, u, v, ht, hu, hv, he⟩ := seven_plane hd W
  rw [hW, he]
  refine ⟨T, ht, (((DefinedOver.line hv).sup (DefinedOver.line hu)).map _ ?_).sup
    (DefinedOver.line ?_)⟩
  · intro x hx i
    cases i using Fin.cases
    · simp [pad]
    · next j => cases j using Fin.cases <;> simp [pad, hx]
  · intro i
    cases i using Fin.cases
    · simp [pole]
    · next j => cases j using Fin.cases <;> simp [pole]

end OGr

theorem Frame.iso {a d : Fin n → K} (h : Frame a d) (L : Type) [Field L] [Algebra K L] :
    ∃ e : (Fin n → L) ≃ₗ[L] (Fin n → L),
      (∀ x y, B (algebraMap K L ∘ a) (e x) (e y) = B (algebraMap K L ∘ d) x y) ∧
      ∀ (S : IntermediateField K L) x, (∀ i, x i ∈ S) → ∀ j, e x j ∈ S := by
  obtain ⟨hd, u, hu⟩ := h
  let f := algebraMap K L
  have hg := (show Gram a d u from hu).map f
  let F : (Fin n → L) →ₗ[L] (Fin n → L) :=
    { toFun := comb (extend f u)
      map_add' := by
        intro x y
        funext i
        simp [comb, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext i
        simp [comb, Finset.mul_sum, mul_assoc] }
  have hi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact comb_zero hg (map_ne_diag f hd) x (LinearMap.mem_ker.mp hx)
  refine ⟨LinearEquiv.ofBijective F ⟨hi, LinearMap.surjective_of_injective hi⟩, comb_pair hg, ?_⟩
  intro S x hx j
  change (∑ i, x i * f (u i j)) ∈ S
  exact sum_mem fun i _ => S.mul_mem (hx i) (S.algebraMap_mem _)

end Nine

namespace Nine

open Five Module Submodule

variable {K L : Type} [Field K] [Field L] [Algebra K L] {a : Fin 9 → K}

def SmallSpace (K : Type) [Field K] {E : Type} [Field E] [Algebra K E]
    {b : Fin 9 → E} (U : OGr b 3) : Prop :=
  ∃ T : IntermediateField K E, Algebra.trdeg K T ≤ 7 ∧ DefinedOver U.carrier T

theorem Frame.small {d : Fin 7 → K} {c : K} (h : Frame a (Nine.hyp c d)) :
    ∃ x : Fin 9 → L, x ≠ 0 ∧ (∀ i, x i ∈ (⊥ : IntermediateField K L)) ∧
      B (algebraMap K L ∘ a) x x = 0 ∧
      ∀ U : OGr (algebraMap K L ∘ a) 3, x ∈ U.carrier → SmallSpace K U := by
  obtain ⟨hc, hd⟩ := frame_hyp_ne h
  obtain ⟨e, he, ht⟩ := h.iso L
  refine ⟨e (OGr.pole L 7), ?_, ht ⊥ _ ?_, ?_, ?_⟩
  · rw [map_ne_zero_iff _ e.injective]
    intro hz
    have h0 := congrFun hz 0
    simp [OGr.pole] at h0
  · intro i
    cases i using Fin.cases
    · simp [OGr.pole]
    · next j => cases j using Fin.cases <;> simp [OGr.pole]
  · rw [he, hyp_map, OGr.pole_iso]
  · intro U hu
    let A : OGr (algebraMap K L ∘ Nine.hyp c d) 3 :=
      ⟨U.carrier.comap e.toLinearMap, by
        rw [Submodule.comap_equiv_eq_map_symm, e.symm.finrank_map_eq, U.dim],
      fun v hv w hw => (he v w).symm.trans (U.perp _ hv _ hw)⟩
    obtain ⟨T, hT, ha⟩ := A.through_pole hd hc hu
    have hmap : A.carrier.map e.toLinearMap = U.carrier := by
      change (U.carrier.comap e.toLinearMap).map e.toLinearMap = _
      rw [Submodule.map_comap_eq, LinearMap.range_eq_top.mpr e.surjective, top_inf_eq]
    exact ⟨T, hT, hmap ▸ ha.map e.toLinearMap (ht T)⟩

theorem incident_small [NeZero (2 : K)] (ha : ∀ i, a i ≠ 0) (hz : ¬ NoZero a)
    (A : OGr (algebraMap K L ∘ a) 3) :
    ∃ U : OGr (algebraMap K L ∘ a) 3, A.Meets U ∧ SmallSpace K U := by
  obtain ⟨c, d, hd⟩ := split_hyp (n := 7) a ha hz
  obtain ⟨x, _, _, hx, hm⟩ := hd.small (L := L)
  obtain ⟨U, hu, h⟩ := A.incident x hx
  exact ⟨U, h, hm U hu⟩

end Nine

namespace Nine

open Submodule Module
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K L M : Type} [Field K] [Field L] [Field M] {a : Fin 9 → K}

/-- Scalar extension of a linear subspace inside a coordinate space. -/
def scalarSpace {n : ℕ} (S : Submodule L (Fin n → L)) (f : L →+* M) :
    Submodule M (Fin n → M) :=
  span M ((fun x => f ∘ x) '' (S : Set (Fin n → L)))

lemma scalarSpace_self {n : ℕ} (S : Submodule L (Fin n → L)) :
    scalarSpace S (algebraMap L L) = S := by
  change span L (id '' (S : Set (Fin n → L))) = S
  rw [Set.image_id, Submodule.span_eq]

/-- The five-dimensional incidence fiber of a three-space is tested
against three-spaces defined with at most seven independent parameters.
Allow points over arbitrary finite extensions of the test field. -/
def EvenIncidence [Algebra K L] (A : OGr (algebraMap K L ∘ a) 3) : Prop :=
  ∀ (M : Type) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional L M] (U : OGr (algebraMap K M ∘ a) 3), SmallSpace K U →
    2 ≤ finrank M (scalarSpace A.carrier (algebraMap L M) ⊓ U.carrier : Submodule M _) →
    Even (finrank L M)

def IncidenceObstruction (a : Fin 9 → K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (A : OGr (algebraMap K L ∘ a) 3),
    EvenIncidence A

theorem IncidenceObstruction.aniso [NeZero (2 : K)] (h : IncidenceObstruction a)
    (ha : ∀ i, a i ≠ 0) : NoZero a := by
  obtain ⟨L, _, _, A, hA⟩ := h
  by_contra hz
  obtain ⟨U, hu, hs⟩ := incident_small ha hz A
  have he := hA L U hs (by rw [scalarSpace_self]; exact hu)
  rw [finrank_self] at he
  exact Nat.not_even_iff_odd.mpr (by decide) he

end Nine

namespace Nine.Reduction

open Module Ideal IsLocalRing

variable {R S L M : Type} [CommRing R] [CommRing S]

lemma odd_factor [IsDomain R] [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] [Fintype (p.primesOver S)] (ho : Odd (finrank R S)) :
    ∃ q : p.primesOver S, Odd (q.val.inertiaDeg R) := by
  by_contra! h
  apply Nat.not_even_iff_odd.mpr ho
  rw [← p.sum_ramification_inertia_eq_finrank S]
  exact Finset.even_sum _ fun q _ => (Nat.not_odd_iff_even.mp (h q)).mul_left _

set_option maxHeartbeats 700000 in
theorem odd_prime (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (L M : Type) [Field L] [Field M] [Algebra R L] [IsFractionRing R L]
    [Algebra L M] [Algebra R M] [IsScalarTower R L M] [FiniteDimensional L M]
    [Algebra.IsSeparable L M] (ho : Odd (finrank L M)) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : IsDedekindDomain C)
      (_ : Algebra R C) (_ : Algebra C M) (_ : IsScalarTower R C M)
      (_ : IsFractionRing C M) (q : Ideal C) (_ : q.IsMaximal)
      (_ : q.LiesOver (maximalIdeal R)), q ≠ ⊥ ∧ Odd (q.inertiaDeg R) := by
  classical
  let C := integralClosure R M
  have _ : Module.Finite R C := IsIntegralClosure.finite R L M C
  have _ : IsDedekindDomain C := integralClosure.isDedekindDomain R L M
  have _ : IsFractionRing C M := IsIntegralClosure.isFractionRing_of_finite_extension R L M C
  have hd : Odd (finrank R C) := (IsFractionRing.finrank_eq R L C M) ▸ ho
  have _ : Module.IsTorsionFree R C :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      intro x y h
      apply (IsFractionRing.injective R L)
      apply (algebraMap L M).injective
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R C M, h, ← IsScalarTower.algebraMap_apply])
  obtain ⟨q, hq⟩ := odd_factor (maximalIdeal R) hd
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, q.val, inferInstance, inferInstance,
    Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.not_a_field R) q.property, hq⟩

end Nine.Reduction

namespace Nine.Reduction

open Module Ideal IsLocalRing

variable {R C L M : Type} [CommRing R] [CommRing C]

lemma local_map (q : Ideal C) [q.IsMaximal] :
    ∃ r : Localization.AtPrime q →+* C ⧸ q, Function.Surjective r ∧
      ∀ z, r (algebraMap C (Localization.AtPrime q) z) = Ideal.Quotient.mk q z := by
  let _ : Field (C ⧸ q) := Ideal.Quotient.field q
  have h (s : q.primeCompl) : IsUnit (Ideal.Quotient.mk q s.val) :=
    isUnit_iff_ne_zero.mpr fun he => s.property (Ideal.Quotient.eq_zero_iff_mem.mp he)
  let r : Localization.AtPrime q →+* C ⧸ q := IsLocalization.lift h
  have he (z) : r (algebraMap C (Localization.AtPrime q) z) = Ideal.Quotient.mk q z :=
    IsLocalization.lift_eq _ _
  refine ⟨r, ?_, he⟩
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, he y⟩

set_option maxHeartbeats 900000 in
theorem odd_place (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (L M : Type) [Field L] [Field M] [Algebra R L] [IsFractionRing R L]
    [Algebra L M] [Algebra R M] [IsScalarTower R L M] [FiniteDimensional L M]
    [Algebra.IsSeparable L M] (ho : Odd (finrank L M)) :
    ∃ (S F : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
      (_ : Algebra S M) (_ : IsFractionRing S M) (_ : Field F)
      (_ : Algebra (IsLocalRing.ResidueField R) F) (_ : FiniteDimensional (IsLocalRing.ResidueField R) F)
      (f : R →+* S) (r : S →+* F), Odd (finrank (IsLocalRing.ResidueField R) F) ∧
      Function.Surjective r ∧ (∀ z, algebraMap S M (f z) = algebraMap R M z) ∧
      (∀ z, r (f z) = algebraMap (IsLocalRing.ResidueField R) F (residue R z)) := by
  obtain ⟨C, _, _, _, _, _, _, _, q, _, _, hn, hq⟩ := odd_prime R L M ho
  let S := Localization.AtPrime q
  have _ : IsDiscreteValuationRing S :=
    @IsDedekindDomainDvr.is_dvr_at_nonzero_prime C _ (inferInstanceAs (IsDomain C))
      inferInstance q hn inferInstance
  let _ : Field (C ⧸ q) := Ideal.Quotient.field q
  let i := Localization.mapToFractionRing M q.primeCompl S q.primeCompl_le_nonZeroDivisors
  let _ : Algebra S M := i.toAlgebra
  have _ : IsScalarTower C S M := IsScalarTower.of_algebraMap_eq fun z => (i.commutes z).symm
  have _ : IsFractionRing S M :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl S M
  rw [inertiaDeg_eq_of_isMaximal (maximalIdeal R) q] at hq
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  let alg : Algebra (R ⧸ maximalIdeal R) (C ⧸ q) := inferInstance
  have hp : 0 < finrank (R ⧸ maximalIdeal R) (C ⧸ q) := by
    obtain ⟨j, hj⟩ := hq
    omega
  have fd := Module.finite_of_finrank_pos hp
  obtain ⟨r, hr, hm⟩ := local_map q
  refine ⟨S, C ⧸ q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, alg, fd,
    (algebraMap C S).comp (algebraMap R C), r, hq, hr, ?_, ?_⟩
  · intro z
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · intro z
    rw [RingHom.comp_apply, hm]
    rfl

end Nine.Reduction

namespace Nine.Reduction

open Five

variable {R L k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field L] [Algebra R L] [IsFractionRing R L] [Field k] {m : ℕ}

lemma normalize (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R L] [IsFractionRing R L] (v : Fin m → L) (j : Fin m) (hj : v j = 1) :
    ∃ t : R, ∃ x : Fin m → R, (∀ i, algebraMap R L (x i) = algebraMap R L t * v i) ∧
      ∃ i, x i = 1 := by
  let w := ValuationRing.valuation R L
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_max_image (fun i => w (v i))
    ⟨j, Finset.mem_univ j⟩
  have hn : v l ≠ 0 := by
    intro h0
    have h := hl j (Finset.mem_univ _)
    simp [hj, h0] at h
  have hx (i) : ∃ x, algebraMap R L x = v i / v l := by
    apply (ValuationRing.mem_integer_iff R L _).mp
    change w (v i / v l) ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (by exact pos_iff_ne_zero.mpr (by simpa using hn))).mpr
      (hl i (Finset.mem_univ _))
  choose x he using hx
  refine ⟨x j, x, fun i => ?_, l, (IsFractionRing.injective R L) ?_⟩
  · rw [he, he, hj]
    ring
  · rw [he, div_self hn, map_one]

lemma integral_norm {d : Fin m → R} (r : R →+* k) (hr : Function.Surjective r)
    (hd : NoZero (r ∘ d)) (v : Fin m → L) (s : R)
    (hv : (∑ i, algebraMap R L (d i) * v i ^ 2) = algebraMap R L s) :
    ∃ u : Fin m → R, (∀ i, algebraMap R L (u i) = v i) ∧ (∑ i, d i * u i ^ 2) = s := by
  let v' : Fin (m+1) → L := Fin.cons 1 v
  obtain ⟨t, y, he, j, hj⟩ := normalize R v' 0 rfl
  let x (i : Fin m) := y i.succ
  have hx (i) : algebraMap R L (x i) = algebraMap R L t * v i := by
    simpa only [v', x, Fin.cons_succ] using he i.succ
  have hh : (∑ i, d i * x i ^ 2) = t ^ 2 * s := by
    apply IsFractionRing.injective R L
    simp only [map_sum, map_mul, map_pow, hx]
    rw [← hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hn : r t ≠ 0 := by
    intro h0
    have hz := congrArg r hh
    simp only [map_sum, map_mul, map_pow, h0, zero_pow (by decide : 2 ≠ 0), zero_mul] at hz
    have hy := hd (r ∘ x) hz
    apply one_ne_zero (α := k)
    rw [← map_one r, ← hj]
    cases j using Fin.cases
    · have he' : y 0 = t := (IsFractionRing.injective R L) (by
        simpa only [v', Fin.cons_zero, mul_one] using he 0)
      exact (congrArg r he').trans h0
    · exact congrFun hy _
  have _ := IsLocalHom.of_surjective r hr
  obtain ⟨z, rfl⟩ := IsLocalHom.map_nonunit t (isUnit_iff_ne_zero.mpr hn)
  let u (i) := (↑z⁻¹ : R) * x i
  have hu (i) : algebraMap R L (u i) = v i := by
    rw [show u i = _ from rfl, map_mul, hx, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  refine ⟨u, hu, (IsFractionRing.injective R L) ?_⟩
  simpa only [map_sum, map_mul, map_pow, hu] using hv

end Nine.Reduction

namespace Nine

open Module Submodule Five

variable {K M : Type} [Field K] [Field M] [Algebra K M] {m n : ℕ}
  {T : IntermediateField K M}

lemma DefinedOver.retract {U : Submodule M (Fin m → M)} (hu : DefinedOver U T)
    {x : Fin m → M} (hx : x ∈ U) (f : M →ₗ[T] T) :
    (fun i => (f (x i)).val) ∈ U := by
  have h (y : Fin m → M) (hy : y ∈ span M {z | z ∈ U ∧ ∀ i, z i ∈ T}) :
      ∀ c : M, (fun i => (f (c * y i)).val) ∈ U := by
    induction hy using Submodule.span_induction with
    | mem v hv =>
      intro c
      have he : (fun i => (f (c * v i)).val) = (f c).val • v := by
        funext i
        let t : T := ⟨v i, hv.2 i⟩
        have h' : c * v i = t • c := by change c * v i = v i * c; exact mul_comm _ _
        rw [h', map_smul]
        change v i * (f c).val = (f c).val * v i
        exact mul_comm _ _
      rw [he]
      exact U.smul_mem _ hv.1
    | zero =>
      intro c
      simp only [Pi.zero_apply, mul_zero, map_zero, IntermediateField.coe_zero]
      exact U.zero_mem
    | add v w _ _ hv hw =>
      intro c
      simpa only [Pi.add_apply, mul_add, map_add, IntermediateField.coe_add, Pi.add_def]
        using U.add_mem (hv c) (hw c)
    | smul b v _ hv =>
      intro c
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hv (c*b)
  simpa using h x (hu hx) 1

/-- Given a plane of dimension n and an anisotropic complementary
coordinate form, the plane has a normalized graph basis over any
intermediate field defining it. -/
theorem graph_basis (c : Fin n → M) (d : Fin m → M) (hd : NoZero d)
    (U : OGr (Fin.append c d) n) (ht : DefinedOver U.carrier T) :
    ∃ w : Fin n → Fin m → M, (∀ i j, w i j ∈ T) ∧
      ∀ i, (∑ j, d j * w i j ^ 2) = -c i := by
  let p : U.carrier →ₗ[M] (Fin n → M) := LinearMap.pi fun i =>
    (LinearMap.proj (Fin.castAdd m i)).comp U.carrier.subtype
  have hi : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx0 (i : Fin n) : x.val (Fin.castAdd m i) = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) i
    have h := U.perp x x.property x x.property
    rw [Five.self, Fin.sum_univ_add] at h
    simp only [hx0, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero,
      zero_add, Fin.append_right] at h
    have hz := hd (fun i => x.val (Fin.natAdd n i)) h
    apply Subtype.ext
    funext j
    cases j using Fin.addCases
    · exact hx0 _
    · exact congrFun hz _
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [U.dim, Module.finrank_pi, Fintype.card_fin]) (f := p)).mp hi
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one T (one_ne_zero (α := M))
  have row (i : Fin n) : ∃ y : Fin m → M, (∀ j, y j ∈ T) ∧ (∑ j, d j * y j ^ 2) = -c i := by
    obtain ⟨x, hx⟩ := hs (Pi.single i 1)
    let w (j) := (f (x.val j)).val
    have hw : w ∈ U.carrier := ht.retract x.property f
    have hw' (l : Fin n) : w (Fin.castAdd m l) = if l = i then 1 else 0 := by
      have hl : x.val (Fin.castAdd m l) = (Pi.single i 1 : Fin n → M) l := congrFun hx l
      by_cases hli : l = i
      · subst l; simp [w, hl, hf]
      · simp [w, hl, hli]
    refine ⟨fun j => w (Fin.natAdd n j), fun j => (f _).property, ?_⟩
    have e := U.perp w hw w hw
    rw [Five.self, Fin.sum_univ_add] at e
    simp [hw', mul_ite, ite_pow] at e
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
  choose w hw h using row
  exact ⟨w, hw, h⟩

end Nine

namespace Nine.Reduction

open MvPolynomial

variable {ι R M k : Type} [CommRing R] [Field M] [CharZero M] [Field k]

lemma reduce_two (P : MvPolynomial ι ℤ) :
    MvPolynomial.map (algebraMap ℤ (ZMod 2)) P = 0 ↔ C (2 : ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff, MvPolynomial.ext_iff]
  simp only [coeff_map, coeff_zero, algebraMap_int_eq, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

lemma eval_int_map (r : R →+* k) (x : ι → R) (P : MvPolynomial ι ℤ) :
    aeval (r ∘ x) P = r (aeval x P) := by
  have he : (aeval (r ∘ x) : MvPolynomial ι ℤ →ₐ[ℤ] k).toRingHom =
      r.comp (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro i
      simp
  exact DFunLike.congr_fun he P

lemma lift_independent [Algebra (ZMod 2) k] (r : R →+* k)
    (j : R →+* M) (hj : Function.Injective j) (u : ι → R)
    (h : AlgebraicIndependent (ZMod 2) (r ∘ u)) :
    AlgebraicIndependent ℚ (j ∘ u) := by
  have _ : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  suffices hint : AlgebraicIndependent ℤ (j ∘ u) from hint.extendScalars ℚ
  have hd (P : MvPolynomial ι ℤ) (he : aeval (j ∘ u) P = 0) : C (2 : ℤ) ∣ P := by
    have he' : aeval u P = 0 := hj (by rw [← eval_int_map, he, map_zero])
    apply (reduce_two P).mp
    apply h
    rw [map_zero, aeval_map_algebraMap, eval_int_map, he', map_zero]
  have hp (n : ℕ) (P : MvPolynomial ι ℤ) (he : aeval (j ∘ u) P = 0) : C ((2 : ℤ)^n) ∣ P := by
    induction n generalizing P with
    | zero => simp
    | succ n ih =>
      obtain ⟨Q, rfl⟩ := hd P he
      rw [map_mul, aeval_C] at he
      rw [pow_succ', map_mul]
      exact mul_dvd_mul_left _ (ih Q ((mul_eq_zero.mp he).resolve_left (by norm_num)))
  rw [algebraicIndependent_iff_injective_aeval, RingHom.injective_iff_ker_eq_bot]
  rw [Submodule.eq_bot_iff]
  intro P he
  ext i
  rw [coeff_zero]
  by_contra hn
  let m := (coeff i P).natAbs
  have hv := Int.natAbs_dvd_natAbs.mpr ((C_dvd_iff_dvd_coeff _ _).mp (hp m P he) i)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hv
  rw [Int.natAbs_pow] at hle
  exact Nat.not_le_of_lt (Nat.lt_two_pow_self (n := m)) hle

end Nine.Reduction

namespace Nine.Reduction

open Five

variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ}

def graphWeights (d : Fin m → R) (y : Fin n → Fin m → R) : Fin (n+m) → R :=
  Fin.append (fun i => -(∑ j, d j * y i j ^ 2)) d

def PairwiseOrthogonal (d : Fin m → R) (y : Fin n → Fin m → R) : Prop :=
  ∀ i l, i ≠ l → (∑ j, d j * y i j * y l j) = 0

lemma map_graphWeights (f : R →+* S) (d : Fin m → R) (y : Fin n → Fin m → R) :
    f ∘ graphWeights d y = graphWeights (f ∘ d) (fun i => f ∘ y i) := by
  funext i
  cases i using Fin.addCases <;>
    simp only [graphWeights, Function.comp_apply, Fin.append_left, Fin.append_right,
      map_neg, map_sum, map_mul, map_pow]

lemma PairwiseOrthogonal.map {d : Fin m → R} {y : Fin n → Fin m → R}
    (h : PairwiseOrthogonal d y) (f : R →+* S) :
    PairwiseOrthogonal (f ∘ d) (fun i => f ∘ y i) := by
  intro i l hil
  simpa only [map_sum, map_mul, Function.comp_apply, map_zero] using congrArg f (h i l hil)

theorem graph_space {L : Type} [Field L] {d : Fin m → L} {y : Fin n → Fin m → L}
    (h : PairwiseOrthogonal d y) : IsotropicSpace (graphWeights d y) n := by
  let a := graphWeights d y
  let g (i : Fin n) : Fin (n+m) → L := Fin.append (Pi.single i 1) (y i)
  have hg (i l) : B a (g i) (g l) = 0 := by
    unfold B
    rw [Fin.sum_univ_add]
    simp only [a, graphWeights, g, Fin.append_left, Fin.append_right]
    by_cases hil : i = l
    · subst l
      simp [Pi.single_apply, mul_ite, sq, mul_assoc]
    · rw [h _ _ hil]
      simp [Pi.single_apply, mul_ite, Ne.symm hil]
  let f : (Fin n → L) →ₗ[L] (Fin (n+m) → L) :=
    { toFun := comb g
      map_add' := by
        intro x z
        funext j
        simp [comb, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext j
        simp [comb, Finset.mul_sum, mul_assoc] }
  have left (x) (i : Fin n) : f x (Fin.castAdd m i) = x i := by
    change comb g x _ = _
    simp [comb, g, Pi.single_apply, mul_ite]
  refine ⟨f, fun x z he => funext fun i => by rw [← left x, ← left z, he], ?_⟩
  intro x z
  change B a (comb g x) (comb g z) = 0
  rw [comb_right]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Five.symm, comb_right]
  simp [hg]

end Nine.Reduction

namespace Nine.Reduction

variable {R M k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field M] [Algebra R M] [IsFractionRing R M] [Field k] {m n : ℕ}
    (r : R →+* k) {d : Fin m → R}

theorem aniso_of_reduction (hd : NoZero (r ∘ d)) :
    NoZero (algebraMap R M ∘ d) := by
  intro v hv
  by_contra hn
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hn
  let y (j) := v j / v i
  obtain ⟨t, x, hx, l, hl⟩ := normalize R y i (div_self hi)
  have he : (∑ j, d j * x j ^ 2) = 0 := by
    apply IsFractionRing.injective R M
    rw [map_sum, map_zero]
    calc
      _ = (algebraMap R M t / v i)^2 * ∑ j, (algebraMap R M ∘ d) j * v j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, Function.comp_apply, hx]
        unfold y
        ring
      _ = 0 := by rw [hv, mul_zero]
  have hh := congrArg r he
  simp only [map_sum, map_mul, map_pow, map_zero] at hh
  have h := congrFun (hd (r ∘ x) hh) l
  simp [hl] at h

lemma square_sub [CharP k 2] (x y : k) : (x - y)^2 = x^2 - y^2 := by
  have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  linear_combination (y^2 - x*y) * h2

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma unique_residue [CharP k 2] (hd : NoZero (r ∘ d)) (x y : Fin m → R)
    (he : (∑ j, d j * x j ^ 2) = ∑ j, d j * y j ^ 2) :
    r ∘ x = r ∘ y := by
  have h := congrArg r he
  simp only [map_sum, map_mul, map_pow] at h
  apply sub_eq_zero.mp
  apply hd
  simpa only [Pi.sub_apply, Function.comp_apply, square_sub, mul_sub,
    Finset.sum_sub_distrib, sub_eq_zero] using h

variable [Field K] [Algebra K M]

/-- A residue has a lift whose image in the overfield belongs to T. -/
def HasLift (j : R →+* M) (r : R →+* k) (T : IntermediateField K M) (x : k) : Prop :=
  ∃ z, j z ∈ T ∧ r z = x

theorem graph_lifts [CharP k 2] (hr : Function.Surjective r) (hd : NoZero (r ∘ d))
    (y : Fin n → Fin m → R)
    (U : OGr (algebraMap R M ∘ graphWeights d y) n)
    {T : IntermediateField K M} (ht : DefinedOver U.carrier T) :
    ∀ i j, HasLift (algebraMap R M) r T (r (y i j)) := by
  revert U
  rw [map_graphWeights]
  intro U ht
  obtain ⟨w, hw, hn⟩ := graph_basis _ _ (aniso_of_reduction r hd) U ht
  intro i j
  have he : (∑ j, algebraMap R M (d j) * w i j ^ 2) =
      algebraMap R M (∑ j, d j * y i j ^ 2) := by
    simpa only [Function.comp_apply, neg_neg, map_sum, map_mul, map_pow] using hn i
  obtain ⟨x, hx, hx'⟩ := integral_norm r hr hd _ _ he
  exact ⟨x j, (hx j).symm ▸ hw i j, congrFun (unique_residue r hd _ _ hx') j⟩

end Nine.Reduction

namespace Nine.Reduction

open Cardinal Algebra

theorem generic_trdeg : Algebra.trdeg ℚ GenericField = 9 := by
  let A := MvPolynomial (Fin 9) ℚ
  have _ : Algebra.IsAlgebraic A GenericField :=
    IsLocalization.isAlgebraic GenericField (nonZeroDivisors A)
  rw [← trdeg_add_eq ℚ A, trdeg_eq_zero (R := A), add_zero]
  simp [A, MvPolynomial.trdeg_of_isDomain]

lemma small_bound {M : Type} [Field M] [CharZero M] [Algebra GenericField M]
    (T : IntermediateField GenericField M) (h : Algebra.trdeg GenericField T ≤ 7) :
    Algebra.trdeg ℚ T ≤ 16 := by
  have _ : FaithfulSMul GenericField T := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (algebraMap GenericField T).injective
  rw [← trdeg_add_eq ℚ GenericField, generic_trdeg]
  exact (add_le_add_right h 9).trans (by norm_num)

variable {R M k K : Type} [CommRing R] [Field M] [Field k] [Field K] [Algebra K M]
    {j : R →+* M} {r : R →+* k} {T : IntermediateField K M} {x y : k}

lemma HasLift.mul (hx : HasLift j r T x) (hy : HasLift j r T y) :
    HasLift j r T (x*y) := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨s*t, by rw [map_mul]; exact T.mul_mem hs ht, map_mul _ _ _⟩

lemma HasLift.unscale [IsLocalRing R] (hr : Function.Surjective r)
    (hx : HasLift j r T x) (hne : x ≠ 0) (hy : HasLift j r T (x*y)) :
    HasLift j r T y := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, he⟩ := hy
  have _ := IsLocalHom.of_surjective r hr
  obtain ⟨u, rfl⟩ := IsLocalHom.map_nonunit s (isUnit_iff_ne_zero.mpr hne)
  refine ⟨(↑u⁻¹ : R) * t, ?_, ?_⟩
  · rw [map_mul, map_units_inv]
    exact T.mul_mem (T.inv_mem hs) ht
  · rw [map_mul, he, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem no_seventeen {ι : Type} [Fintype ι] (hc : Fintype.card ι = 17)
    [CharZero M] [Algebra GenericField M] [Algebra (ZMod 2) k] (a : ι → k)
    (ha : AlgebraicIndependent (ZMod 2) a) (hj : Function.Injective j)
    (S : IntermediateField GenericField M) (hs : Algebra.trdeg GenericField S ≤ 7)
    (hl : ∀ i, HasLift j r S (a i)) : False := by
  choose v hv he using hl
  have h' : AlgebraicIndependent ℚ (j ∘ v) := lift_independent r j hj v (by rwa [show r ∘ v = a from funext he])
  let u (i) : S := ⟨j (v i), hv i⟩
  have hu : AlgebraicIndependent ℚ u :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ S M) h'
  have ht := hu.cardinalMk_le_trdeg.trans (small_bound S hs)
  rw [Cardinal.mk_fintype, hc] at ht
  norm_num at ht

end Nine.Reduction

namespace Nine.Reduction

open Module IsLocalRing

abbrev Params := Fin 6 ⊕ Fin 6 ⊕ Fin 5

def pack {R : Type} (d u : Fin 6 → R) (w : Fin 5 → R) : Params → R :=
  Sum.elim d (Sum.elim u w)

lemma pack_card : Fintype.card Params = 17 := by simp [Params]

variable {R M k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field M] [CharZero M] [Algebra R M] [IsFractionRing R M]
  [Algebra GenericField M] [Field k] [CharP k 2] [Algebra (ZMod 2) k]

set_option maxHeartbeats 900000 in
theorem large_graph (r : R →+* k) (hr : Function.Surjective r)
    (d : Fin 6 → R) (y : Fin 3 → Fin 6 → R) (w : Fin 5 → R)
    (hw : ∀ i, y 1 i.succ = (d 0 * y 0 0) * w i)
    (ha : algebraMap GenericField M ∘ genericForm = algebraMap R M ∘ graphWeights d y)
    (hd : NoZero (r ∘ d)) (hi : AlgebraicIndependent (ZMod 2) (r ∘ pack d (y 0) w))
    (U : OGr (algebraMap GenericField M ∘ genericForm) 3)
    (hu : SmallSpace GenericField U) : False := by
  revert U
  rw [ha]
  rintro U ⟨T, ht, hu⟩
  let j := algebraMap R M
  have l (i : Fin 6) : HasLift j r T (r (d i)) := by
    have he : j (d i) = algebraMap GenericField M (genericForm (Fin.natAdd 3 i)) := by
      simpa only [Function.comp_apply, graphWeights, Fin.append_right] using
        (congrFun ha (Fin.natAdd 3 i)).symm
    exact ⟨d i, by rw [he]; exact T.algebraMap_mem _, rfl⟩
  have h := graph_lifts r hr hd y U hu
  refine no_seventeen (r := r) pack_card _ hi (IsFractionRing.injective R M) T ht ?_
  rintro (i|i|i)
  · exact l i
  · exact h 0 i
  · apply ((l 0).mul (h 0 0)).unscale hr
    · apply mul_ne_zero (Spin.coeff_ne hd 0)
      intro h0
      apply hi.transcendental (Sum.inr (Sum.inl 0))
      change IsAlgebraic (ZMod 2) (r (y 0 0))
      rw [h0]
      exact isIntegral_zero.isAlgebraic
    · have he := h 1 i.succ
      rw [hw, map_mul, map_mul] at he
      exact he

end Nine.Reduction

namespace Nine.Reduction

open IsLocalRing Module

set_option maxHeartbeats 1200000 in
theorem obstruction_of_graph {R L : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [CharZero L] [Algebra R L] [IsFractionRing R L]
    [CharP (ResidueField R) 2] [Algebra (ZMod 2) (ResidueField R)]
    (d : Fin 6 → R) (y : Fin 3 → Fin 6 → R) (w : Fin 5 → R)
    (ho : PairwiseOrthogonal d y)
    (hw : ∀ i, y 1 i.succ = (d 0 * y 0 0) * w i)
    (hd : NoZero (residue R ∘ d))
    (hi : AlgebraicIndependent (ZMod 2) (residue R ∘ pack d (y 0) w))
    (ha : AlgebraicIndependent ℚ (algebraMap R L ∘ graphWeights d y)) :
    IncidenceObstruction genericForm := by
  obtain ⟨g, hg⟩ := generic_embed _ ha
  let _ : Algebra GenericField L := g.toAlgebra
  have hs : IsotropicSpace (algebraMap GenericField L ∘ genericForm) 3 := by
    change IsotropicSpace (g ∘ genericForm) _
    rw [hg, map_graphWeights]
    exact graph_space (ho.map _)
  obtain ⟨A⟩ := space_iff.mp hs
  refine ⟨L, inferInstance, inferInstance, A, ?_⟩
  intro M _ _ _ _ _ U hU _
  by_contra hn
  have hodd := Nat.not_even_iff_odd.mp hn
  have _ := charZero_of_injective_ringHom (algebraMap L M).injective
  let _ : Algebra R M := Algebra.compHom M (algebraMap R L)
  have _ : IsScalarTower R L M := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨S, F, _, _, _, _, _, _, _, _, f, r, hF, hr, hm, hres⟩ := odd_place R L M hodd
  let k := ResidueField R
  let j : k →+* F := algebraMap k F
  have _ : CharP F 2 := CharP.of_ringHom_of_ne_zero j 2 (by decide)
  let _ : Algebra (ZMod 2) F := Algebra.compHom F (algebraMap (ZMod 2) k)
  have _ : IsScalarTower (ZMod 2) k F := IsScalarTower.of_algebraMap_eq' rfl
  let y' (i) := f ∘ y i
  have hw' (i : Fin 5) : y' 1 i.succ = ((f ∘ d) 0 * y' 0 0) * (f ∘ w) i := by
    simp only [y', Function.comp_apply, hw, map_mul]
  have he : algebraMap GenericField M ∘ genericForm =
      algebraMap S M ∘ graphWeights (f ∘ d) y' := by
    unfold y'
    rw [← map_graphWeights]
    funext i
    simp only [Function.comp_apply, hm, IsScalarTower.algebraMap_apply GenericField L M,
      IsScalarTower.algebraMap_apply R L M]
    exact congrArg (algebraMap L M) (congrFun hg i)
  have hn' : NoZero (r ∘ f ∘ d) := by
    rw [show r ∘ f ∘ d = j ∘ (residue R ∘ d) from funext fun i => hres (d i)]
    exact hd.odd hF
  have hi' : AlgebraicIndependent (ZMod 2) (r ∘ pack (f ∘ d) (y' 0) (f ∘ w)) := by
    have h : r ∘ pack (f ∘ d) (y' 0) (f ∘ w) = j ∘ (residue R ∘ pack d (y 0) w) := by
      funext i
      rcases i with i|i|i
      · exact hres (d i)
      · exact hres (y 0 i)
      · exact hres (w i)
    rw [h]
    exact hi.map' (f := IsScalarTower.toAlgHom (ZMod 2) k F) j.injective
  exact large_graph r hr _ y' _ hw' he hn' hi' U hU

end Nine.Reduction

namespace Nine.Reduction

open MvPolynomial

variable {ι : Type} {m : ℕ}

lemma var_aniso_poly {j : Fin m → ι} (hj : Function.Injective j)
    (y : Fin m → MvPolynomial ι (ZMod 2)) (h : ∑ i, X (j i) * y i ^ 2 = 0) :
    y = 0 := by
  classical
  have h2 : (2 : MvPolynomial ι (ZMod 2)) = 0 := by
    simpa using CharP.cast_eq_zero (MvPolynomial ι (ZMod 2)) 2
  funext i
  have e := congrArg (pderiv (j i)) h
  rw [map_sum, map_zero] at e
  have hv : y i ^ 2 = 0 := by
    simpa [pderiv_mul, pderiv_pow, h2, Pi.single_apply, hj.eq_iff, ite_mul] using e
  exact (sq_eq_zero_iff.mp hv)

lemma var_aniso {j : Fin m → ι} (hj : Function.Injective j) :
    let B := MvPolynomial ι (ZMod 2)
    NoZero (fun i => algebraMap B (FractionRing B) (X (j i))) := by
  intro B x hx
  let L := FractionRing B
  let f := algebraMap B L
  let S := nonZeroDivisors B
  let D := IsLocalization.commonDenom S Finset.univ x
  let u (i : Fin m) := IsLocalization.integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hu (i) : f (u i) = f D * x i := by
    simpa only [u, D, f, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have he : (∑ i, X (j i) * u i ^ 2) = 0 := by
    apply IsFractionRing.injective B L
    change f _ = f _
    simp only [map_sum, map_zero, map_mul, map_pow, hu, mul_pow]
    calc
      _ = f D ^ 2 * ∑ i, algebraMap B L (X (j i)) * x i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold f; ring
      _ = 0 := by rw [hx, mul_zero]
  have hn : f D ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective B L)).mpr
    (nonZeroDivisors.ne_zero D.2)
  have hz := var_aniso_poly hj u he
  funext i
  exact (mul_eq_zero.mp ((hu i).symm.trans (by rw [hz, Pi.zero_apply, map_zero]))).resolve_left hn

end Nine.Reduction

namespace Nine.Reduction

open MvPolynomial IsLocalRing

set_option maxHeartbeats 850000 in
theorem at_two (ι : Type) [Finite ι] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : CharZero R) (f : MvPolynomial ι ℤ →+* R)
      (j : ResidueField R →+* FractionRing (MvPolynomial ι (ZMod 2))),
      Function.Injective f ∧ ∀ i, j (residue R (f (X i))) =
        algebraMap (MvPolynomial ι (ZMod 2)) _ (X i) := by
  let A := MvPolynomial ι ℤ
  let B := MvPolynomial ι (ZMod 2)
  let k := FractionRing B
  let ρ : A →+* B := MvPolynomial.map (algebraMap ℤ (ZMod 2))
  let p := RingHom.ker ρ
  have _ : p.IsPrime := RingHom.ker_isPrime ρ
  let R := Localization.AtPrime p
  let f := algebraMap A R
  have hf : Function.Injective f := IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  have _ : CharZero R := charZero_of_injective_ringHom hf
  have hp : p = Ideal.span {(C (2 : ℤ) : A)} := by
    ext z
    rw [Ideal.mem_span_singleton]
    exact reduce_two z
  have hm : maximalIdeal R = Ideal.span {f (C (2 : ℤ))} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R]
    exact (congrArg (Ideal.map f) hp).trans (by rw [Ideal.map_span, Set.image_singleton])
  have hn : ¬ IsField R := by
    rw [isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot, map_eq_zero_iff _ hf]
    exact (map_ne_zero_iff _ (MvPolynomial.C_injective ι ℤ)).mpr (by decide)
  have _ : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R hn).out 0 4).mpr (show (maximalIdeal R).IsPrincipal from ⟨_, hm⟩)
  let g := (algebraMap B k).comp ρ
  have hg (z : A) : g z = 0 ↔ z ∈ p :=
    map_eq_zero_iff _ (IsFractionRing.injective B k)
  have h1 : p ≤ RingHom.ker g := fun z => (hg z).mpr
  have h2 : p.primeCompl ≤ (IsUnit.submonoid k).comap g :=
    fun z hz => isUnit_iff_ne_zero.mpr fun h => hz ((hg z).mp h)
  let j := Ideal.ResidueField.lift p g h1 h2
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, f, j, hf, ?_⟩
  intro i
  change j (algebraMap A p.ResidueField (X i)) = _
  rw [Ideal.ResidueField.lift_algebraMap]
  change algebraMap B k (MvPolynomial.map (algebraMap ℤ (ZMod 2)) (X i)) = _
  rw [map_X]

end Nine.Reduction

namespace Nine.Reduction

variable {R S : Type} [CommRing R] [CommRing S]

def dot (d u v : Fin 6 → R) : R := ∑ j, d j * u j * v j

def second (d u : Fin 6 → R) (w : Fin 5 → R) : Fin 6 → R :=
  Fin.cons (-(∑ i, d i.succ * u i.succ * w i)) (fun i => (d 0 * u 0) * w i)

def third (d u v : Fin 6 → R) (t : R) : Fin 6 → R :=
  fun i => t * (dot d u u * dot d v v * (if i = 2 then 1 else 0) -
    dot d v v * (d 2 * u 2) * u i - dot d u u * (d 2 * v 2) * v i)

def rows (d u : Fin 6 → R) (w : Fin 5 → R) (t : R) : Fin 3 → Fin 6 → R :=
  ![u, second d u w, third d u (second d u w) t]

lemma dot_symm (d u v : Fin 6 → R) : dot d u v = dot d v u :=
  Finset.sum_congr rfl fun i _ => by ring

lemma dot_second (d u : Fin 6 → R) (w : Fin 5 → R) : dot d u (second d u w) = 0 := by
  unfold dot
  rw [Fin.sum_univ_succ]
  simp only [second, Fin.cons_zero, Fin.cons_succ, mul_neg, neg_add_eq_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_third (d u v x : Fin 6 → R) (t : R) :
    dot d x (third d u v t) = t * (dot d u u * dot d v v * (d 2 * x 2) -
      dot d v v * (d 2 * u 2) * dot d x u - dot d u u * (d 2 * v 2) * dot d x v) := by
  have h : (d 2 * x 2) = ∑ j, d j * x j * (if j = (2 : Fin 6) then 1 else 0) := by
    simp [mul_ite]
  rw [h]
  simp only [show dot d x u = ∑ i, d i * x i * u i from rfl,
    show dot d x v = ∑ i, d i * x i * v i from rfl, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold third
  ring

lemma rows_orthogonal (d u : Fin 6 → R) (w : Fin 5 → R) (t : R) :
    PairwiseOrthogonal d (rows d u w t) := by
  let v := second d u w
  have h : dot d u v = 0 := dot_second d u w
  have h' : dot d v u = 0 := (dot_symm _ _ _).trans h
  have hu : dot d u (third d u v t) = 0 := by rw [dot_third, h]; ring
  have hv : dot d v (third d u v t) = 0 := by rw [dot_third, h']; ring
  intro i l hil
  change dot d (rows d u w t i) (rows d u w t l) = 0
  fin_cases i <;> fin_cases l
  all_goals
    first
    | exact (hil rfl).elim
    | exact h
    | exact h'
    | exact hu
    | exact hv
    | exact (dot_symm _ _ _).trans hu
    | exact (dot_symm _ _ _).trans hv

lemma rows_right (d u : Fin 6 → R) (w : Fin 5 → R) (t : R) (i : Fin 5) :
    rows d u w t 1 i.succ = (d 0 * rows d u w t 0 0) * w i := by
  change second d u w i.succ = (d 0 * u 0) * w i
  simp [second]

lemma map_rows (f : R →+* S) (d u : Fin 6 → R) (w : Fin 5 → R) (t : R) :
    (fun i => f ∘ rows d u w t i) = rows (f ∘ d) (f ∘ u) (f ∘ w) (f t) := by
  have he : f ∘ second d u w = second (f ∘ d) (f ∘ u) (f ∘ w) := by
    funext i
    cases i using Fin.cases <;> simp [second]
  have hg (v : Fin 6 → R) :
      f ∘ third d u v t = third (f ∘ d) (f ∘ u) (f ∘ v) (f t) := by
    funext i
    simp [third, dot, apply_ite f]
  funext i
  fin_cases i <;> simp [rows, hg, he]

end Nine.Reduction

namespace Nine.Reduction

open MvPolynomial

abbrev Vars := Option Params

def universal {R : Type} [CommRing R] (x : Vars → R) : Fin 9 → R :=
  let d i := x (some (.inl i))
  graphWeights d (rows d (fun i => x (some (.inr (.inl i))))
    (fun i => x (some (.inr (.inr i)))) (x none))

lemma map_universal {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Vars → R) :
    f ∘ universal x = universal (f ∘ x) := by
  unfold universal
  rw [map_graphWeights, map_rows]
  rfl

variable {E : Type} [Field E]

lemma dot_single (d : Fin 6 → E) (i : Fin 6) (z : E) :
    dot d (Pi.single i z) (Pi.single i z) = d i * z ^ 2 := by
  simp [dot, Pi.single_apply, mul_ite, sq, mul_assoc]

lemma solve_row [IsAlgClosed E] (b d : E) (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃ z : E, z ≠ 0 ∧ d * z ^ 2 = -b := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-b / d) (n := 2) (by decide)
  have he : d * z ^ 2 = -b := by rw [hz, mul_div_cancel₀ _ hd]
  exact ⟨z, fun h => hb (by simpa [h] using he.symm), he⟩

set_option maxHeartbeats 700000 in
lemma universal_specialize [IsAlgClosed E] (b : Fin 9 → E) (hb : ∀ i, b i ≠ 0) :
    ∃ x : Vars → E, universal x = b := by
  let d (j : Fin 6) := b (Fin.natAdd 3 j)
  have hd (i) : d i ≠ 0 := hb _
  obtain ⟨r, hr, he⟩ := solve_row (b 0) (d 0) (hb _) (hd _)
  obtain ⟨s, _, hf⟩ := solve_row (b 1) (d 1) (hb _) (hd _)
  obtain ⟨z, _, hg⟩ := solve_row (b 2) (d 2) (hb _) (hd _)
  let u : Fin 6 → E := Pi.single 0 r
  let v : Fin 6 → E := Pi.single 1 s
  let w : Fin 5 → E := Pi.single 0 (s / (d 0 * r))
  let t := z / (dot d u u * dot d v v)
  have hw : second d u w = v := by
    funext i
    cases i using Fin.cases <;> simp [second, u, v, w, Pi.single_apply, mul_div_cancel₀ _ (mul_ne_zero (hd 0) hr)]
    rename_i j
    fin_cases j <;> rfl
  have ht : third d u v t = Pi.single 2 z := by
    have hn : dot d u u * dot d v v ≠ 0 := by
      simp [u, v, dot_single, he, hf, hb]
    funext i
    simp only [third, show u 2 = 0 from Pi.single_eq_of_ne (by decide) _,
      show v 2 = 0 from Pi.single_eq_of_ne (by decide) _, mul_zero, zero_mul, sub_zero,
      t, div_mul_cancel₀ _ hn, Pi.single_apply, mul_ite, mul_one]
  refine ⟨fun i => Option.elim i t (pack d u w), ?_⟩
  change graphWeights d (rows d u w t) = b
  unfold rows
  rw [hw, ht]
  funext i
  change Fin (3 + 6) at i
  cases i using Fin.addCases with
  | left i =>
    rw [graphWeights, Fin.append_left]
    simp only [sq, ← mul_assoc]
    change -dot d (![u, v, Pi.single 2 z] i) (![u, v, Pi.single 2 z] i) = _
    fin_cases i <;> simp [u, v, dot_single, he, hf, hg, Fin.castAdd]
  | right j => exact Fin.append_right _ _ _

theorem universal_independent :
    AlgebraicIndependent ℤ (universal (X : Vars → MvPolynomial Vars ℤ)) := by
  let A := MvPolynomial (Fin 9) ℤ
  let L := FractionRing A
  let M := AlgebraicClosure L
  let g : A →ₐ[ℤ] M :=
    { (algebraMap L M).comp (algebraMap A L) with
      commutes' := fun z => DFunLike.congr_fun (show ((algebraMap L M).comp (algebraMap A L)).comp
        (algebraMap ℤ A) = algebraMap ℤ M from Subsingleton.elim _ _) z }
  have hi : Function.Injective g :=
    (algebraMap L M).injective.comp (IsFractionRing.injective A L)
  have hb := (MvPolynomial.algebraicIndependent_X (Fin 9) ℤ).map' hi
  obtain ⟨x, hx⟩ := universal_specialize (g ∘ X) fun i =>
    (map_ne_zero_iff _ hi).mpr (X_ne_zero _)
  let f : MvPolynomial Vars ℤ →ₐ[ℤ] M := aeval x
  apply AlgebraicIndependent.of_comp f
  change AlgebraicIndependent ℤ (f.toRingHom ∘ universal X)
  rw [map_universal, show f.toRingHom ∘ X = x from funext fun i => aeval_X _ _, hx]
  exact hb

end Nine.Reduction

namespace Nine

open Reduction MvPolynomial IsLocalRing

lemma map_universal_independent {L : Type} [Field L] [CharZero L]
    (ψ : MvPolynomial Vars ℤ →+* L) (hψ : Function.Injective ψ) :
    AlgebraicIndependent ℚ (ψ ∘ universal X) := by
  let A := MvPolynomial Vars ℤ
  let g : A →ₐ[ℤ] L :=
    { ψ with
      commutes' := fun z => DFunLike.congr_fun (show ψ.comp (algebraMap ℤ A) =
        algebraMap ℤ L from Subsingleton.elim _ _) z }
  have hi : Function.Injective g := hψ
  have _ : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact (universal_independent.map' hi).extendScalars ℚ

set_option maxHeartbeats 1400000 in
theorem generic_obstruction : IncidenceObstruction genericForm := by
  obtain ⟨R, _, _, _, _, f, j, hf, hj⟩ := at_two Vars
  let B := MvPolynomial Vars (ZMod 2)
  let L := FractionRing R
  let k := ResidueField R
  let M := FractionRing B
  have _ : CharP M 2 := CharP.of_ringHom_of_ne_zero (algebraMap B M) 2 (by decide)
  have _ : CharP k 2 := j.charP j.injective 2
  let _ := ZMod.algebra k 2
  let x : Vars → R := f ∘ X
  let d (i : Fin 6) := x (some (.inl i))
  let u (i : Fin 6) := x (some (.inr (.inl i)))
  let w (i : Fin 5) := x (some (.inr (.inr i)))
  let t := x none
  refine obstruction_of_graph (L := L) d (rows d u w t) w (rows_orthogonal _ _ _ _)
    (rows_right _ _ _ _) ?_ ?_ ?_
  · intro v hv
    let idx (i : Fin 6) : Vars := some (.inl i)
    have hi : Function.Injective idx := fun _ _ e => Sum.inl.inj (Option.some.inj e)
    have hz : j ∘ v = 0 := by
      apply var_aniso hi
      simpa only [d, x, idx, map_zero, map_sum, map_mul, map_pow, Function.comp_apply, hj]
        using congrArg j hv
    exact funext fun i => j.injective (by rw [Pi.zero_apply, map_zero]; exact congrFun hz i)
  · let g : k →ₐ[ZMod 2] M :=
      { j with
        commutes' := fun z => DFunLike.congr_fun (show j.comp (algebraMap (ZMod 2) k) =
          algebraMap (ZMod 2) M from Subsingleton.elim _ _) z }
    apply AlgebraicIndependent.of_comp g
    let φ := IsScalarTower.toAlgHom (ZMod 2) B M
    have h : (g ∘ residue R ∘ pack d (rows d u w t 0) w) =
        (φ ∘ X) ∘ (some : Params → Vars) := by
      funext i
      rcases i with i|i|i
      · exact hj (some (.inl i))
      · exact hj (some (.inr (.inl i)))
      · exact hj (some (.inr (.inr i)))
    rw [h]
    exact ((MvPolynomial.algebraicIndependent_X Vars (ZMod 2)).map' (f := φ)
      (IsFractionRing.injective B M)).comp some (fun _ _ e => Option.some.inj e)
  · change AlgebraicIndependent ℚ (algebraMap R L ∘ universal (f ∘ X))
    rw [← map_universal]
    exact map_universal_independent ((algebraMap R L).comp f)
      ((IsFractionRing.injective R L).comp hf)

end Nine

namespace Nine.Geo

open Module Submodule Five

variable {m n : ℕ} {K L E R : Type} [Field K] [Field L] [Field E] [CommRing R]

def UnitRows (p : Fin n → Fin m) (u : Fin n → Fin m → R) : Prop :=
  ∀ i j, u i (p j) = if i = j then 1 else 0

def rowSpace (u : Fin n → Fin m → L) : Submodule L (Fin m → L) :=
  span L (Set.range u)

lemma row_mem (u : Fin n → Fin m → L) (i) : u i ∈ rowSpace u :=
  subset_span (Set.mem_range_self i)

variable {p : Fin n → Fin m} {u : Fin n → Fin m → L} {U : Submodule L (Fin m → L)}

lemma UnitRows.map {z : Fin n → Fin m → R} (h : UnitRows p z) (f : R →+* E) :
    UnitRows p (fun i => f ∘ z i) := by
  intro i j
  simp [h i j, apply_ite f]

lemma UnitRows.pivot (h : UnitRows p u) (x : Fin n → L) (j) :
    comb u x (p j) = x j := by simp [comb, h _ _, mul_ite]

lemma UnitRows.dim (h : UnitRows p u) : finrank L (rowSpace u) = n := by
  have hi : LinearIndependent L u := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx j
    rw [← h.pivot x j]
    simpa [comb] using congrFun hx (p j)
  rw [rowSpace, finrank_span_eq_card hi, Fintype.card_fin]

lemma UnitRows.rows (h : UnitRows p u) (hd : finrank L U = n)
    (hu : ∀ i, u i ∈ U) : rowSpace u = U := by
  refine eq_of_le_of_finrank_le (span_le.mpr (Set.range_subset_iff.mpr hu)) ?_
  exact h.dim.ge.trans' hd.le

lemma UnitRows.reconstruct (h : UnitRows p u) {x : Fin m → L} (hx : x ∈ rowSpace u) :
    comb u (x ∘ p) = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    funext j
    simp [comb, h _ _, ite_mul]
  | zero => funext j; simp [comb]
  | add y z _ _ hy hz =>
    funext j
    simpa only [comb, Function.comp_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      using congrArg₂ (· + ·) (congrFun hy j) (congrFun hz j)
  | smul a y _ hy =>
    funext j
    simpa only [comb, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      using congrArg (a * ·) (congrFun hy j)

lemma UnitRows.unique (h : UnitRows p u) {x y : Fin m → L}
    (hx : x ∈ rowSpace u) (hy : y ∈ rowSpace u) (he : ∀ i, x (p i) = y (p i)) :
    x = y := by
  have eq : x ∘ p = y ∘ p := funext he
  exact (h.reconstruct hx).symm.trans ((congrArg (comb u) eq).trans (h.reconstruct hy))

lemma UnitRows.defined [Algebra K L] (h : UnitRows p u) (T : IntermediateField K L) :
    DefinedOver (rowSpace u) T ↔ ∀ i j, u i j ∈ T := by
  constructor
  · intro hd i j
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one T (one_ne_zero (α := L))
    have he := h.unique (hd.retract (row_mem u i) f) (row_mem u i) fun l => by
      rw [h i l]
      split <;> simp [hf]
    rw [← he]
    exact (f _).property
  · intro hu
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨row_mem _ i, hu i⟩

lemma rowSpace_map (u : Fin n → Fin m → L) (f : L →+* E) :
    scalarSpace (rowSpace u) f = rowSpace (fun i => f ∘ u i) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ span L (Set.range u) at hx
    change f ∘ x ∈ rowSpace (fun i => f ∘ u i)
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact row_mem _ i
    | zero =>
      rw [show f ∘ (0 : Fin m → L) = 0 by ext; simp]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show f ∘ (x + y) = (f ∘ x) + (f ∘ y) by ext; simp]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [show f ∘ (a • x) = f a • (f ∘ x) by ext; simp]
      exact Submodule.smul_mem _ _ hx
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨_, row_mem _ i, rfl⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule

variable {m n : ℕ} {L : Type} [Field L]

lemma cut_rank {U : Submodule L (Fin m → L)} (h : finrank L U = n + 1)
    (p : (Fin m → L) →ₗ[L] L) (hp : ∃ v ∈ U, p v ≠ 0) :
    finrank L (U ⊓ p.ker : Submodule L _) = n := by
  obtain ⟨v, hv, hn⟩ := hp
  have hlt : finrank L (U ⊓ p.ker : Submodule L _) < n + 1 := by
    by_contra! h'
    have e := eq_of_le_of_finrank_le (inf_le_left (a := U) (b := p.ker))
      (h.le.trans h')
    exact hn (LinearMap.mem_ker.mp ((inf_eq_left.mp e) hv))
  have hu := finrank_sup_add_finrank_inf_eq U p.ker
  rw [h] at hu
  have hf := p.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le p.range
  rw [finrank_self] at hl
  have ht := Submodule.finrank_le (U ⊔ p.ker : Submodule L _)
  omega

variable (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Algebra R L] [IsFractionRing R L]

lemma unit_vector {U : Submodule L (Fin m → L)} (h : 0 < finrank L U) :
    ∃ (v : Fin m → R) (j : Fin m), v j = 1 ∧ algebraMap R L ∘ v ∈ U := by
  obtain ⟨u, hu⟩ := finrank_pos_iff_exists_ne_zero.mp h
  have hn : ∃ i, u.val i ≠ 0 := by
    by_contra! hz
    exact hu (Subtype.ext (funext hz))
  obtain ⟨j, hj⟩ := hn
  let w := ValuationRing.valuation R L
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_max_image (fun i => w (u.val i))
    ⟨j, Finset.mem_univ j⟩
  have hne : u.val l ≠ 0 := by
    intro h0
    have hw := hl j (Finset.mem_univ _)
    simp [hj, h0] at hw
  have hx (i) : ∃ x, algebraMap R L x = u.val i / u.val l := by
    apply (ValuationRing.mem_integer_iff R L _).mp
    change w (u.val i / u.val l) ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (by exact pos_iff_ne_zero.mpr (by simpa using hne))).mpr
      (hl i (Finset.mem_univ _))
  choose v hv using hx
  refine ⟨v, l, (IsFractionRing.injective R L) ?_, ?_⟩
  · rw [hv, div_self hne, map_one]
  · rw [show algebraMap R L ∘ v = (u.val l)⁻¹ • u.val by
      ext i; simp [hv, div_eq_mul_inv, mul_comm]]
    exact U.smul_mem _ u.property

set_option maxHeartbeats 600000 in
theorem integral_chart (U : Submodule L (Fin m → L)) (hd : finrank L U = n) :
    ∃ (p : Fin n → Fin m) (u : Fin n → Fin m → R), UnitRows p u ∧
      rowSpace (fun i => algebraMap R L ∘ u i) = U := by
  induction n generalizing U with
  | zero =>
    let u : Fin 0 → Fin m → R := Fin.elim0
    let p : Fin 0 → Fin m := Fin.elim0
    have h : UnitRows p u := fun i => i.elim0
    exact ⟨p, u, h, (h.map _).rows hd fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v, j, hj, hv⟩ := unit_vector R (U := U) (by omega)
    let q : (Fin m → L) →ₗ[L] L := LinearMap.proj j
    have hp : ∃ x ∈ U, q x ≠ 0 := ⟨_, hv, by simp [q, hj]⟩
    obtain ⟨p, u, hu, he⟩ := ih _ (cut_rank hd q hp)
    have hm (i) : algebraMap R L ∘ u i ∈ U ⊓ q.ker := he ▸ row_mem _ i
    have hz (i) : u i j = 0 := (IsFractionRing.injective R L) (by
      rw [map_zero]; exact LinearMap.mem_ker.mp (hm i).2)
    let w : Fin m → R := v - ∑ i, v (p i) • u i
    have hj' : w j = 1 := by simp [w, Finset.sum_apply, hz, hj]
    have hw (i) : w (p i) = 0 := by simp [w, Finset.sum_apply, hu _ _, mul_ite]
    let p' : Fin (n+1) → Fin m := Fin.cons j p
    let u' : Fin (n+1) → Fin m → R := Fin.cons w u
    have hu' : UnitRows p' u' := by
      intro i l
      cases i using Fin.cases <;> cases l using Fin.cases <;>
        simp [p', u', hj', hw, hz, hu _ _]
      exact Ne.symm (Fin.succ_ne_zero _)
    refine ⟨p', u', hu', (hu'.map _).rows hd ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      have h : algebraMap R L ∘ w = algebraMap R L ∘ v -
          ∑ i, algebraMap R L (v (p i)) • (algebraMap R L ∘ u i) := by
        ext l; simp only [w, Finset.sum_apply, Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, map_sub, map_sum, map_mul]
      change algebraMap R L ∘ w ∈ U
      rw [h]
      exact U.sub_mem hv (U.sum_mem fun i _ => U.smul_mem _ (hm i).1)
    | succ i =>
      simp only [u', Fin.cons_succ]
      exact (hm i).1

lemma chart (U : Submodule L (Fin m → L)) (hd : finrank L U = n) :
    ∃ (p : Fin n → Fin m) (u : Fin n → Fin m → L), UnitRows p u ∧ rowSpace u = U := by
  obtain ⟨p,u,h,e⟩ := integral_chart L U hd
  exact ⟨p,u,h,e⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five

variable {n m : ℕ} {L R k : Type} [Field L] [CommRing R] [Field k] [Algebra R L]

def reduceSpace (r : R →+* k) (U : Submodule L (Fin m → L)) : Submodule k (Fin m → k) :=
  span k ((fun v => r ∘ v) '' {v : Fin m → R | algebraMap R L ∘ v ∈ U})

lemma reduceSpace_mono (r : R →+* k) {U W : Submodule L (Fin m → L)} (h : U ≤ W) :
    reduceSpace r U ≤ reduceSpace r W :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

variable [IsFractionRing R L]

lemma UnitRows.reduce (r : R →+* k) {u : Fin n → Fin m → R} {p : Fin n → Fin m}
    (h : UnitRows p u) : reduceSpace r (rowSpace (fun i => algebraMap R L ∘ u i)) =
      rowSpace (fun i => r ∘ u i) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    have he := (h.map (algebraMap R L)).reconstruct hv
    have e (j) : v j = ∑ i, v (p i) * u i j := by
      apply IsFractionRing.injective R L
      simpa only [comb, Function.comp_apply, map_sum, map_mul] using (congrFun he j).symm
    have e' : r ∘ v = ∑ i, r (v (p i)) • (r ∘ u i) := by
      ext j
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [e, map_sum]
      simp only [map_mul]
    change r ∘ v ∈ rowSpace (fun i => r ∘ u i)
    rw [e']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row_mem _ i)
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨u i, row_mem (fun l => algebraMap R L ∘ u l) i, rfl⟩

variable [IsDomain R] [ValuationRing R]

theorem reduceSpace_dim (r : R →+* k) (U : Submodule L (Fin m → L)) :
    finrank k (reduceSpace r U) = finrank L U := by
  obtain ⟨p,u,h,e⟩ := integral_chart R U rfl
  rw [← e, h.reduce]
  exact (h.map r).dim.trans (h.map (algebraMap R L)).dim.symm

theorem reduceSpace_meet (r : R →+* k) (U W : Submodule L (Fin m → L)) :
    finrank L (U ⊓ W : Submodule L _) ≤
      finrank k (reduceSpace r U ⊓ reduceSpace r W : Submodule k _) := by
  rw [← reduceSpace_dim r]
  exact finrank_mono (le_inf (reduceSpace_mono _ inf_le_left) (reduceSpace_mono _ inf_le_right))

omit [ValuationRing R] [IsDomain R] in
lemma integral_perp (r : R →+* k) {a : Fin m → R} {U : Submodule L (Fin m → L)}
    (h : ∀ x ∈ U, ∀ y ∈ U, B (algebraMap R L ∘ a) x y = 0) :
    ∀ x ∈ reduceSpace r U, ∀ y ∈ reduceSpace r U, B (r ∘ a) x y = 0 := by
  let s := (fun v => r ∘ v) '' {v : Fin m → R | algebraMap R L ∘ v ∈ U}
  have he : ∀ x ∈ s, ∀ y ∈ s, B (r ∘ a) x y = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hv : (∑ i, a i * x i * y i) = 0 := by
      apply IsFractionRing.injective R L
      simpa only [B, map_sum, map_mul, Function.comp_apply, map_zero] using h _ hx _ hy
    simpa only [B, map_sum, map_mul, Function.comp_apply, map_zero] using congrArg r hv
  have hs (x) (hx : ∀ y ∈ s, B (r ∘ a) x y = 0) :
      ∀ y ∈ reduceSpace r U, B (r ∘ a) x y = 0 := by
    have hle : span k s ≤ (OGr.pair (r ∘ a) x).ker := span_le.mpr fun y hy => hx y hy
    exact fun y hy => LinearMap.mem_ker.mp (hle hy)
  intro x hx y hy
  rw [Five.symm]
  exact hs y (fun z hz => (Five.symm _ _ _).trans (hs z (he z hz) y hy)) x hx

end Nine.Geo

namespace Nine.Geo

open Reduction Module

variable {K R L k : Type} [Field K] [CommRing R] [Field L] [Field k]
  [Algebra K R] [Algebra K L] [Algebra R L] [IsScalarTower K R L] [Algebra K k]

def fieldAt [IsLocalRing R] (r : R →ₐ[K] k) (hr : Function.Surjective r)
    (T : IntermediateField K L) : IntermediateField K k where
  carrier := {x | HasLift (algebraMap R L) r.toRingHom T x}
  zero_mem' := ⟨0, by rw [map_zero]; exact T.zero_mem, map_zero _⟩
  one_mem' := ⟨1, by rw [map_one]; exact T.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y, by rw [map_add]; exact T.add_mem hx hy, map_add _ _ _⟩
  mul_mem' := fun hx hy => HasLift.mul hx hy
  algebraMap_mem' := fun c => ⟨algebraMap K R c,
    by rw [← IsScalarTower.algebraMap_apply]; exact T.algebraMap_mem _, r.commutes _⟩
  inv_mem' := by
    intro x hx
    by_cases hn : x = 0
    · rw [hn,inv_zero]
      exact ⟨0, by rw [map_zero]; exact T.zero_mem, map_zero _⟩
    apply HasLift.unscale (r := r.toRingHom) hr hx hn
    rw [mul_inv_cancel₀ hn]
    exact ⟨1, by rw [map_one]; exact T.one_mem, map_one _⟩

variable [IsFractionRing R L]

lemma lift_trdeg {ι : Type} (r : R →ₐ[K] k) (v : ι → R)
    (h : AlgebraicIndependent K (r ∘ v)) :
    AlgebraicIndependent K (algebraMap R L ∘ v) :=
  (AlgebraicIndependent.of_comp r h).map' (f := IsScalarTower.toAlgHom K R L)
    (IsFractionRing.injective R L)

theorem fieldAt_le [IsLocalRing R] (r : R →ₐ[K] k) (hr : Function.Surjective r)
    (T : IntermediateField K L) :
    Algebra.trdeg K (fieldAt r hr T) ≤ Algebra.trdeg K T := by
  let S := fieldAt r hr T
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K S
  rw [← hs.cardinalMk_eq_trdeg]
  let a (i : s) := i.val.val
  have h : AlgebraicIndependent K a :=
    hs.1.map' (f := S.val) Subtype.val_injective
  have hl (i : s) : HasLift (algebraMap R L) r.toRingHom T (a i) := i.val.property
  choose v hv he using hl
  have hi : AlgebraicIndependent K (algebraMap R L ∘ v) :=
    lift_trdeg r v (by rw [show r ∘ v = a from funext he]; exact h)
  let u (i : s) : T := ⟨_, hv i⟩
  exact (AlgebraicIndependent.of_comp (x := u) T.val hi).cardinalMk_le_trdeg

variable [IsDomain R] [ValuationRing R]

theorem small_at {a : Fin 9 → L} (r : R →ₐ[K] k) (hr : Function.Surjective r)
    {U : OGr a 3} (h : SmallSpace K U) :
    ∃ S : IntermediateField K k, Algebra.trdeg K S ≤ 7 ∧
      DefinedOver (reduceSpace r.toRingHom U.carrier) S := by
  obtain ⟨T,ht,hu⟩ := h
  refine ⟨fieldAt r hr T, (fieldAt_le r hr T).trans ht, ?_⟩
  obtain ⟨p,u,h,e⟩ := integral_chart R U.carrier U.dim
  rw [← e] at hu ⊢
  rw [h.reduce, (h.map r.toRingHom).defined]
  intro i j
  exact ⟨u i j, ((h.map (algebraMap R L)).defined T).mp hu i j, rfl⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule

variable {R S K L M k F : Type} [CommRing R] [CommRing S] [Field K] [Field L]
  [Field M] [Field k] [Field F] {m : ℕ}

theorem scalarSpace_dim (f : L →+* M) (A : Submodule L (Fin m → L)) :
    finrank M (scalarSpace A f) = finrank L A := by
  obtain ⟨p, u, h, he⟩ := chart A rfl
  rw [← he, rowSpace_map]
  exact (h.map f).dim.trans h.dim.symm

lemma scalarSpace_comp (f : L →+* M) (g : M →+* F) (A : Submodule L (Fin m → L)) :
    scalarSpace (scalarSpace A f) g = scalarSpace A (g.comp f) := by
  obtain ⟨p, u, _, he⟩ := chart A rfl
  rw [← he, rowSpace_map, rowSpace_map, rowSpace_map]
  rfl

theorem scalar_reduce [IsDomain R] [ValuationRing R] [Algebra R L] [IsFractionRing R L]
    [Algebra S M] [IsFractionRing S M]
    (f : R →+* S) (g : L →+* M) (h : k →+* F) (r : R →+* k) (s : S →+* F)
    (hf : ∀ z, algebraMap S M (f z) = g (algebraMap R L z))
    (hr : ∀ z, s (f z) = h (r z)) (A : Submodule L (Fin m → L)) :
    reduceSpace s (scalarSpace A g) = scalarSpace (reduceSpace r A) h := by
  obtain ⟨p, u, hu, he⟩ := integral_chart R A rfl
  rw [← he, hu.reduce, rowSpace_map, rowSpace_map]
  have h1 : (fun i => g ∘ (algebraMap R L ∘ u i)) =
      (fun i => algebraMap S M ∘ (f ∘ u i)) := by
    ext i j; exact (hf _).symm
  have h2 : (fun i => h ∘ (r ∘ u i)) = (fun i => s ∘ (f ∘ u i)) := by
    ext i j; exact (hr _).symm
  have hf' : UnitRows p (fun i => f ∘ u i) := fun i j => by simp [hu i j, apply_ite f]
  rw [h1, h2]
  exact hf'.reduce s

def Passes [Algebra K L] (a : Fin 9 → K) (A : Submodule L (Fin 9 → L)) : Prop :=
  ∀ (N : Type) [Field N] [Algebra K N] [Algebra L N] [IsScalarTower K L N]
    [FiniteDimensional L N] (U : OGr (algebraMap K N ∘ a) 3), SmallSpace K U →
    2 ≤ finrank N (scalarSpace A (algebraMap L N) ⊓ U.carrier : Submodule N _) →
    Even (finrank L N)

theorem lifted_meet [IsDomain S] [ValuationRing S] [Algebra S M] [IsFractionRing S M]
    [Algebra K S] [Algebra K M] [IsScalarTower K S M] [Algebra K F]
    (s : S →ₐ[K] F) (hs : Function.Surjective s)
    (A : Submodule M (Fin 9 → M)) {a : Fin 9 → K} (U : OGr (algebraMap K M ∘ a) 3)
    (hu : SmallSpace K U) (hm : 2 ≤ finrank M (A ⊓ U.carrier : Submodule M _)) :
    ∃ V : OGr (algebraMap K F ∘ a) 3, SmallSpace K V ∧
      2 ≤ finrank F (reduceSpace s.toRingHom A ⊓ V.carrier : Submodule F _) := by
  have he (x) (hx : x ∈ U.carrier) (y) (hy : y ∈ U.carrier) :
      Five.B (algebraMap S M ∘ algebraMap K S ∘ a) x y = 0 := by
    have e : algebraMap S M ∘ algebraMap K S ∘ a = algebraMap K M ∘ a :=
      funext fun i => (IsScalarTower.algebraMap_apply K S M _).symm
    rw [e]
    exact U.perp _ hx _ hy
  have hv := integral_perp s.toRingHom he
  rw [show s.toRingHom ∘ algebraMap K S ∘ a = algebraMap K F ∘ a from
    funext fun i => s.commutes _] at hv
  exact ⟨⟨reduceSpace s.toRingHom U.carrier, (reduceSpace_dim _ _).trans U.dim, hv⟩,
    small_at s hs hu, hm.trans (reduceSpace_meet _ _ _)⟩

end Nine.Geo

namespace Nine.Geo

open Module IsLocalRing

variable {K R L k F : Type} [Field K] [CommRing R] [Field L] [Field k] [Field F]

lemma residue_extension [IsLocalRing R] (r : R →+* k) (hr : Function.Surjective r)
    (F : Type) [Field F] [Algebra (ResidueField R) F] (ho : Odd (finrank (ResidueField R) F)) :
    ∃ (_ : Algebra k F) (_ : FiniteDimensional k F), Odd (finrank k F) ∧
      ∀ z, algebraMap k F (r z) = algebraMap (ResidueField R) F (residue R z) := by
  have _ := IsLocalHom.of_surjective r hr
  let g := ResidueField.lift r
  have hg : Function.Bijective g :=
    ⟨g.injective, fun y => by obtain ⟨x,rfl⟩ := hr y; exact ⟨residue R x,rfl⟩⟩
  let e := (RingEquiv.ofBijective g hg).symm
  let _ : Algebra k (ResidueField R) := e.toRingHom.toAlgebra
  let _ : Algebra k F := Algebra.compHom F e.toRingHom
  have _ : IsScalarTower k (ResidueField R) F := IsScalarTower.of_algebraMap_eq' rfl
  have h1 : finrank k (ResidueField R) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr e.bijective
  have hn : Odd (finrank k F) := by
    rw [← finrank_mul_finrank k (ResidueField R), h1, one_mul]
    exact ho
  have hd : 0 < finrank k F := by obtain ⟨j,hj⟩ := hn; omega
  refine ⟨inferInstance, finite_of_finrank_pos hd, hn, fun z => ?_⟩
  rw [IsScalarTower.algebraMap_apply k (ResidueField R) F]
  exact congrArg _ (e.apply_symm_apply (residue R z))

variable [IsDomain R] [IsDiscreteValuationRing R] [Algebra R L] [IsFractionRing R L]
    [Algebra K R] [Algebra K L] [IsScalarTower K R L] [Algebra K k]

set_option maxHeartbeats 850000 in
theorem passes_at [CharZero K] (r : R →ₐ[K] k) (hr : Function.Surjective r)
    {a : Fin 9 → K} {A : Submodule L (Fin 9 → L)} (h : Passes a (reduceSpace r.toRingHom A)) :
    Passes a A := by
  intro M _ _ _ _ _ U hu hm
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  let _ : Algebra R M := Algebra.compHom M (algebraMap R L)
  have _ : IsScalarTower R L M := IsScalarTower.of_algebraMap_eq' rfl
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  obtain ⟨S,F,_,_,_,_,_,_,_,_,f,s,hF,hs,hf,he⟩ := Reduction.odd_place R L M ho
  obtain ⟨_,_,hodd,hsf⟩ := residue_extension r.toRingHom hr F hF
  let _ : Algebra K F := Algebra.compHom F (algebraMap K k)
  have _ : IsScalarTower K k F := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra K S := (f.comp (algebraMap K R)).toAlgebra
  have _ : IsScalarTower K S M := IsScalarTower.of_algebraMap_eq fun z => by
    change _ = algebraMap S M (f (algebraMap K R z))
    rw [hf, IsScalarTower.algebraMap_apply R L M, ← IsScalarTower.algebraMap_apply K R L,
      ← IsScalarTower.algebraMap_apply K L M]
  let s' : S →ₐ[K] F :=
    { s with
      commutes' := fun c => by
        change s (f (algebraMap K R c)) = _
        rw [he, ← hsf, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, r.commutes,
          ← IsScalarTower.algebraMap_apply] }
  obtain ⟨V,hv,hmeet⟩ := lifted_meet s' hs _ U hu hm
  have e : reduceSpace s'.toRingHom (scalarSpace A (algebraMap L M)) =
      scalarSpace (reduceSpace r.toRingHom A) (algebraMap k F) :=
    scalar_reduce f (algebraMap L M) _ _ s hf (fun z => (he z).trans (hsf z).symm) _
  rw [e] at hmeet
  exact Nat.not_even_iff_odd.mpr hodd (h F V hv hmeet)

end Nine.Geo

namespace Nine.Geo

open Polynomial IsLocalRing

theorem zero_param (L : Type) [Field L] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra L R)
      (r : R →ₐ[L] L) (z : R), r z = 0 ∧ Transcendental L z := by
  let p := (idealX L).asIdeal
  let R := Localization.AtPrime p
  let f := algebraMap L[X] R
  have hf : Function.Injective f := IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  have _ : IsDiscreteValuationRing R :=
    @IsDedekindDomainDvr.is_dvr_at_nonzero_prime L[X] _ (inferInstanceAs (IsDomain L[X]))
      inferInstance p (idealX L).ne_bot inferInstance
  let g : L[X] →+* L := constantCoeff
  have hg (s : p.primeCompl) : IsUnit (g s.val) :=
    isUnit_iff_ne_zero.mpr fun h => s.property (by
      have hp : RingHom.ker g ≤ p := le_of_eq ker_constantCoeff
      exact hp h)
  let r : R →+* L := IsLocalization.lift hg
  have he (z) : r (f z) = g z := IsLocalization.lift_eq _ _
  let ρ : R →ₐ[L] L :=
    { r with
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply L L[X] R]
        exact (he (C a)).trans (by simp [g]) }
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, ρ, f X,
    (he X).trans (by simp [g]), ?_⟩
  exact (transcendental_algebraMap_iff hf).mpr (Polynomial.transcendental_X L)

end Nine.Geo

namespace Nine.Geo

open Submodule Module MvPolynomial

variable {m n : ℕ} {K L R M : Type} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Field M]

theorem reduce_rows [IsDomain R] [ValuationRing R] [Algebra R M] [IsFractionRing R M]
    (r : R →+* L) (u : Fin n → Fin m → R)
    (hd : finrank L (rowSpace (fun i => r ∘ u i)) = n) :
    reduceSpace r (rowSpace (fun i => algebraMap R M ∘ u i)) =
      rowSpace (fun i => r ∘ u i) ∧ finrank M (rowSpace (fun i => algebraMap R M ∘ u i)) = n := by
  let U := rowSpace (fun i => algebraMap R M ∘ u i)
  have hl : rowSpace (fun i => r ∘ u i) ≤ reduceSpace r U := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨u i, row_mem (fun l => algebraMap R M ∘ u l) i, rfl⟩
  have hle : finrank M U ≤ n := (finrank_range_le_card _).trans (Fintype.card_fin n).le
  have he := eq_of_le_of_finrank_le hl ((reduceSpace_dim _ _).le.trans (hle.trans hd.ge))
  exact ⟨he.symm, (reduceSpace_dim r U).symm.trans (by rw [← he]; exact hd)⟩

def Good [Algebra K M] (a : Fin 9 → K) (u : Fin 3 → Fin 9 → M) : Prop :=
  finrank M (rowSpace u) = 3 ∧ Passes a (rowSpace u)

variable [CharZero K] {a : Fin 9 → K}

theorem Good.move [IsDomain R] [IsDiscreteValuationRing R] [Algebra L R]
    [Algebra L M] [Algebra R M] [IsScalarTower L R M] [IsFractionRing R M]
    [Algebra K M] [IsScalarTower K L M]
    (r : R →ₐ[L] L) (u : Fin 3 → Fin 9 → R)
    (h : Good a (fun i => r ∘ u i)) :
    Good a (fun i => algebraMap R M ∘ u i) := by
  let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
  have _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K R M := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K L R, ← IsScalarTower.algebraMap_apply L R M,
      ← IsScalarTower.algebraMap_apply K L M]
  let s := r.restrictScalars K
  have hs : Function.Surjective s := fun x => ⟨algebraMap L R x, r.commutes x⟩
  obtain ⟨e,d⟩ := reduce_rows (M := M) r.toRingHom u h.1
  refine ⟨d, passes_at s hs ?_⟩
  change Passes a (reduceSpace r.toRingHom _)
  rw [e]
  exact h.2

theorem Good.parameter {d : ℕ} (P : Fin 3 → Fin 9 → MvPolynomial (Fin (d+1)) L)
    (h : Good a (fun i j => aeval (0 : Fin (d+1) → L) (P i j))) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra L M) (_ : Algebra K M) (_ : IsScalarTower K L M)
      (t : M), Transcendental L t ∧
      Good a (fun i j => aeval (Fin.cons t (0 : Fin d → M)) (P i j)) := by
  obtain ⟨R,_,_,_,_,r,z,hz,ht⟩ := zero_param L
  obtain ⟨M,_,_,_⟩ : ∃ (M : Type) (_ : Field M) (_ : Algebra R M), IsFractionRing R M :=
    ⟨FractionRing R, inferInstance, inferInstance, inferInstance⟩
  let _ : Algebra L M := Algebra.compHom M (algebraMap L R)
  have _ : IsScalarTower L R M := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra K M := Algebra.compHom M (algebraMap K L)
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  let t := algebraMap R M z
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, t,
    (transcendental_algebraMap_iff (IsFractionRing.injective R M)).mpr ht, ?_⟩
  let b : Fin (d+1) → R := Fin.cons z 0
  let u (i j) := aeval b (P i j)
  have hr : (fun i => r ∘ u i) = fun i j => aeval (0 : Fin (d+1) → L) (P i j) := by
    funext i j
    simp only [u, Function.comp_apply, comp_aeval_apply]
    rw [show (fun i => r (b i)) = 0 from funext fun i => by
      cases i using Fin.cases <;> simp [b, hz]]
  have he : (fun i => algebraMap R M ∘ u i) =
      fun i j => aeval (Fin.cons t (0 : Fin d → M)) (P i j) := by
    let f := IsScalarTower.toAlgHom L R M
    funext i j
    change f (aeval b (P i j)) = _
    rw [comp_aeval_apply, show (fun i => f (b i)) = Fin.cons t (0 : Fin d → M) from
      funext fun i => by cases i using Fin.cases <;> simp [b,t,f]]
  rw [← he]
  exact Good.move r u (hr.symm ▸ h)

end Nine.Geo

namespace Nine.Geo

open MvPolynomial

variable {K L M N : Type} [Field K] [Field L] [Field M] [Field N] {d : ℕ}
  [Algebra L M] [Algebra M N] [Algebra L N] [IsScalarTower L M N]

lemma indep_cons {x : Fin d → N} {t : M}
    (ht : Transcendental L t) (hx : AlgebraicIndependent M x) :
    AlgebraicIndependent L (Fin.cons (algebraMap M N t) x) := by
  have h : AlgebraicIndependent L (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  let e : Fin (d+1) → Fin d ⊕ Unit := Fin.cons (Sum.inr ()) Sum.inl
  have hi : Function.Injective e := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [e]
  convert (h.sumElim_comp hx).comp e hi using 1
  ext i
  cases i using Fin.cases <;> simp [e]

noncomputable def specializeOne (t : M) (P : MvPolynomial (Fin (d+1)) L) : MvPolynomial (Fin d) M :=
  bind₁ (Fin.cons (C t) X) (MvPolynomial.map (algebraMap L M) P)

lemma specialize_eval (x : Fin d → N) (t : M) (P : MvPolynomial (Fin (d+1)) L) :
    aeval x (specializeOne t P) = aeval (Fin.cons (algebraMap M N t) x) P := by
  rw [specializeOne, aeval_bind₁, aeval_map_algebraMap]
  congr 2
  ext i
  cases i using Fin.cases <;> simp

theorem Good.family [CharZero K] [Algebra K L] {a : Fin 9 → K}
    (P : Fin 3 → Fin 9 → MvPolynomial (Fin d) L)
    (h : Good a (fun i j => aeval (0 : Fin d → L) (P i j))) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra L B) (_ : Algebra K B) (_ : IsScalarTower K L B)
      (x : Fin d → B), AlgebraicIndependent L x ∧ Good a (fun i j => aeval x (P i j)) := by
  induction d generalizing L with
  | zero =>
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, 0,
      algebraicIndependent_empty_type_iff.mpr (algebraMap L L).injective, h⟩
  | succ d ih =>
    obtain ⟨E,_,_,_,_,t,ht,he⟩ := Good.parameter P h
    let Q (i j) := specializeOne t (P i j)
    have hh : Good a (fun i j => aeval (0 : Fin d → E) (Q i j)) := by
      simpa only [Q, specialize_eval, Algebra.algebraMap_self_apply] using he
    obtain ⟨B,_,_,_,_,x,hx,hb⟩ := ih Q hh
    let _ : Algebra L B := Algebra.compHom B (algebraMap L E)
    have _ : IsScalarTower L E B := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply L E B, ← IsScalarTower.algebraMap_apply K L E,
        ← IsScalarTower.algebraMap_apply K E B]
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
      Fin.cons (algebraMap E B t) x, indep_cons ht hx, ?_⟩
    simpa only [Q, specialize_eval] using hb

end Nine.Geo

namespace Nine.Geo

open MvPolynomial

variable {K L ι E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra L E]

lemma eval_rename {κ : Type} (g : ι → κ) (x : κ → E) (P : MvPolynomial ι L) :
    aeval x (rename g P) = aeval (x ∘ g) P := by
  have h : (aeval x).comp (rename g) = (aeval (x ∘ g) : MvPolynomial ι L →ₐ[L] E) := by
    ext; simp
  exact DFunLike.congr_fun h P

theorem Good.params [CharZero K] [Fintype ι] {a : Fin 9 → K}
    (P : Fin 3 → Fin 9 → MvPolynomial ι L)
    (h : Good a (fun i j => aeval (0 : ι → L) (P i j))) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra L B) (_ : Algebra K B) (_ : IsScalarTower K L B)
      (x : ι → B), AlgebraicIndependent L x ∧ Good a (fun i j => aeval x (P i j)) := by
  let e := Fintype.equivFin ι
  let Q (i j) := rename e (P i j)
  have h0 : Good a (fun i j => aeval (0 : Fin (Fintype.card ι) → L) (Q i j)) := by
    simp only [Q, eval_rename]
    exact h
  obtain ⟨B,_,_,_,_,x,hx,he⟩ := Good.family Q h0
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    x ∘ e, hx.comp e e.injective, by simpa only [Q, eval_rename] using he⟩

lemma universal_eval {τ N : Type} [Field N] [Algebra L N] {x : ι → E}
    (hx : AlgebraicIndependent L x) (f : τ → MvPolynomial ι L) (P : MvPolynomial τ L)
    (he : aeval (fun i => aeval x (f i)) P = 0) (y : ι → N) :
    aeval (fun i => aeval y (f i)) P = 0 := by
  rw [← aeval_bind₁] at he ⊢
  rw [(algebraicIndependent_iff.mp hx) _ he, map_zero]

end Nine.Geo

namespace Nine.Geo

open Five Module Submodule LinearMap

variable {K : Type} [Field K] {m : ℕ} {a : Fin m → K}

def pairing (a : Fin m → K) : LinearMap.BilinForm K (Fin m → K) where
  toFun := OGr.pair a
  map_add' x y := by
    apply LinearMap.ext; intro z
    change B a (x+y) z = B a x z + B a y z
    rw [Five.symm, right_add, Five.symm a z x, Five.symm a z y]
  map_smul' c x := by
    apply LinearMap.ext; intro z
    change B a (c • x) z = c * B a x z
    rw [Five.symm, B_smul_right, Five.symm a z x]

lemma nondeg (ha : ∀ i, a i ≠ 0) : (pairing a).Nondegenerate := by
  constructor
  · intro x h
    by_contra hn
    obtain ⟨y,hy⟩ := orthog_point ha x hn
    exact hy (h y)
  · intro x h
    by_contra hn
    obtain ⟨y,hy⟩ := orthog_point ha x hn
    exact hy ((Five.symm _ _ _).trans (h y))

lemma refl_pair (a : Fin m → K) : (pairing a).IsRefl :=
  (show (pairing a).IsSymm from ⟨fun x y => Five.symm a x y⟩).isRefl

abbrev perp (a : Fin m → K) (W : Submodule K (Fin m → K)) :=
  (pairing a).orthogonal W

lemma perp_perp (ha : ∀ i, a i ≠ 0) (W : Submodule K (Fin m → K)) :
    perp a (perp a W) = W :=
  BilinForm.orthogonal_orthogonal (nondeg ha) (refl_pair _) _

lemma perp_apply {W : Submodule K (Fin m → K)} {u v : Fin m → K}
    (hu : u ∈ W) (hv : v ∈ perp a W) : B a u v = 0 :=
  BilinForm.mem_orthogonal_iff.mp hv _ hu

lemma perp_rank (ha : ∀ i, a i ≠ 0) (W : Submodule K (Fin m → K)) :
    finrank K (perp a W) = m - finrank K W := by
  rw [perp, BilinForm.finrank_orthogonal (nondeg ha), finrank_pi, Fintype.card_fin]

lemma perp_sep (ha : ∀ i, a i ≠ 0) {W : Submodule K (Fin m → K)} {x : Fin m → K}
    (hx : x ∉ W) : ∃ w ∈ perp a W, B a x w ≠ 0 := by
  by_contra! h
  apply hx
  rw [← perp_perp ha W]
  exact BilinForm.mem_orthogonal_iff.mpr fun w hw => (Five.symm a _ _).trans (h _ hw)

lemma perp_sep_two (ha : ∀ i, a i ≠ 0) {W : Submodule K (Fin m → K)} {x y : Fin m → K}
    (hx : x ∉ W) (hy : y ∉ W) : ∃ w ∈ perp a W, B a x w ≠ 0 ∧ B a y w ≠ 0 := by
  obtain ⟨u,hu,hxu⟩ := perp_sep ha hx
  obtain ⟨v,hv,hyv⟩ := perp_sep ha hy
  by_cases h : B a y u = 0
  · by_cases h' : B a x v = 0
    · exact ⟨u+v, (perp a W).add_mem hu hv, by simpa [right_add, h'],
        by simpa [right_add, h]⟩
    · exact ⟨v,hv,h',hyv⟩
  · exact ⟨u,hu,hxu,h⟩

variable [NeZero (2 : K)]

lemma perp_regular (ha : ∀ i, a i ≠ 0) {W : Submodule K (Fin m → K)}
    (h : 2 * finrank K W < m) : ∃ z ∈ perp a W, B a z z ≠ 0 := by
  by_contra! hz
  have hl : perp a W ≤ perp a (perp a W) := by
    intro x hx
    apply BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    have e := hz _ ((perp a W).add_mem hy hx)
    rw [B_add_norm, hz _ hy, hz _ hx, zero_add, zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left (NeZero.ne _)
  rw [perp_perp ha] at hl
  have he := finrank_mono hl
  rw [perp_rank ha] at he
  omega

lemma middle (ha : ∀ i, a i ≠ 0) {W : Submodule K (Fin m → K)} {x y : Fin m → K}
    (hx : x ∉ W) (hy : y ∉ W) (hp : x ∈ perp a W)
    (hx0 : B a x x = 0) (hxy : B a x y = 0) :
    ∃ z ∈ perp a W, B a z z = 0 ∧ B a x z ≠ 0 ∧ B a y z ≠ 0 := by
  obtain ⟨w,hw,hxw,hyw⟩ := perp_sep_two ha hx hy
  let t := B a w w / (2 * B a x w)
  refine ⟨w - t • x, (perp a W).sub_mem hw ((perp a W).smul_mem t hp), ?_, ?_, ?_⟩
  · rw [B_sub_norm, B_smul_right, Five.symm a _ x, B_smul_right, hx0,
      B_smul_right, Five.symm a w x]
    unfold t
    field_simp
    ring
  · simpa [B_sub_right, B_smul_right, hx0]
  · simpa [B_sub_right, B_smul_right, (Five.symm a y x).trans hxy]

end Nine.Geo

namespace Nine.Geo

open Five Module Submodule

variable {K : Type} [Field K] {m : ℕ} {a v : Fin m → K}

def mirror (a v : Fin m → K) : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun x := x - (2 * B a v x / B a v v) • v
  map_add' x y := by
    rw [right_add, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, B_smul_right, RingHom.id_apply, smul_eq_mul]
    ring

lemma mirror_eq (a v x : Fin m → K) :
    mirror a v x = x - (2 * B a v x / B a v v) • v := rfl

lemma mirror_fixed {x : Fin m → K} (h : B a x v = 0) :
    mirror a v x = x := by simp [mirror_eq, Five.symm a v x, h]

lemma mirror_mirror (hv : B a v v ≠ 0) (x : Fin m → K) :
    mirror a v (mirror a v x) = x := by
  rw [mirror_eq, mirror_eq, B_sub_right, B_smul_right, div_mul_cancel₀ _ hv]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma mirror_pair (hv : B a v v ≠ 0) (x y : Fin m → K) :
    B a (mirror a v x) (mirror a v y) = B a x y := by
  rw [mirror_eq, mirror_eq, B_sub_right, B_smul_right, Five.symm a _ y, B_sub_right,
    B_smul_right, Five.symm a y x, Five.symm a (_-_) v, B_sub_right, B_smul_right, Five.symm a y v]
  field_simp
  ring

variable [NeZero (2 : K)]

lemma match_one {x y : Fin m → K} (hx : B a x x = 0) (hy : B a y y = 0)
    (h : B a x y ≠ 0) :
    B a (x-y) (x-y) ≠ 0 ∧ mirror a (x-y) x = y := by
  have he : B a (x-y) (x-y) ≠ 0 := by simp [B_sub_norm, hx, hy, h, NeZero.ne (2 : K)]
  refine ⟨he, ?_⟩
  rw [mirror_eq, (div_eq_one_iff_eq he).mpr ?_, one_smul, sub_sub_cancel]
  rw [Five.symm a (x-y) x, B_sub_right, B_sub_norm, hx, hy]
  ring

theorem match_pair (ha : ∀ i, a i ≠ 0) {W V : Submodule K (Fin m → K)}
    (hle : W ≤ V) (hd : 2 * finrank K V < m)
    {x y : Fin m → K} (hx : x ∉ W) (hy : y ∉ W) (hyV : y ∈ V)
    (hxp : x ∈ perp a W) (hyp : y ∈ perp a W) (hx0 : B a x x = 0) (hy0 : B a y y = 0) :
    ∃ v w, B a v v ≠ 0 ∧ B a w w ≠ 0 ∧
      mirror a w (mirror a v x) = y ∧ ∀ z ∈ W, mirror a w (mirror a v z) = z := by
  by_cases h : B a x y = 0
  · obtain ⟨u,hu,hu0,hxu,hyu⟩ := middle ha hx hy hxp hx0 h
    obtain ⟨hv,he⟩ := match_one hx0 hu0 hxu
    obtain ⟨hw,hf⟩ := match_one hu0 hy0 (by rw [Five.symm]; exact hyu)
    refine ⟨x-u,u-y,hv,hw,by rw [he,hf],fun z hz => ?_⟩
    rw [mirror_fixed (perp_apply hz ((perp a W).sub_mem hxp hu)),
        mirror_fixed (perp_apply hz ((perp a W).sub_mem hu hyp))]
  · obtain ⟨w, hw, hw'⟩ := perp_regular ha hd
    obtain ⟨hv, he⟩ := match_one hx0 hy0 h
    refine ⟨x-y, w, hv, hw', by rw [he, mirror_fixed (perp_apply hyV hw)], fun z hz => ?_⟩
    rw [mirror_fixed (perp_apply hz ((perp a W).sub_mem hxp hyp)),
      mirror_fixed (perp_apply (hle hz) hw)]

end Nine.Geo

namespace Nine.Geo

open Five Module Submodule

variable {m n : ℕ} {K L : Type} [Field K] [Field L] {a : Fin m → K}
  {u : Fin n → Fin m → K}

structure IsoRows (a : Fin m → K) (u : Fin n → Fin m → K) : Prop where
  ind : LinearIndependent K u
  ortho : ∀ i j, B a (u i) (u j) = 0

lemma IsoRows.rank (h : IsoRows a u) : finrank K (rowSpace u) = n := by
  rw [rowSpace, finrank_span_eq_card h.ind, Fintype.card_fin]

lemma IsoRows.row_perp (h : IsoRows a u) (i : Fin n) : u i ∈ perp a (rowSpace u) := by
  have e : rowSpace u ≤ (OGr.pair a (u i)).ker :=
    span_le.mpr (Set.range_subset_iff.mpr (h.ortho i))
  exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
    (Five.symm a _ _).trans (LinearMap.mem_ker.mp (e hy))

def IsoRows.space (h : IsoRows a u) : OGr a n where
  carrier := rowSpace u
  dim := h.rank
  perp x hx y hy := by
    have e : rowSpace u ≤ perp a (rowSpace u) :=
      span_le.mpr (Set.range_subset_iff.mpr h.row_perp)
    exact perp_apply hx (e hy)

theorem space_rows (A : OGr a n) : ∃ u : Fin n → Fin m → K, IsoRows a u ∧ rowSpace u = A.carrier := by
  obtain ⟨p,u,h,e⟩ := chart A.carrier A.dim
  have hu (i) : u i ∈ A.carrier := e ▸ row_mem _ i
  exact ⟨u, ⟨linearIndependent_iff_card_eq_finrank_span.mpr
    ((Fintype.card_fin _).trans h.dim.symm), fun i j => A.perp _ (hu i) _ (hu j)⟩,e⟩

lemma IsoRows.map (h : IsoRows a u) (f : K →+* L) :
    IsoRows (f ∘ a) (fun i => f ∘ u i) := by
  constructor
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    have he := scalarSpace_dim f (rowSpace u)
    rw [rowSpace_map, h.rank] at he
    exact (Fintype.card_fin n).trans he.symm
  · intro i j
    simpa only [B, map_zero, Function.comp_apply, map_sum, map_mul] using congrArg f (h.ortho i j)

lemma IsoRows.reflect (h : IsoRows a u) {v : Fin m → K} (hv : B a v v ≠ 0) :
    IsoRows a (mirror a v ∘ u) :=
  ⟨h.ind.map' _ (LinearMap.ker_eq_bot.mpr (Function.Involutive.injective (mirror_mirror hv))),
    fun i j => (mirror_pair hv _ _).trans (h.ortho i j)⟩

end Nine.Geo

namespace Nine.Geo

open Five Module Submodule

abbrev Directions (K : Type) (m d : ℕ) := Fin d → (Fin m → K) × (Fin m → K)

variable {K : Type} [Field K] {m n d : ℕ} {a : Fin m → K}
  {u y : Fin n → Fin m → K}

def Regular (a : Fin m → K) (c : Directions K m d) : Prop :=
  ∀ i, B a (c i).1 (c i).1 ≠ 0 ∧ B a (c i).2 (c i).2 ≠ 0

def act (a : Fin m → K) : {d : ℕ} → Directions K m d → (Fin m → K) → (Fin m → K)
  | 0, _ => id
  | d+1, c => mirror a (c (Fin.last d)).2 ∘ mirror a (c (Fin.last d)).1 ∘
      act a (c ∘ Fin.castSucc)

lemma IsoRows.act {c : Directions K m d} (h : IsoRows a u) (hc : Regular a c) :
    IsoRows a (Geo.act a c ∘ u) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have he := ih (c := c ∘ Fin.castSucc) fun i => hc i.castSucc
    exact (he.reflect (hc _).1).reflect (hc _).2

lemma act_snoc (c : Directions K m d) (v w : Fin m → K) :
    act a (Fin.snoc c (v,w)) = mirror a w ∘ mirror a v ∘ act a c := by
  have h : (Fin.snoc c (v,w) : Directions K m (d+1)) ∘ Fin.castSucc = c :=
    funext fun i => by simp
  rw [act, Fin.snoc_last, h]

variable [NeZero (2 : K)]

lemma match_part (ha : ∀ i, a i ≠ 0) (hn : 2 * n < m) (h : IsoRows a u) (hy : IsoRows a y)
    (d : ℕ) (hd : d ≤ n) : ∃ c : Directions K m d, Regular a c ∧
      ∀ i : Fin n, i.val < d → act a c (u i) = y i := by
  induction d with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ d ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    let i : Fin n := ⟨d,hd⟩
    let s := {l : Fin n | l.val < d}
    let x := act a c ∘ u
    have hx : IsoRows a x := h.act hc
    let W := span K (y '' s)
    have hW : W = span K (x '' s) :=
      congrArg (span K) (show y '' s = x '' s from Set.image_congr (fun l hl => (he l hl).symm))
    have hl : W ≤ rowSpace y := Submodule.span_mono (Set.image_subset_range _ _)
    have hl' : W ≤ rowSpace x := hW.le.trans (Submodule.span_mono (Set.image_subset_range _ _))
    have hi : i ∉ s := Nat.lt_irrefl d
    have hi' : x i ∉ W := hW.symm ▸ hx.ind.notMem_span_image hi
    obtain ⟨v,w,hv,hw,hf,hg⟩ := match_pair ha hl (by rw [hy.rank]; exact hn)
      hi' (hy.ind.notMem_span_image hi) (row_mem _ i)
      (LinearMap.BilinForm.orthogonal_le hl' (hx.row_perp i))
      (LinearMap.BilinForm.orthogonal_le hl (hy.row_perp i)) (hx.ortho _ _) (hy.ortho _ _)
    refine ⟨Fin.snoc c (v,w), ?_, ?_⟩
    · intro j
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using And.intro hv hw
      | cast j => simpa only [Fin.snoc_castSucc] using hc j
    · intro j hj
      rw [act_snoc]
      by_cases hij : j = i
      · exact hij.symm ▸ hf
      have hj' : j.val < d := by
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun e => hij (Fin.ext e))
      simp only [Function.comp_apply, he j hj']
      exact hg _ (subset_span (Set.mem_image_of_mem _ (show j ∈ s from hj')))

theorem move_rows (ha : ∀ i, a i ≠ 0) (hn : 2 * n < m) (h : IsoRows a u) (hy : IsoRows a y) :
    ∃ c : Directions K m n, Regular a c ∧ act a c ∘ u = y := by
  obtain ⟨c,hc,he⟩ := match_part ha hn h hy n le_rfl
  exact ⟨c, hc, funext fun i => he i i.isLt⟩

end Nine.Geo

namespace Nine.Geo

open Five

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {m d : ℕ}

def product (a x y : Fin m → R) := ∑ i, a i * x i * y i

def rawMirror (a v x : Fin m → R) : Fin m → R :=
  product a v v • x - (2 * product a v x) • v

def rawAct (a : Fin m → R) : {d : ℕ} → Directions R m d → (Fin m → R) → (Fin m → R)
  | 0, _ => id
  | d+1, c => rawMirror a (c (Fin.last d)).2 ∘ rawMirror a (c (Fin.last d)).1 ∘
      rawAct a (c ∘ Fin.castSucc)

def factor (a : Fin m → R) : {d : ℕ} → Directions R m d → R
  | 0, _ => 1
  | d+1, c => product a (c (Fin.last d)).2 (c (Fin.last d)).2 *
    (product a (c (Fin.last d)).1 (c (Fin.last d)).1 * factor a (c ∘ Fin.castSucc))

def dirMap (f : R →+* S) (c : Directions R m d) : Directions S m d :=
  fun i => (f ∘ (c i).1, f ∘ (c i).2)

lemma map_rawMirror (f : R →+* S) (a v x : Fin m → R) :
    f ∘ rawMirror a v x = rawMirror (f ∘ a) (f ∘ v) (f ∘ x) := by
  funext i
  simp [rawMirror, product, map_ofNat]

lemma map_rawAct (f : R →+* S) (a : Fin m → R) (c : Directions R m d) (x : Fin m → R) :
    f ∘ rawAct a c x = rawAct (f ∘ a) (dirMap f c) (f ∘ x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [rawAct, rawAct, Function.comp_apply, Function.comp_apply, map_rawMirror,
      map_rawMirror, ih]
    rfl

lemma map_factor (f : R →+* S) (a : Fin m → R) (c : Directions R m d) :
    f (factor a c) = factor (f ∘ a) (dirMap f c) := by
  induction d with
  | zero => exact map_one f
  | succ d ih =>
    rw [factor, factor, map_mul, map_mul, ih]
    simp only [product, Function.comp_apply, map_sum, map_mul]
    rfl

variable {a : Fin m → K} {c : Directions K m d}

lemma factor_ne : factor a c ≠ 0 ↔ Regular a c := by
  induction d with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => one_ne_zero⟩
  | succ d ih =>
    rw [factor, mul_ne_zero_iff, mul_ne_zero_iff, ih]
    constructor
    · rintro ⟨h1,h2,h⟩ i
      cases i using Fin.lastCases with
      | last => exact ⟨h2,h1⟩
      | cast j => exact h j
    · exact fun h => ⟨(h _).2, (h _).1, fun j => h j.castSucc⟩

lemma rawMirror_eq {v : Fin m → K} (hv : B a v v ≠ 0) (x) :
    rawMirror a v x = B a v v • mirror a v x := by
  rw [mirror_eq, smul_sub, smul_smul, mul_div_cancel₀ _ hv]
  rfl

lemma rawAct_eq (hc : Regular a c) (x) :
    rawAct a c x = factor a c • act a c x := by
  induction d with
  | zero => exact (one_smul K _).symm
  | succ d ih =>
    rw [rawAct, act, factor]
    simp only [Function.comp_apply]
    rw [rawMirror_eq (hc _).2, rawMirror_eq (hc _).1, ih (c := c ∘ Fin.castSucc) (fun j => hc j.castSucc)]
    simp only [map_smul, smul_smul]
    rfl

lemma double_identity {v : Fin m → K} (hv : B a v v ≠ 0) (x : Fin m → K) :
    act a (fun _ : Fin d => (v,v)) x = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change mirror a v (mirror a v (act a (fun _ : Fin d => (v,v)) x)) = _
    rw [ih, mirror_mirror hv]

end Nine.Geo

namespace Nine.Geo

open Five MvPolynomial Module Submodule

abbrev Motion := Option (Fin 3 × Bool × Fin 9)

abbrev Grid := Fin 3 × Fin 9

variable {L E : Type} [Field L] [Field E] [Algebra L E]
    {a v : Fin 9 → L} {u : Fin 3 → Fin 9 → L}

noncomputable def center (v : Fin 9 → L) : Directions (MvPolynomial Motion L) 9 3 :=
  fun i => (fun j => C (v j) + X (some (i,false,j)), fun j => C (v j) + X (some (i,true,j)))

noncomputable def motion (a v : Fin 9 → L) (u : Fin 3 → Fin 9 → L)
    (i : Fin 3) : Fin 9 → MvPolynomial Motion L :=
  (1 + X none : MvPolynomial Motion L) • rawAct (C ∘ a) (center v) (C ∘ u i)

noncomputable def shifts (v : Fin 9 → L) (x : Motion → E) : Directions E 9 3 :=
  dirMap (aeval x : MvPolynomial Motion L →ₐ[L] E).toRingHom (center v)

lemma motion_eval (x : Motion → E) (i : Fin 3) :
    (fun j => aeval x (motion a v u i j)) =
      (1 + x none) • rawAct (algebraMap L E ∘ a) (shifts v x) (algebraMap L E ∘ u i) := by
  let f : MvPolynomial Motion L →+* E := (aeval x).toRingHom
  have h (z : Fin 9 → L) : f ∘ C ∘ z = algebraMap L E ∘ z :=
    funext fun j => aeval_C x (z j)
  unfold motion
  rw [← h a, ← h (u i)]
  unfold shifts
  change _ = (1 + x none) • rawAct _ (dirMap f (center v)) _
  rw [← map_rawAct]
  ext j
  simp [f]

lemma shifts_zero (v : Fin 9 → L) :
    shifts v (0 : Motion → L) = fun _ => (v,v) := by
  ext i <;> simp [shifts, dirMap, center]

lemma realize_motion (ha : ∀ i, a i ≠ 0) [NeZero (2 : E)] (hu : IsoRows a u) (v : Fin 9 → L)
    {y : Fin 3 → Fin 9 → E} (hy : IsoRows (algebraMap L E ∘ a) y) :
    ∃ x : Motion → E, (fun i j => aeval x (motion a v u i j)) = y := by
  let f := algebraMap L E
  obtain ⟨c,hc,he⟩ := move_rows (map_ne_diag f ha) (by decide) (hu.map f) hy
  let b := factor (f ∘ a) c
  have hb : b ≠ 0 := factor_ne.mpr hc
  let x : Motion → E
    | none => b⁻¹ - 1
    | some (i,false,j) => (c i).1 j - f (v j)
    | some (i,true,j) => (c i).2 j - f (v j)
  have e : shifts v x = c := by
    ext i <;> simp [shifts, dirMap, center, x, f]
  refine ⟨x,?_⟩
  funext i
  rw [motion_eval, e, rawAct_eq hc, smul_smul, show 1 + x none = b⁻¹ from by simp [x],
    inv_mul_cancel₀ hb, one_smul]
  exact congrFun he i

lemma generic_shifts {x : Motion → E} (hx : AlgebraicIndependent L x)
    (hv : B a v v ≠ 0) :
    Regular (algebraMap L E ∘ a) (shifts v x) ∧ 1 + x none ≠ 0 := by
  let P := factor (C ∘ a) (center v)
  have he {N : Type} [Field N] [Algebra L N] (y : Motion → N) :
      aeval y P = factor (algebraMap L N ∘ a) (shifts v y) := by
    let f : MvPolynomial Motion L →+* N := (aeval y).toRingHom
    have h : f ∘ C ∘ a = algebraMap L N ∘ a := funext fun j => aeval_C y (a j)
    exact (map_factor f (C ∘ a) (center v)).trans (by rw [h]; rfl)
  constructor
  · rw [← factor_ne, ← he]
    intro hz
    have h0 : aeval (0 : Motion → L) P = 0 := by
      rw [algebraicIndependent_iff.mp hx P hz, map_zero]
    rw [he, shifts_zero] at h0
    exact ((factor_ne (a := a) (c := fun _ : Fin 3 => (v,v))).mpr fun _ => ⟨hv,hv⟩) h0
  · intro hz
    have h0 : (1 + X none : MvPolynomial Motion L) = 0 :=
      algebraicIndependent_iff.mp hx _ (by simpa using hz)
    have hm := congrArg (aeval (0 : Motion → L)) h0
    simp at hm

end Nine.Geo

namespace Nine.Geo

open Five MvPolynomial Module Submodule

variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra L E]
  {a : Fin 9 → K} {b v : Fin 9 → L} {u : Fin 3 → Fin 9 → L}

def flat {M : Type} (x : Fin 3 → Fin 9 → M) : Grid → M := fun ij => x ij.1 ij.2

def GenericRows (a : Fin 9 → K) (u : Fin 3 → Fin 9 → L) : Prop :=
  ∀ P : MvPolynomial Grid K, aeval (flat u) P = 0 →
    ∀ (M : Type) [Field M] [Algebra K M] (w : Fin 3 → Fin 9 → M),
      IsoRows (algebraMap K M ∘ a) w → aeval (flat w) P = 0

lemma motion_generic [NeZero (2 : L)] (hb : ∀ i, b i ≠ 0)
    (hu : IsoRows b u) (v : Fin 9 → L) {x : Motion → E} (hx : AlgebraicIndependent L x) :
    GenericRows b (fun i j => aeval x (motion b v u i j)) := by
  intro P he M _ _ w hw
  have _ : NeZero (2 : M) := NeZero.nat_of_injective (n := 2) (algebraMap L M).injective
  obtain ⟨z,hz⟩ := realize_motion hb hu v hw
  rw [← hz]
  exact universal_eval hx (flat (motion b v u)) P he z

lemma scale_space {n m : ℕ} (w : Fin n → Fin m → L) {s : L} (hs : s ≠ 0) :
    rowSpace (fun i => s • w i) = rowSpace w := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact smul_mem _ _ (row_mem w i)
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change w i ∈ rowSpace (fun i => s • w i)
    simpa only [inv_smul_smul₀ hs] using
      (rowSpace (fun i => s • w i)).smul_mem s⁻¹ (row_mem _ i)

lemma motion_zero (hv : B b v v ≠ 0) (u : Fin 3 → Fin 9 → L) :
    rowSpace (fun i j => aeval (0 : Motion → L) (motion b v u i j)) = rowSpace u := by
  let c : Directions L 9 3 := fun _ => (v,v)
  have hc : Regular b c := fun _ => ⟨hv,hv⟩
  have h (i) : (fun j => aeval (0 : Motion → L) (motion b v u i j)) =
      factor b c • u i := by
    rw [motion_eval, shifts_zero]
    change (1 + (0 : L)) • rawAct b c (u i) = _
    rw [add_zero, one_smul, rawAct_eq hc, double_identity hv]
  exact (congrArg rowSpace (funext h)).trans (scale_space _ (factor_ne.mpr hc))

lemma motion_rows (hv : B b v v ≠ 0) (hu : IsoRows b u)
    {x : Motion → E} (hx : AlgebraicIndependent L x) :
    IsoRows (algebraMap L E ∘ b) (fun i j => aeval x (motion b v u i j)) := by
  obtain ⟨hc,hs⟩ := generic_shifts hx hv
  let w := act (algebraMap L E ∘ b) (shifts v x) ∘ (fun i => algebraMap L E ∘ u i)
  let s := (1 + x none) * factor (algebraMap L E ∘ b) (shifts v x)
  have hn : s ≠ 0 := mul_ne_zero hs (factor_ne.mpr hc)
  have hw : IsoRows (algebraMap L E ∘ b) w := (hu.map _).act hc
  have e (i) : (fun j => aeval x (motion b v u i j)) = s • w i := by
    rw [motion_eval, rawAct_eq hc, smul_smul]
    rfl
  rw [funext e]
  constructor
  · have he := congrArg (fun S : Submodule E (Fin 9 → E) => finrank E S) (scale_space w hn)
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      ((Fintype.card_fin _).trans (he.trans hw.rank).symm)
  · intro i j
    rw [B_smul_right, Five.symm, B_smul_right, hw.ortho]
    simp

set_option maxHeartbeats 650000 in
theorem move_test [CharZero K] (ha : ∀ i, a i ≠ 0)
    (A : OGr (algebraMap K L ∘ a) 3) (h : EvenIncidence A) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra L M) (_ : Algebra K M) (_ : IsScalarTower K L M)
      (w : Fin 3 → Fin 9 → M), IsoRows (algebraMap K M ∘ a) w ∧
        GenericRows (algebraMap K L ∘ a) w ∧ Passes a (rowSpace w) := by
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  obtain ⟨u,hu,e⟩ := space_rows A
  let b := algebraMap K L ∘ a
  have hb := map_ne_diag (algebraMap K L) ha
  let v : Fin 9 → L := Pi.single 0 1
  have hv : B b v v ≠ 0 := by simpa [B, b, v, Pi.single_apply, mul_ite] using hb 0
  have hg : Good a (fun i j => aeval (0 : Motion → L) (motion b v u i j)) := by
    unfold Good
    rw [motion_zero hv, e]
    exact ⟨A.dim,h⟩
  obtain ⟨M,_,_,_,_,x,hx,hg'⟩ := Good.params _ hg
  refine ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,_,
    ?_, motion_generic hb hu v hx, hg'.2⟩
  rw [show algebraMap K M ∘ a = algebraMap L M ∘ b from
    funext fun i => IsScalarTower.algebraMap_apply K L M _]
  exact motion_rows hv hu hx

end Nine.Geo

namespace Nine.Geo

open MvPolynomial
open scoped TensorProduct

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L]
  {a : Fin 9 → K}

lemma join_fields (K L E : Type) [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] :
    ∃ (N : Type) (_ : Field N) (_ : Algebra K N), Nonempty (L →ₐ[K] N) ∧ Nonempty (E →ₐ[K] N) := by
  let B := L ⊗[K] E
  obtain ⟨p,hp⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field p
  let g := Ideal.Quotient.mkₐ K p
  exact ⟨B ⧸ p, inferInstance, inferInstance,
    ⟨g.comp Algebra.TensorProduct.includeLeft⟩,⟨g.comp Algebra.TensorProduct.includeRight⟩⟩

lemma GenericRows.descent [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {w : Fin 3 → Fin 9 → M} (hg : GenericRows (algebraMap K L ∘ a) w) :
    GenericRows a w := by
  intro P hP E _ _ u hu
  let Q := MvPolynomial.map (algebraMap K L) P
  have hQ : aeval (flat w) Q = 0 := by rw [show Q = _ from rfl, aeval_map_algebraMap, hP]
  obtain ⟨N,_,_,⟨f⟩,⟨g⟩⟩ := join_fields K L E
  let _ : Algebra L N := f.toAlgebra
  have _ : IsScalarTower K L N :=
    IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  have e : g.toRingHom ∘ algebraMap K E ∘ a = algebraMap L N ∘ algebraMap K L ∘ a :=
    funext fun i => (g.commutes (a i)).trans (f.commutes _).symm
  have h := hu.map g.toRingHom
  rw [e] at h
  have he := hg Q hQ N _ h
  rw [show Q = _ from rfl, aeval_map_algebraMap] at he
  apply g.injective
  change g (aeval (flat u) P) = g 0
  rw [map_zero, comp_aeval_apply]
  exact he

theorem incidence_iff_generic [CharZero K] (ha : ∀ i, a i ≠ 0) :
    IncidenceObstruction a ↔
    ∃ (N : Type) (_ : Field N) (_ : Algebra K N) (w : Fin 3 → Fin 9 → N),
      IsoRows (algebraMap K N ∘ a) w ∧ GenericRows a w ∧ Passes a (rowSpace w) := by
  constructor
  · rintro ⟨L,_,_,A,h⟩
    obtain ⟨N,_,_,_,_,w,hw,hg,hp⟩ := move_test ha A h
    exact ⟨N,inferInstance,inferInstance,w,hw,hg.descent,hp⟩
  · rintro ⟨N,_,_,w,hw,_,hp⟩
    exact ⟨N,inferInstance,inferInstance,hw.space,hp⟩

end Nine.Geo

namespace Nine.Geo

open Module Polynomial

variable {K : Type} [Field K]

lemma odd_irreducible (p : K[X]) (h : Odd p.natDegree) :
    ∃ q : K[X], Irreducible q ∧ Odd q.natDegree ∧ q ∣ p := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at h
  | unit u hu =>
    rw [natDegree_eq_zero_of_isUnit hu] at h
    simp at h
  | mul p q hp hq ih =>
    rw [natDegree_mul hq.ne_zero hp] at h
    by_cases ho : Odd q.natDegree
    · exact ⟨q,hq,ho,dvd_mul_right _ _⟩
    have hp' : Odd p.natDegree := by
      rw [Nat.odd_iff] at ho h ⊢
      omega
    obtain ⟨l,hl,hl',hd⟩ := ih hp'
    exact ⟨l,hl,hl',dvd_mul_of_dvd_right hd _⟩

lemma odd_root {p : K[X]} (h : Odd p.natDegree) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : FiniteDimensional K F) (z : F),
      Odd (finrank K F) ∧ aeval z p = 0 := by
  obtain ⟨q,hq,hqo,hqp⟩ := odd_irreducible p h
  have _ : Fact (Irreducible q) := ⟨hq⟩
  let b := AdjoinRoot.powerBasis hq.ne_zero
  have _ := b.finite
  refine ⟨AdjoinRoot q, inferInstance, inferInstance, inferInstance, AdjoinRoot.root q, ?_, ?_⟩
  · rw [b.finrank, AdjoinRoot.powerBasis_dim]
    exact hqo
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hqp

theorem odd_change (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M] (h : Odd (finrank K M)) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (_ : Algebra K F) (_ : IsScalarTower K L F)
      (_ : FiniteDimensional L F), Odd (finrank L F) ∧ Nonempty (M →ₐ[K] F) := by
  let b := Field.powerBasisOfFiniteOfSeparable K M
  have ho : Odd ((minpoly K b.gen).map (algebraMap K L)).natDegree := by
    rw [natDegree_map, b.natDegree_minpoly, ← b.finrank]
    exact h
  obtain ⟨F,_,_,_,z,hz,he⟩ := odd_root ho
  let _ : Algebra K F := Algebra.compHom F (algebraMap K L)
  have _ : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq' rfl
  rw [aeval_map_algebraMap] at he
  exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hz,⟨b.lift z he⟩⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule

variable {K L M : Type} [Field K] [Field L] [Field M] {m : ℕ}

lemma scalarSpace_mono (f : L →+* M) {V W : Submodule L (Fin m → L)} (h : V ≤ W) :
    scalarSpace V f ≤ scalarSpace W f :=
  Submodule.span_mono (Set.image_mono h)

lemma scalarSpace_meet (f : L →+* M) (A U : Submodule L (Fin m → L)) :
    finrank L (A ⊓ U : Submodule L _) ≤
      finrank M (scalarSpace A f ⊓ scalarSpace U f : Submodule M _) := by
  rw [← scalarSpace_dim f]
  exact finrank_mono (le_inf (scalarSpace_mono _ inf_le_left) (scalarSpace_mono _ inf_le_right))

variable [Algebra K L] [Algebra K M]

lemma field_map (f : L →ₐ[K] M) {T : IntermediateField K L} {U : Submodule L (Fin m → L)}
    (h : DefinedOver U T) : DefinedOver (scalarSpace U f.toRingHom) (T.map f) := by
  obtain ⟨p,u,hp,e⟩ := chart U rfl
  rw [← e] at h ⊢
  rw [rowSpace_map, (hp.map _).defined]
  intro i j
  exact (T.map_mem_map f).mpr ((hp.defined T).mp h i j)

lemma extend_small (f : L →ₐ[K] M) {a : Fin 9 → K} {U : OGr (algebraMap K L ∘ a) 3}
    (hu : SmallSpace K U) :
    ∃ V : OGr (algebraMap K M ∘ a) 3, SmallSpace K V ∧ V.carrier = scalarSpace U.carrier f.toRingHom := by
  obtain ⟨T,ht,h⟩ := hu
  obtain ⟨u,hi,e⟩ := space_rows U
  have he := hi.map f.toRingHom
  rw [show f.toRingHom ∘ algebraMap K L ∘ a = algebraMap K M ∘ a from
    funext fun i => f.commutes _] at he
  have eq : he.space.carrier = scalarSpace U.carrier f.toRingHom := by
    rw [← e, rowSpace_map]
    rfl
  refine ⟨he.space,⟨T.map f, (T.equivMap f).trdeg_eq.ge.trans ht, ?_⟩,eq⟩
  rw [eq]
  exact field_map f h

set_option maxHeartbeats 600000 in
theorem Passes.descent [CharZero K] (f : L →ₐ[K] M) {A : Submodule L (Fin 9 → L)}
    {a : Fin 9 → K} (h : Passes a (scalarSpace A f.toRingHom)) : Passes a A := by
  intro E _ _ _ _ _ U hu hm
  by_contra hn
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  let _ : Algebra L M := f.toAlgebra
  obtain ⟨F,_,_,_,_,_,ho,⟨g⟩⟩ := odd_change M E (Nat.not_even_iff_odd.mp hn)
  let _ : Algebra K F := Algebra.compHom F (algebraMap K L)
  have _ : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K M F := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply K L F, IsScalarTower.algebraMap_apply L M F]
    exact congrArg (algebraMap M F) (f.commutes z)
  obtain ⟨V,hv,he⟩ := extend_small (g.restrictScalars K) hu
  apply Nat.not_even_iff_odd.mpr ho
  apply h F V hv
  have hle := hm.trans (scalarSpace_meet g.toRingHom _ _)
  rw [scalarSpace_comp] at hle
  rw [scalarSpace_comp, he, show (algebraMap M F).comp f.toRingHom =
    g.toRingHom.comp (algebraMap L E) from RingHom.ext fun z =>
      (IsScalarTower.algebraMap_apply L M F z).symm.trans (g.commutes z).symm]
  exact hle

end Nine.Geo

namespace Nine.Geo

open IntermediateField MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L M ι : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

abbrev coords (K : Type) [Field K] [Algebra K L] (x : ι → L) := adjoin K (Set.range x)

def coord (K : Type) [Field K] [Algebra K L] (x : ι → L) (i : ι) : coords K x :=
  ⟨x i, subset_adjoin _ _ (Set.mem_range_self _)⟩

theorem coords_embed {x : ι → L} {y : ι → M}
    (h : ∀ P : MvPolynomial ι K, aeval x P = 0 ↔ aeval y P = 0) :
    ∃ f : coords K x →ₐ[K] M, ∀ i, f (coord K x i) = y i := by
  let A := Algebra.adjoin K (Set.range x)
  have hr : ∀ p : MvPolynomial ι K, aeval x p ∈ A := by
    intro p
    unfold A
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  let f : MvPolynomial ι K →ₐ[K] A := (aeval x).codRestrict A hr
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    unfold A at hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨p,hp⟩ := hz
    exact ⟨p,Subtype.ext hp⟩
  let g : MvPolynomial ι K →ₐ[K] M := aeval y
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom :=
    fun p hp => (h p).mp (congrArg Subtype.val (show f p = 0 from hp))
  let l := f.liftOfSurjective hs g hk
  have hl (p) : l (f p) = g p := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hi : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨p,rfl⟩ := hs z
    rw [hl] at hz
    exact Subtype.ext ((h p).mpr hz)
  refine ⟨IsFractionRing.liftAlgHom hi, fun i => ?_⟩
  have he : coord K x i = algebraMap A (coords K x) (f (X i)) :=
    Subtype.ext (aeval_X x i).symm
  rw [he, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (hl _).trans (aeval_X y i)

end Nine.Geo

namespace Nine.Geo

open Five Module MvPolynomial

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L]
    {a : Fin 9 → K} {u : Fin 3 → Fin 9 → L}

abbrev frameField (K : Type) [Field K] [Algebra K L] (u : Fin 3 → Fin 9 → L) :=
  coords K (flat u)

def own (K : Type) [Field K] [Algebra K L] (u : Fin 3 → Fin 9 → L) :
    Fin 3 → Fin 9 → frameField K u := fun i j => coord K (flat u) (i,j)

lemma IsoRows.own (h : IsoRows (algebraMap K L ∘ a) u) :
    IsoRows (algebraMap K (frameField K u) ∘ a) (Geo.own K u) := by
  let T := frameField K u
  let f := algebraMap T L
  constructor
  · have he := scalarSpace_dim f (rowSpace (Geo.own K u))
    rw [rowSpace_map] at he
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    exact (Fintype.card_fin _).trans (h.rank.symm.trans he)
  · intro i j
    apply f.injective
    rw [map_zero]
    simp only [B, Function.comp_apply, map_sum, map_mul]
    exact h.ortho i j

lemma GenericRows.own (h : GenericRows a u) : GenericRows a (Geo.own K u) := by
  intro P hp
  have he := congrArg (frameField K u).val hp
  rw [map_zero, comp_aeval_apply] at he
  exact h P he

lemma generic_embed [Algebra K M] {v : Fin 3 → Fin 9 → M}
    (hu : IsoRows (algebraMap K L ∘ a) u) (gu : GenericRows a u)
    (hv : IsoRows (algebraMap K M ∘ a) v) (gv : GenericRows a v) :
    ∃ f : frameField K u →ₐ[K] M,
      scalarSpace (rowSpace (own K u)) f.toRingHom = rowSpace v := by
  have h (P : MvPolynomial Grid K) : aeval (flat u) P = 0 ↔ aeval (flat v) P = 0 :=
    ⟨fun e => gu P e M v hv, fun e => gv P e L u hu⟩
  obtain ⟨f,hf⟩ := coords_embed h
  refine ⟨f, ?_⟩
  rw [rowSpace_map, show (fun i => f.toRingHom ∘ own K u i) = v from
    funext fun i => funext fun j => hf (i,j)]

theorem generic_passes [CharZero K] (ha : ∀ i, a i ≠ 0) (h : IncidenceObstruction a)
    (hu : IsoRows (algebraMap K L ∘ a) u) (gu : GenericRows a u) :
    Passes a (rowSpace (own K u)) := by
  obtain ⟨E,_,_,v,hv,gv,hp⟩ := (incidence_iff_generic ha).mp h
  obtain ⟨f,hf⟩ := generic_embed hu gu hv gv
  exact Passes.descent f (by rw [hf]; exact hp)

theorem generic_criterion [CharZero K] (ha : ∀ i, a i ≠ 0)
    (hu : IsoRows (algebraMap K L ∘ a) u) (gu : GenericRows a u) :
    IncidenceObstruction a ↔ Passes a (rowSpace (own K u)) :=
  ⟨fun h => generic_passes ha h hu gu, fun h =>
    ⟨frameField K u, inferInstance, inferInstance, hu.own.space, h⟩⟩

end Nine.Geo

namespace Nine.Geo

open Cardinal IntermediateField MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L M E ι τ : Type} [Field K] [Field L] [Field M] [Field E] [Algebra K L]

noncomputable abbrev dim (K : Type) [Field K] [Algebra K L] (x : ι → L) := Algebra.trdeg K (coords K x)

lemma dim_le {T : IntermediateField K L} {x : ι → L} (hx : ∀ i, x i ∈ T) :
    dim K x ≤ Algebra.trdeg K T := by
  let j := inclusion (show coords K x ≤ T from adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx))
  exact trdeg_le_of_injective j j.injective

lemma independent_le_dim {x : ι → L} (f : τ → ι) (h : AlgebraicIndependent K (x ∘ f)) :
    #τ ≤ dim K x := by
  have hi := AlgebraicIndependent.of_comp (x := coord K x ∘ f) (coords K x).val h
  exact hi.cardinalMk_le_trdeg

theorem dim_subtuple (K : Type) [Field K] [Algebra K L] (x : ι → L) :
    ∃ (J : Type) (f : J → ι), AlgebraicIndependent K (x ∘ f) ∧ #J = dim K x := by
  let A := Algebra.adjoin K (Set.range x)
  have he := trdeg_add_eq K A (A := coords K x)
  rw [trdeg_eq_zero (R := ↥A), add_zero] at he
  let s := (Subtype.val : A → L) ⁻¹' Set.range x
  have ht : Algebra.adjoin K s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have _ : Algebra.IsIntegral (Algebra.adjoin K s) A := by
    apply Algebra.isIntegral_of_surjective
    intro z
    exact ⟨⟨z, by rw [ht]; trivial⟩,rfl⟩
  obtain ⟨t,hsub,hb⟩ := exists_isTranscendenceBasis_subset (R := K) s
  have hy (j : t) : ∃ i, x i = j.val.val := hsub j.property
  choose f hf using hy
  refine ⟨t,f,?_,hb.cardinalMk_eq_trdeg.trans he⟩
  rw [show x ∘ f = A.val ∘ (Subtype.val : t → A) from funext hf]
  exact hb.1.map' Subtype.val_injective

lemma dim_card (K : Type) [Field K] [Algebra K L] (x : ι → L) : dim K x ≤ #ι := by
  obtain ⟨J,f,h,hf⟩ := dim_subtuple K x
  rw [← hf]
  exact mk_le_of_injective (Function.Injective.of_comp h.injective)

lemma dim_base [Algebra K M] [Algebra L M] [IsScalarTower K L M] (x : ι → M) :
    dim L x ≤ dim K x := by
  obtain ⟨J,f,h,hf⟩ := dim_subtuple L x
  rw [← hf]
  exact independent_le_dim f (h.restrictScalars (algebraMap K L).injective)

lemma dim_specialize [Algebra K M] {x : ι → L} {y : ι → M}
    (h : ∀ P : MvPolynomial ι K, aeval x P = 0 → aeval y P = 0) : dim K y ≤ dim K x := by
  obtain ⟨J,f,hi,hf⟩ := dim_subtuple K y
  rw [← hf]
  apply independent_le_dim f
  apply algebraicIndependent_iff.mpr
  intro P he
  rw [← eval_rename] at he
  exact algebraicIndependent_iff.mp hi _ (by rw [← eval_rename]; exact h _ he)

lemma dim_map [Algebra K M] (g : L →ₐ[K] M) (x : ι → L) : dim K (g ∘ x) = dim K x := by
  have he (P : MvPolynomial ι K) : aeval (g ∘ x) P = 0 ↔ aeval x P = 0 := by
    rw [show g ∘ x = fun i => g (x i) from rfl, ← comp_aeval_apply]
    exact map_eq_zero_iff _ g.injective
  exact le_antisymm (dim_specialize fun p => (he p).mpr) (dim_specialize fun p => (he p).mp)

end Nine.Geo

namespace Nine.Geo

open Five Submodule Module

abbrev Three (L : Type) := Fin 3 → L

variable {L E : Type} [Field L] [Field E]

def standard (F : Type) [Field F] : Fin 9 → F :=
  Fin.append (fun _ : Fin 3 => 1) (Fin.append (fun _ : Fin 3 => -1) (fun _ : Fin 3 => 1))

lemma standard_ne (F : Type) [Field F] (i) : standard F i ≠ 0 := by
  change Fin (3 + (3 + 3)) at i
  cases i using Fin.addCases with
  | left => simp [standard]
  | right j => fin_cases j <;> simp [standard, Fin.append, Fin.addCases]

lemma standard_map (f : L →+* E) : f ∘ standard L = standard E := by
  funext i
  change Fin (3 + (3 + 3)) at i
  cases i using Fin.addCases with
  | left => simp [standard]
  | right j => fin_cases j <;> simp [standard, Fin.append, Fin.addCases]

def triple (x y z : Three E) : Fin 9 → E := Fin.append (x + y) (Fin.append (x-y) z)

def pair3 (x y : Three E) : E := ∑ i, x i * y i

lemma pair3_symm (x y : Three E) : pair3 x y = pair3 y x := by simp [pair3,mul_comm]

lemma triple_pair (x y z x' y' z' : Three E) :
    B (standard E) (triple x y z) (triple x' y' z') =
    2 * (pair3 x y' + pair3 x' y) + pair3 z z' := by
  change (∑ i : Fin (3 + (3 + 3)), _ ) = _
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [standard, triple, Fin.append_left, Fin.append_right, Pi.add_apply, Pi.sub_apply,
    pair3, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def fst3 (z : Fin 9 → E) : Three E := fun j => z (Fin.castAdd 6 j)

def snd3 (z : Fin 9 → E) : Three E := fun j => z (Fin.natAdd 3 (Fin.castAdd 3 j))

def thd3 (z : Fin 9 → E) : Three E := fun j => z (Fin.natAdd 3 (Fin.natAdd 3 j))

lemma fst3_triple (x y z : Three E) (j) : fst3 (triple x y z) j = x j + y j :=
  Fin.append_left _ _ _

lemma snd3_triple (x y z : Three E) (j) : snd3 (triple x y z) j = x j - y j := by
  change triple x y z (Fin.natAdd 3 (Fin.castAdd 3 j)) = _
  rw [triple,Fin.append_right,Fin.append_left]
  rfl

lemma thd3_triple (x y z : Three E) (j) : thd3 (triple x y z) j = z j := by
  rw [thd3, triple,Fin.append_right,Fin.append_right]

lemma triple_independent [NeZero (2 : E)] {x : Fin 3 → Three E}
    (h : LinearIndependent E x) (y z : Fin 3 → Three E) :
    LinearIndependent E (fun i => triple (x i) (y i) (z i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp h
  funext j
  have h1 := congrArg (fun t => fst3 t j) hc
  have h2 := congrArg (fun t => snd3 t j) hc
  have h3 := congrArg₂ (· + ·) h1 h2
  simp only [fst3, snd3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_add, ← Finset.sum_add_distrib] at h3
  apply mul_left_cancel₀ (NeZero.ne (2 : E))
  rw [Pi.zero_apply, mul_zero, ← h3, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change 2 * (c i * x i j) = c i * fst3 (triple _ _ _) j + c i * snd3 (triple _ _ _) j
  rw [fst3_triple, snd3_triple]
  ring

end Nine.Geo

namespace Nine.Geo

open Five Matrix MvPolynomial

abbrev NineParams := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Fin 3

variable {L E : Type} [Field L] [Field E]

def leading {R : Type} (t : NineParams → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of (fun i j => t (.inl (i,j)))

def trailing {R : Type} (t : NineParams → R) (i j : Fin 3) : R :=
  t (.inr (.inl (i,j)))

def alternating (t : NineParams → E) : Fin 3 → Three E :=
  let k : Three E := fun i => t (.inr (.inr i))
  ![![0,k 0,k 1], ![-k 0,0,k 2], ![-k 1,-k 2,0]]

lemma alternating_skew (t : NineParams → E) (i j : Fin 3) :
    alternating t j i = - alternating t i j := by
  fin_cases i <;> fin_cases j <;> simp [alternating]

lemma leading_eval [Algebra L E] (t : NineParams → E) :
    aeval t (leading (X : NineParams → MvPolynomial NineParams L)).det = (leading t).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  exact aeval_X _ _

lemma leading_ne [Algebra L E] {t : NineParams → E}
    (ht : AlgebraicIndependent L t) : (leading t).det ≠ 0 := by
  intro he
  rw [← leading_eval (L := L)] at he
  have h := algebraicIndependent_iff.mp ht _ he
  let s : NineParams → L := Sum.elim (fun p => if p.1 = p.2 then 1 else 0) (fun _ => 0)
  have hs : leading s = 1 := by ext i j; exact Matrix.one_apply.symm
  have hc := congrArg (aeval s) h
  rw [leading_eval, hs, det_one, map_zero] at hc
  exact one_ne_zero hc

lemma make_frame [CharZero E] {t : NineParams → E} (h : (leading t).det ≠ 0) :
    ∃ y : Fin 3 → Three E,
      (∀ i j, pair3 (leading t i) (y j) = alternating t i j - pair3 (trailing t i) (trailing t j)/4) ∧
      IsoRows (standard E) (fun i => triple (leading t i) (y i) (trailing t i)) := by
  have hu := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (leading t)).mpr (isUnit_iff_ne_zero.mpr h))
  choose y hy using fun j => hu (fun i =>
    alternating t i j - pair3 (trailing t i) (trailing t j)/4)
  have he (i j : Fin 3) : pair3 (leading t i) (y j) =
      alternating t i j - pair3 (trailing t i) (trailing t j)/4 := congrFun (hy j) i
  refine ⟨y, he, triple_independent (Matrix.linearIndependent_rows_of_det_ne_zero h) _ _,?_⟩
  intro i j
  rw [triple_pair, he, he, alternating_skew t i j, pair3_symm (trailing t j)]
  ring

end Nine.Geo

namespace Nine.Geo

open IntermediateField Cardinal

variable {L E : Type} [Field L] [Field E] [Algebra L E] [CharZero E]

lemma recover_triple (T : IntermediateField L E) {x y z : Three E}
    (h : ∀ j, triple x y z j ∈ T) : (∀ j, x j ∈ T) ∧ (∀ j, y j ∈ T) ∧ (∀ j, z j ∈ T) := by
  have h₁ (j) : x j + y j ∈ T := fst3_triple x y z j ▸ (show fst3 (triple x y z) j ∈ T from h _)
  have h₂ (j) : x j - y j ∈ T := snd3_triple x y z j ▸ (show snd3 (triple x y z) j ∈ T from h _)
  have ht : (2 : E) ∈ T := by simp
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · convert T.div_mem (T.add_mem (h₁ j) (h₂ j)) ht using 1
    ring
  · convert T.div_mem (T.sub_mem (h₁ j) (h₂ j)) ht using 1
    ring
  · exact thd3_triple x y z j ▸ (show thd3 (triple x y z) j ∈ T from h _)

lemma recover_frame (T : IntermediateField L E) {t : NineParams → E} {y : Fin 3 → Three E}
    (he : ∀ i j, pair3 (leading t i) (y j) = alternating t i j - pair3 (trailing t i) (trailing t j)/4)
    (hm : ∀ i j, triple (leading t i) (y i) (trailing t i) j ∈ T) :
    ∀ i, t i ∈ T := by
  have h := fun i => recover_triple T (hm i)
  have ha (i j) : alternating t i j ∈ T := by
    rw [← sub_add_cancel (alternating t i j) (pair3 (trailing t i) (trailing t j)/4), ← he]
    exact T.add_mem (T.sum_mem fun k _ => T.mul_mem ((h i).1 k) ((h j).2.1 k))
      (T.div_mem (T.sum_mem fun k _ => T.mul_mem ((h i).2.2 k) ((h j).2.2 k))
        (by simp))
  rintro (⟨i,j⟩ | ⟨i,j⟩ | k)
  · exact (h i).1 j
  · exact (h i).2.2 j
  · fin_cases k
    · exact ha 0 1
    · exact ha 0 2
    · exact ha 1 2

theorem split_frame {t : NineParams → E} (ht : AlgebraicIndependent L t) :
    ∃ u, IsoRows (standard E) u ∧ 21 ≤ dim L (flat u) := by
  obtain ⟨y,hy,h⟩ := make_frame (leading_ne ht)
  let w := fun i => triple (leading t i) (y i) (trailing t i)
  refine ⟨w,h,?_⟩
  have hl : #NineParams ≤ dim L t := independent_le_dim id ht
  have he : #NineParams = 21 := by norm_num [Cardinal.mk_fintype, NineParams]
  rw [← he]
  exact hl.trans (dim_le (recover_frame (coords L (flat w)) hy
    fun i j => (coord L (flat w) (i,j)).property))

end Nine.Geo

namespace Nine.Geo

open Five MvPolynomial IntermediateField

variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra L E]

lemma variables_over (L ι : Type) [Field L] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra L E) (t : ι → E), AlgebraicIndependent L t := by
  let R := MvPolynomial ι L
  let E := FractionRing R
  let f := IsScalarTower.toAlgHom L R E
  exact ⟨E,inferInstance,inferInstance,_,
    (algebraicIndependent_X ι L).map' (f := f) (IsFractionRing.injective R E)⟩

lemma rescale_ind {c : Fin 9 → E} {v : Fin 3 → Fin 9 → E}
    (hc : ∀ i, c i ≠ 0) (h : LinearIndependent E v) :
    LinearIndependent E (fun i j => c j * v i j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp h
  funext j
  apply mul_left_cancel₀ (hc j)
  have he := congrFun ha j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Pi.zero_apply,mul_zero,← he, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma rescale_frame {c a : Fin 9 → L} {v : Fin 3 → Fin 9 → E}
    (hc : ∀ i, c i ≠ 0) (he : ∀ i, a i * c i ^ 2 = standard L i)
    (h : IsoRows (standard E) v) :
    ∃ u, IsoRows (algebraMap L E ∘ a) u ∧ dim L (flat v) ≤ dim L (flat u) := by
  let g := algebraMap L E
  let u (i j) := g (c j) * v i j
  have hn (j) : g (c j) ≠ 0 := (map_ne_zero_iff _ g.injective).mpr (hc j)
  refine ⟨u, ⟨rescale_ind hn h.ind,?_⟩,?_⟩
  · intro i j
    rw [← h.ortho i j, ← standard_map g]
    apply Finset.sum_congr rfl
    intro k _
    change g (a k) * (g (c k) * v i k) * (g (c k) * v j k) = g (standard L k) * v i k * v j k
    rw [← he, map_mul, map_pow]
    ring
  · let T := coords L (flat u)
    apply dim_le (T := T)
    rintro ⟨i,j⟩
    change v i j ∈ T
    exact (mul_div_cancel_left₀ (v i j) (hn j)) ▸
      T.div_mem (show g (c j) * v i j ∈ T from (coord L (flat u) (i,j)).property)
        (T.algebraMap_mem (c j))

lemma standard_scalars [IsAlgClosed L] {a : Fin 9 → L} (ha : ∀ i, a i ≠ 0) :
    ∃ c : Fin 9 → L, (∀ i, c i ≠ 0) ∧ ∀ i, a i * c i ^ 2 = standard L i := by
  choose c hc using fun i => IsAlgClosed.exists_pow_nat_eq (standard L i / a i)
    (show 0 < 2 by decide)
  have he (i) : a i * c i ^ 2 = standard L i := by rw [hc, mul_div_cancel₀ _ (ha i)]
  refine ⟨c,fun i h => standard_ne L i ?_, he⟩
  rw [← he, h]
  simp

lemma large_frame [CharZero K] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (w : Fin 3 → Fin 9 → M),
      IsoRows (algebraMap K M ∘ a) w ∧ 21 ≤ dim K (flat w) := by
  let B := AlgebraicClosure K
  obtain ⟨c,hc,he⟩ := standard_scalars (map_ne_diag (algebraMap K B) ha)
  obtain ⟨M,_,_,t,ht⟩ := variables_over B NineParams
  let _ : Algebra K M := Algebra.compHom M (algebraMap K B)
  have _ : IsScalarTower K B M := IsScalarTower.of_algebraMap_eq' rfl
  have _ := charZero_of_injective_ringHom (algebraMap K M).injective
  obtain ⟨v,hv,hl⟩ := split_frame ht
  obtain ⟨w,hw,hd⟩ := rescale_frame hc he hv
  exact ⟨M,inferInstance,inferInstance,w,hw,hl.trans (hd.trans (dim_base _))⟩

end Nine.Geo

namespace Nine.Geo

open Five MvPolynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] {a : Fin 9 → K}

theorem GenericRows.lower (ha : ∀ i, a i ≠ 0) {u : Fin 3 → Fin 9 → L}
    (h : GenericRows a u) : 21 ≤ dim K (flat u) := by
  obtain ⟨M,_,_,w,hw,hd⟩ := large_frame ha
  exact hd.trans (dim_specialize fun P hp => h P hp M w hw)

theorem generic_exists (ha : ∀ i, a i ≠ 0) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (w : Fin 3 → Fin 9 → M),
      IsoRows (algebraMap K M ∘ a) w ∧ GenericRows a w := by
  obtain ⟨B,_,_,u,hu,_⟩ := large_frame ha
  have _ := charZero_of_injective_ringHom (algebraMap K B).injective
  let b := algebraMap K B ∘ a
  let v : Fin 9 → B := Pi.single 0 1
  have hb := map_ne_diag (algebraMap K B) ha
  have hv : Five.B b v v ≠ 0 := by simpa [Five.B, b, v, Pi.single_apply, mul_ite] using hb 0
  obtain ⟨M,_,_,x,hx⟩ := variables_over B Motion
  let _ : Algebra K M := Algebra.compHom M (algebraMap K B)
  have _ : IsScalarTower K B M := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨M,inferInstance,inferInstance,_,motion_rows hv hu hx,(motion_generic hb hu v hx).descent⟩

end Nine.Geo

namespace Nine.Geo

open IntermediateField Cardinal Submodule Module Five

variable {K L ι τ : Type} [Field K] [Field L] [Algebra K L] {m n : ℕ}

lemma dim_tower (T : IntermediateField K L) (x : ι → L) :
    dim K x ≤ Algebra.trdeg K T + dim T x := by
  let D := coords T x
  have _ : FaithfulSMul T D := (faithfulSMul_iff_algebraMap_injective T D).mpr
    (algebraMap T D).injective
  refine (dim_le (T := D.restrictScalars K) fun i => (coord T x i).property).trans ?_
  change Algebra.trdeg K D ≤ _
  rw [← trdeg_add_eq K T]

lemma dim_via (T : IntermediateField K L) (y : τ → L) {x : ι → L}
    (h : ∀ i, x i ∈ coords T y) : dim K x ≤ Algebra.trdeg K T + dim T y :=
  (dim_tower T x).trans (add_le_add le_rfl (dim_le h))

lemma defined_subspace (T : IntermediateField K L) {U : Submodule L (Fin m → L)}
    (hd : DefinedOver U T) :
    ∃ V : Submodule T (Fin m → T), scalarSpace V (algebraMap T L) = U := by
  obtain ⟨p,u,hp,hu⟩ := chart U rfl
  rw [← hu] at hd ⊢
  let v (i j) : T := ⟨u i j, (hp.defined T).mp hd i j⟩
  exact ⟨rowSpace v, rowSpace_map _ _⟩

lemma defined_larger (T : IntermediateField K L) {U : Submodule L (Fin m → L)}
    (hd : DefinedOver U T) (S : IntermediateField T L) : DefinedOver U (S.restrictScalars K) := by
  apply hd.trans
  apply Submodule.span_mono
  exact fun x hx => ⟨hx.1, fun i => S.algebraMap_mem (⟨x i,hx.2 i⟩ : T)⟩

lemma comb_mem_field (T : IntermediateField K L) {u : Fin n → Fin m → L} {x : Fin n → L}
    (hu : ∀ i j, u i j ∈ T) (hx : ∀ j, x j ∈ T) (k : Fin m) : comb u x k ∈ T :=
  T.sum_mem fun i _ => T.mul_mem (hx i) (hu i k)

lemma pivot_mem (T : IntermediateField K L) {u : Fin n → Fin m → L} {p : Fin n → Fin m}
    (hp : UnitRows p u) (hd : DefinedOver (rowSpace u) T) {x : Fin m → L}
    (hx : x ∈ rowSpace u) (hc : ∀ j, x (p j) ∈ T) (k : Fin m) : x k ∈ T := by
  have hm := comb_mem_field T ((hp.defined T).mp hd) (x := x ∘ p) hc k
  rwa [hp.reconstruct hx] at hm

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five MvPolynomial

variable {K L : Type} [Field K] [Field L] {a : Fin 9 → K} {n : ℕ}

lemma scalar_perp (f : K →+* L) (ha : ∀ i, a i ≠ 0) (U : Submodule K (Fin 9 → K)) :
    scalarSpace (perp a U) f = perp (f ∘ a) (scalarSpace U f) := by
  apply eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hl : scalarSpace U f ≤ (OGr.pair (f ∘ a) (f ∘ x)).ker := by
      apply span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      apply LinearMap.mem_ker.mpr
      change B (f ∘ a) (f ∘ x) (f ∘ y) = 0
      rw [map_B, Five.symm, perp_apply hy hx, map_zero]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun z hz =>
      (Five.symm (f ∘ a) z (f ∘ x)).trans (LinearMap.mem_ker.mp (hl hz))
  · rw [perp_rank (map_ne_diag f ha), scalarSpace_dim, scalarSpace_dim, perp_rank ha]

variable [Algebra K L]

lemma row_relation {u : Fin (n+1) → Fin 9 → K} {p : Fin (n+1) → Fin 9}
    (hp : UnitRows p u) {z : Fin 9 → K} (hz : z ∈ rowSpace u)
    (hne : B a z z ≠ 0) {x : Fin 9 → L}
    (hx : x ∈ rowSpace (fun i => algebraMap K L ∘ u i))
    (he : B (algebraMap K L ∘ a) x x = 0) : dim K x ≤ n := by
  let v := fun i => algebraMap K L ∘ u i
  let c := x ∘ p
  have hec : comb v c = x := (hp.map _).reconstruct hx
  have hm : ∀ j, x j ∈ coords K c := by
    intro j
    have h := comb_mem_field (coords K c) (u := v) (x := c)
      (fun i l => (coords K c).algebraMap_mem _) (fun i => (coord K c i).property) j
    rwa [hec] at h
  apply (dim_le hm).trans
  apply trdeg_of_relation (Fintype.card_fin _)
  intro hi
  let Y (j) : MvPolynomial (Fin (n+1)) K := ∑ i, X i * C (u i j)
  let P : MvPolynomial (Fin (n+1)) K := ∑ j, C (a j) * Y j * Y j
  have hy (j) : aeval c (Y j) = x j := by
    simp only [Y, map_sum, map_mul, aeval_X, aeval_C]
    exact congrFun hec j
  have hP : aeval c P = 0 := by
    simp only [P, map_sum, map_mul, aeval_C, hy]
    exact he
  have h0 := algebraicIndependent_iff.mp hi P hP
  have hy' (j) : aeval (z ∘ p) (Y j) = z j := by
    simp only [Y, map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self_apply]
    exact congrFun (hp.reconstruct hz) j
  apply hne
  have h := congrArg (aeval (z ∘ p)) h0
  simp only [P, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, hy', map_zero] at h
  exact h

lemma perp_dim [NeZero (2 : K)] (ha : ∀ i, a i ≠ 0)
    {U : Submodule K (Fin 9 → K)} (hd : 2 * finrank K U < 9)
    (hr : 9 - finrank K U = n+1) {x : Fin 9 → L}
    (hx : x ∈ perp (algebraMap K L ∘ a) (scalarSpace U (algebraMap K L)))
    (he : B (algebraMap K L ∘ a) x x = 0) : dim K x ≤ n := by
  obtain ⟨p,u,hp,hu⟩ := chart _ ((perp_rank ha U).trans hr)
  obtain ⟨z,hz,hn⟩ := perp_regular ha hd
  rw [← scalar_perp _ ha, ← hu, rowSpace_map] at hx
  exact row_relation hp (hu.symm ▸ hz) hn hx he

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five Cardinal

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] {a : Fin 9 → K} {n d : ℕ}

lemma defined_perp_dim (ha : ∀ i, a i ≠ 0) (T : IntermediateField K L)
    {W : Submodule L (Fin 9 → L)} (hd : DefinedOver W T)
    (hr : 2 * finrank L W < 9) (he : 9 - finrank L W = d+1)
    {x : Fin 9 → L} (hx : x ∈ perp (algebraMap K L ∘ a) W)
    (hz : B (algebraMap K L ∘ a) x x = 0) : dim T x ≤ d := by
  obtain ⟨V,rfl⟩ := defined_subspace T hd
  rw [scalarSpace_dim] at hr he
  have ee : algebraMap K L ∘ a = algebraMap T L ∘ algebraMap K T ∘ a :=
    funext fun i => IsScalarTower.algebraMap_apply K T L _
  rw [ee] at hx hz
  exact perp_dim (map_ne_diag (algebraMap K T) ha) hr he hx hz

lemma row_step (ha : ∀ i, a i ≠ 0)
    {u : Fin (n+1) → Fin 9 → L} (hu : IsoRows (algebraMap K L ∘ a) u) (hn : n ≤ 2) :
    IsoRows (algebraMap K L ∘ a) (u ∘ Fin.castSucc) ∧
      dim K (Function.uncurry u) ≤ dim K (Function.uncurry (u ∘ Fin.castSucc)) +
        ((8-n : ℕ) : Cardinal) := by
  let v := u ∘ Fin.castSucc
  have hv : IsoRows (algebraMap K L ∘ a) v :=
    ⟨hu.ind.comp _ (Fin.castSucc_injective _), fun i j => hu.ortho _ _⟩
  let T := coords K (Function.uncurry v)
  let x := u (Fin.last n)
  have hd : DefinedOver (rowSpace v) T := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨row_mem _ _, fun j => (coord K (Function.uncurry v) (i,j)).property⟩
  have hx : x ∈ perp (algebraMap K L ∘ a) (rowSpace v) := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    apply perp_apply (a := algebraMap K L ∘ a) (W := rowSpace u) _ (hu.row_perp _)
    exact (Submodule.span_mono (Set.range_comp_subset_range _ _)) hy
  have hd' := defined_perp_dim (d := 8-n) ha T hd (by rw [hv.rank]; omega)
    (by rw [hv.rank]; omega) hx (hu.ortho _ _)
  refine ⟨hv, (dim_via T x ?_).trans (add_le_add le_rfl hd')⟩
  rintro ⟨i,j⟩
  cases i using Fin.lastCases with
  | last => exact (coord T x j).property
  | cast i => exact (coords T x).algebraMap_mem (coord K (Function.uncurry v) (i,j))

theorem IsoRows.upper (ha : ∀ i, a i ≠ 0)
    {u : Fin 3 → Fin 9 → L} (hu : IsoRows (algebraMap K L ∘ a) u) : dim K (flat u) ≤ 21 := by
  obtain ⟨hv,h3⟩ := row_step ha hu (by decide)
  obtain ⟨hw,h2⟩ := row_step ha hv (by decide)
  obtain ⟨_,h1⟩ := row_step ha hw (by decide)
  have h0 := dim_card K (Function.uncurry
    (u ∘ (Fin.castSucc (n := 2)) ∘ Fin.castSucc ∘ Fin.castSucc))
  rw [Cardinal.mk_fintype] at h0
  apply h3.trans
  refine (add_le_add (h2.trans (add_le_add (h1.trans (add_le_add h0 le_rfl)) le_rfl)) le_rfl).trans ?_
  norm_num

theorem generic_dimension (ha : ∀ i, a i ≠ 0)
    {u : Fin 3 → Fin 9 → L} (hu : IsoRows (algebraMap K L ∘ a) u)
    (hg : GenericRows a u) : dim K (flat u) = 21 := le_antisymm (hu.upper ha) (hg.lower ha)

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five Cardinal

variable {K L : Type} [Field K] [Field L] {m n d : ℕ}

lemma select_subspace {V : Submodule L (Fin m → L)} (h : n ≤ finrank L V) :
    ∃ D : Submodule L (Fin m → L), D ≤ V ∧ finrank L D = n := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨(span L (Set.range f)).map V.subtype, ?_, ?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · rw [finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]

lemma UnitRows.inj {u : Fin n → Fin m → L} {p : Fin n → Fin m}
    (hp : UnitRows p u) : Function.Injective p := by
  intro i j he
  by_contra h
  have hc := hp i j
  rw [← he,hp,if_pos rfl,if_neg h] at hc
  exact one_ne_zero hc

def combine (u : Fin n → Fin m → L) : (Fin n → L) →ₗ[L] (Fin m → L) where
  toFun := comb u
  map_add' x y := by ext; simp [comb, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [comb, Finset.mul_sum, mul_assoc]

lemma subchart {u : Fin n → Fin m → L} {p : Fin n → Fin m}
    (hp : UnitRows p u) {D : Submodule L (Fin m → L)} (hd : D ≤ rowSpace u)
    (hr : finrank L D = d) :
    ∃ (r : Fin d → Fin n) (v : Fin d → Fin m → L), UnitRows (p ∘ r) v ∧ rowSpace v = D := by
  let e := LinearMap.funLeft L L p
  let W := D.map e
  have hle : D ≤ W.map (combine u) := by
    intro x hx
    exact ⟨e x, ⟨x,hx,rfl⟩, hp.reconstruct (hd hx)⟩
  have hh : finrank L W = d := by
    rw [← hr]
    exact le_antisymm (finrank_map_le e D) ((finrank_mono hle).trans (finrank_map_le _ W))
  obtain ⟨r,w,hw,he⟩ := chart W hh
  have h (i) : ∃ x ∈ D, e x = w i := show w i ∈ W from he ▸ row_mem w i
  choose v hv hv' using h
  have hu : UnitRows (p ∘ r) v := fun i j => (congrFun (hv' i) (r j)).trans (hw i j)
  exact ⟨r,v,hu,hu.rows hr hv⟩

variable [Algebra K L]

lemma plane_subspace (T : IntermediateField K L) {D U : Submodule L (Fin m → L)}
    (hd : D ≤ U) (hr : finrank L D = 2) (hu : finrank L U = 3) (hf : DefinedOver U T) :
    ∃ S : IntermediateField T L, Algebra.trdeg T S ≤ 2 ∧ DefinedOver D S := by
  classical
  obtain ⟨p,u,hp,rfl⟩ := chart U hu
  obtain ⟨r,v,hv,he⟩ := subchart hp hd hr
  let J := {j : Fin 3 // j ∉ Set.range r}
  have hi := Function.Injective.of_comp hv.inj
  have hc : Fintype.card J = 1 := by
    have ht : Fintype.card (Set.range r) = 2 :=
      (Fintype.card_congr (Equiv.ofInjective r hi)).symm.trans (Fintype.card_fin _)
    rw [show Fintype.card J = _ from Fintype.card_subtype_compl (· ∈ Set.range r), ht]
    rfl
  let t : Fin 2 × J → L := fun z => v z.1 (p z.2)
  let S := coords T t
  have hl : dim T t ≤ 2 := (dim_card T t).trans (by norm_num [Cardinal.mk_fintype, hc])
  refine ⟨S,hl,?_⟩
  rw [← he, hv.defined]
  intro i k
  have hx := hd (show v i ∈ D from he ▸ row_mem v i)
  apply pivot_mem (S.restrictScalars K) hp (defined_larger T hf S) hx _ k
  intro j
  by_cases hj : j ∈ Set.range r
  · obtain ⟨l,rfl⟩ := hj
    rw [show v i (p (r l)) = _ from hv i l]
    split <;> simp
  · exact (coord T t (i,⟨j,hj⟩)).property

end Nine.Geo

namespace Nine.Geo

open Module Submodule Cardinal Five

variable {K L : Type} [Field K] [Field L] [Algebra K L] {u : Fin 3 → Fin 9 → L}

lemma two_more_rows (T : IntermediateField K L) (hr : finrank L (rowSpace u) = 3)
    (hf : DefinedOver (rowSpace u) T) (i : Fin 3) (hx : ∀ j, u i j ∈ T) :
    dim T (flat u) ≤ 6 := by
  obtain ⟨p,v,hp,he⟩ := chart _ hr
  let J := {j : Fin 3 // j ≠ i}
  have hc : Fintype.card J = 2 := by rw [show Fintype.card J = _ from card_off i]; rfl
  let t : J × Fin 3 → L := fun z => u z.1 (p z.2)
  let S := coords T t
  have hl : dim T t ≤ 6 := (dim_card T t).trans (by norm_num [Cardinal.mk_fintype, hc])
  apply le_trans _ hl
  apply dim_le (T := S)
  rintro ⟨j,k⟩
  have hu : u j ∈ rowSpace v := he.symm ▸ row_mem _ j
  rw [← he] at hf
  apply pivot_mem (S.restrictScalars K) hp (defined_larger T hf S) hu _ k
  intro l
  by_cases h : j = i
  · subst j
    exact S.algebraMap_mem (⟨_,hx _⟩ : T)
  · exact (coord T t (⟨j,h⟩,l)).property

variable [CharZero K] {a : Fin 9 → K}

lemma shared_plane_bound (ha : ∀ i, a i ≠ 0) (T : IntermediateField K L)
    (hu : IsoRows (algebraMap K L ∘ a) u)
    {D : Submodule L (Fin 9 → L)} (hd : D ≤ rowSpace u) (hr : finrank L D = 2)
    (hf : DefinedOver D T) : dim T (flat u) ≤ 12 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ∉ D := by
    by_contra! h
    have he := finrank_mono (show rowSpace u ≤ D from span_le.mpr (Set.range_subset_iff.mpr h))
    rw [hu.rank,hr] at he
    omega
  have hx : u i ∈ perp (algebraMap K L ∘ a) D :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hy => perp_apply (hd hy) (hu.row_perp i)
  have hl : dim T (u i) ≤ (6 : Cardinal) :=
    defined_perp_dim (d := 6) ha T hf (by rw [hr]; decide) (by rw [hr]) hx (hu.ortho i i)
  let S := coords T (u i)
  have he : D ⊔ L ∙ u i = rowSpace u := by
    apply eq_of_le_of_finrank_le (sup_le hd (span_le.mpr (Set.singleton_subset_iff.mpr (row_mem u i))))
    rw [hu.rank, OGr.lines_grow hi, hr]
  have hs : DefinedOver (rowSpace u) S := by
    rw [← he]
    apply DefinedOver.sup
    · exact defined_larger T hf S
    · exact DefinedOver.line fun j => (coord T (u i) j).property
  have hb := two_more_rows S hu.rank hs i fun j => (coord T (u i) j).property
  exact (dim_tower S (flat u)).trans ((add_le_add hl hb).trans (by norm_num))

theorem incidence_bound (ha : ∀ i, a i ≠ 0) (T : IntermediateField K L)
    (hu : IsoRows (algebraMap K L ∘ a) u) {U : Submodule L (Fin 9 → L)}
    (hr : finrank L U = 3) (hf : DefinedOver U T)
    (hm : 2 ≤ finrank L (rowSpace u ⊓ U : Submodule L _)) :
    dim T (flat u) ≤ 14 := by
  obtain ⟨D,hd,hd'⟩ := select_subspace hm
  obtain ⟨S,hs,hf'⟩ := plane_subspace T (hd.trans inf_le_right) hd' hr hf
  have hl : dim S (flat u) ≤ 12 :=
    shared_plane_bound ha (S.restrictScalars K) hu (hd.trans inf_le_left) hd' hf'
  exact (dim_tower S (flat u)).trans ((add_le_add hs hl).trans (by norm_num))

end Nine.Geo

namespace Nine.Geo

open Module Submodule Cardinal Five

variable {K L : Type} [Field K] [Field L] [Algebra K L] {u : Fin 3 → Fin 9 → L}

lemma frame_defined (T : IntermediateField K L) (hr : finrank L (rowSpace u) = 3)
    (hf : DefinedOver (rowSpace u) T) : dim T (flat u) ≤ 9 := by
  obtain ⟨p,v,hp,he⟩ := chart _ hr
  let t : Fin 3 × Fin 3 → L := fun z => u z.1 (p z.2)
  let S := coords T t
  have hl : dim T t ≤ 9 := (dim_card T t).trans (by norm_num [Cardinal.mk_fintype])
  apply le_trans _ hl
  apply dim_le (T := S)
  rintro ⟨j,k⟩
  have hu : u j ∈ rowSpace v := he.symm ▸ row_mem _ j
  rw [← he] at hf
  exact pivot_mem (S.restrictScalars K) hp (defined_larger T hf S) hu
    (fun l => (coord T t (j,l)).property) k

lemma tight_sum {c d : Cardinal.{0}} (hc : c ≤ 7) (hd : d ≤ 14) (he : 21 ≤ c + d) :
    c = 7 ∧ d = 14 := by
  constructor
  · apply hc.eq_of_not_lt
    intro h
    have hl : c ≤ (6 : ℕ) := Cardinal.lt_natCast_add_one_iff.mp (by norm_num; exact h)
    have hh := he.trans (add_le_add hl hd)
    norm_num at hh
  · apply hd.eq_of_not_lt
    intro h
    have hl : d ≤ (13 : ℕ) := Cardinal.lt_natCast_add_one_iff.mp (by norm_num; exact h)
    have hh := he.trans (add_le_add hc hl)
    norm_num at hh

variable [CharZero K] {a : Fin 9 → K}

theorem tight_incidence (ha : ∀ i, a i ≠ 0)
    (hu : IsoRows (algebraMap K L ∘ a) u) (hg : GenericRows a u)
    {U : Submodule L (Fin 9 → L)} (hr : finrank L U = 3) (T : IntermediateField K L)
    (ht : Algebra.trdeg K T ≤ 7) (hf : DefinedOver U T)
    (hm : 2 ≤ finrank L (rowSpace u ⊓ U : Submodule L _)) :
    Algebra.trdeg K T = 7 ∧ dim T (flat u) = 14 ∧ finrank L (rowSpace u ⊓ U : Submodule L _) = 2 := by
  obtain ⟨he,he'⟩ := tight_sum ht (incidence_bound ha T hu hr hf hm)
    ((hg.lower ha).trans (dim_tower T (flat u)))
  refine ⟨he,he',le_antisymm ?_ hm⟩
  by_contra! hn
  have hh : rowSpace u ⊓ U = rowSpace u :=
    eq_of_le_of_finrank_le inf_le_left (by rw [hu.rank]; exact hn)
  have hle : rowSpace u ≤ U := inf_eq_left.mp hh
  have heq := eq_of_le_of_finrank_le hle (by rw [hu.rank,hr])
  have h := frame_defined T hu.rank (heq.symm ▸ hf)
  rw [he'] at h
  norm_num at h

theorem small_chart (ha : ∀ i, a i ≠ 0)
    (hu : IsoRows (algebraMap K L ∘ a) u) (hg : GenericRows a u)
    {U : OGr (algebraMap K L ∘ a) 3} (hs : SmallSpace K U)
    (hm : 2 ≤ finrank L (rowSpace u ⊓ U.carrier : Submodule L _))
    {v : Fin 3 → Fin 9 → L} {p : Fin 3 → Fin 9} (hp : UnitRows p v) (hv : rowSpace v = U.carrier) :
    dim K (flat v) = 7 ∧ dim (frameField K v) (flat u) = 14 ∧
      finrank L (rowSpace u ⊓ U.carrier : Submodule L _) = 2 := by
  obtain ⟨T,ht,hd⟩ := hs
  rw [← hv] at hd
  have he : dim K (flat v) ≤ 7 :=
    (dim_le (x := flat v) (T := T) (fun ij => (hp.defined T).mp hd ij.1 ij.2)).trans ht
  refine tight_incidence ha hu hg U.dim (frameField K v) he ?_ hm
  rw [← hv, hp.defined]
  exact fun i j => (coord K (flat v) (i,j)).property

end Nine.Geo

namespace Nine.Geo

open Module IntermediateField MvPolynomial

variable {K L M ι : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

lemma coords_map (f : L →ₐ[K] M) (x : ι → L) :
    (coords K x).map f = coords K (f ∘ x) := by
  rw [coords, adjoin_map, ← Set.range_comp]

lemma coords_top (K : Type) [Field K] [Algebra K L] (x : ι → L) :
    coords K (coord K x) = ⊤ := by
  let T := coords K x
  apply IntermediateField.map_injective T.val
  rw [coords_map]
  change T = (⊤ : IntermediateField K T).map T.val
  ext z
  constructor
  · exact fun h => ⟨⟨z,h⟩, mem_top, rfl⟩
  · rintro ⟨w,_,rfl⟩
    exact w.property

lemma coords_image (x : ι → L) (f : coords K x →ₐ[K] M) :
    coords K (f ∘ coord K x) = f.fieldRange := by
  rw [← coords_map, coords_top]
  ext z
  constructor
  · rintro ⟨w,_,rfl⟩
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,mem_top,rfl⟩

lemma image_degree [Algebra L M] [IsScalarTower K L M] :
    finrank (IsScalarTower.toAlgHom K L M).fieldRange M = finrank L M := by
  let f := IsScalarTower.toAlgHom K L M
  let T := f.fieldRange
  let g : L →+* T := f.toRingHom.codRestrict T.toSubring (fun x => ⟨x,rfl⟩)
  let _ : Algebra L T := g.toAlgebra
  have _ : IsScalarTower L T M := IsScalarTower.of_algebraMap_eq' rfl
  have he : finrank L T = 1 := by
    apply Module.finrank_of_bijective_algebraMap
    refine ⟨g.injective,?_⟩
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have h := Module.finrank_mul_finrank L T M
  rwa [he, one_mul] at h

lemma coord_degree (x : ι → L) [Algebra (coords K x) M] [IsScalarTower K (coords K x) M] :
    finrank (coords K (algebraMap (coords K x) M ∘ coord K x)) M = finrank (coords K x) M := by
  let f := IsScalarTower.toAlgHom K (coords K x) M
  change finrank (coords K (f ∘ coord K x)) M = _
  rw [coords_image, image_degree]

lemma GenericRows.map {a : Fin 9 → K} {u : Fin 3 → Fin 9 → L} (h : GenericRows a u)
    (f : L →ₐ[K] M) : GenericRows a (fun i => f ∘ u i) := by
  intro P he
  apply h P
  apply f.injective
  change f (aeval (flat u) P) = f 0
  rw [comp_aeval_apply, map_zero]
  exact he

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five

variable {K M : Type} [Field K] [Field M] [Algebra K M] {a : Fin 9 → K}
  {u v : Fin 3 → Fin 9 → M}

structure Sharp (a : Fin 9 → K) (u v : Fin 3 → Fin 9 → M) : Prop where
  first : IsoRows (algebraMap K M ∘ a) u
  generic : GenericRows a u
  second : IsoRows (algebraMap K M ∘ a) v
  normalized : ∃ p, UnitRows p v
  meeting : finrank M (rowSpace u ⊓ rowSpace v : Submodule M _) = 2
  base : dim K (flat v) = 7
  fiber : dim (frameField K v) (flat u) = 14

def OddIncidence (a : Fin 9 → K) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (u v : Fin 3 → Fin 9 → M),
    Sharp a u v ∧ Odd (finrank (frameField K u) M)

variable [CharZero K]

lemma normalize_incident (ha : ∀ i, a i ≠ 0)
    (hu : IsoRows (algebraMap K M ∘ a) u) (hg : GenericRows a u)
    {U : OGr (algebraMap K M ∘ a) 3} (hs : SmallSpace K U)
    (hm : 2 ≤ finrank M (rowSpace u ⊓ U.carrier : Submodule M _)) :
    ∃ v, Sharp a u v ∧ rowSpace v = U.carrier := by
  obtain ⟨p,v,hp,hv⟩ := chart _ U.dim
  have h (i) : v i ∈ U.carrier := hv ▸ row_mem v i
  have hi : IsoRows (algebraMap K M ∘ a) v :=
    ⟨linearIndependent_iff_card_eq_finrank_span.mpr ((Fintype.card_fin _).trans hp.dim.symm),
      fun i j => U.perp _ (h i) _ (h j)⟩
  obtain ⟨hb,hf,he⟩ := small_chart ha hu hg hs hm hp hv
  exact ⟨v, ⟨hu,hg,hi,⟨p,hp⟩,by rw [hv,he],hb,hf⟩,hv⟩

lemma Sharp.even (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) (hp : IncidenceObstruction a) :
    Even (finrank (frameField K u) M) := by
  by_contra hn
  have _ : FiniteDimensional (frameField K u) M :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun he => hn (by rw [he]; exact ⟨0,rfl⟩))
  have hs : SmallSpace K h.second.space := by
    refine ⟨frameField K v,h.base.le,?_⟩
    obtain ⟨p,hv⟩ := h.normalized
    exact (hv.defined _).mpr fun i j => (coord K (flat v) (i,j)).property
  apply hn
  apply generic_passes ha hp h.first h.generic M h.second.space hs
  rw [rowSpace_map]
  exact h.meeting.ge

theorem odd_criterion (ha : ∀ i, a i ≠ 0) : IncidenceObstruction a ↔ ¬ OddIncidence a := by
  constructor
  · rintro hp ⟨M,_,_,u,v,h,ho⟩
    exact Nat.not_even_iff_odd.mpr ho (h.even ha hp)
  intro h
  obtain ⟨L,_,_,y,hy,hg⟩ := generic_exists ha
  apply (generic_criterion ha hy hg).mpr
  intro E _ _ _ _ _ U hs hm
  by_contra hn
  apply h
  let F := frameField K y
  let f := IsScalarTower.toAlgHom K F E
  let w := fun i => f ∘ own K y i
  have hw : IsoRows (algebraMap K E ∘ a) w := by
    rw [show algebraMap K E ∘ a = f.toRingHom ∘ algebraMap K F ∘ a from
      funext fun i => (f.commutes (a i)).symm]
    exact hy.own.map _
  rw [rowSpace_map] at hm
  obtain ⟨v,hv,_⟩ := normalize_incident ha hw (hg.own.map f) hs hm
  refine ⟨E,inferInstance,inferInstance,w,v,hv,?_⟩
  have he : finrank (frameField K w) E = finrank F E := coord_degree (flat y)
  rw [he]
  exact Nat.not_even_iff_odd.mp hn

end Nine.Geo

namespace Nine.Geo

open Cardinal MvPolynomial

variable {K L M ι J : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

lemma injective_of_no_drop {A : Type} [CommRing A] [IsDomain A] [Algebra K A] [Finite J]
    (f : A →ₐ[K] M) (w : J → A) (h : AlgebraicIndependent K (f ∘ w))
    (hd : Algebra.trdeg K A ≤ #J) : Function.Injective f := by
  have hi := AlgebraicIndependent.of_comp f h
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  by_contra hn
  have ht : Transcendental (Algebra.adjoin K (Set.range w)) z := by
    intro hal
    obtain ⟨r,hr,b,hb⟩ := hal.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
    obtain ⟨a,ha⟩ := r
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P,hP⟩ := ha
    change aeval w P = a at hP
    change a = z * b at hb
    have he := congrArg f (hP.trans hb)
    rw [comp_aeval_apply,map_mul,hz,zero_mul] at he
    have he' := algebraicIndependent_iff.mp h P he
    apply hr
    apply Subtype.ext
    exact hP.symm.trans (by rw [he',map_zero]; rfl)
  have hl := ((hi.option_iff_transcendental _).mpr ht).cardinalMk_le_trdeg.trans hd
  let _ := Fintype.ofFinite J
  rw [mk_option, mk_fintype, Cardinal.natCast_add_one_le_iff] at hl
  exact lt_irrefl _ hl

theorem no_drop [Finite ι] {x : ι → L} {y : ι → M}
    (hh : ∀ P : MvPolynomial ι K, aeval x P = 0 → aeval y P = 0)
    (hd : dim K x ≤ dim K y) :
    ∀ P : MvPolynomial ι K, aeval y P = 0 → aeval x P = 0 := by
  let A := Algebra.adjoin K (Set.range x)
  have hr : ∀ p : MvPolynomial ι K, aeval x p ∈ A := by
    intro p
    unfold A
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  let f : MvPolynomial ι K →ₐ[K] A := (aeval x).codRestrict A hr
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    unfold A at hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨p,hp⟩ := hz
    exact ⟨p,Subtype.ext hp⟩
  let g : MvPolynomial ι K →ₐ[K] M := aeval y
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom :=
    fun p hp => hh p (congrArg Subtype.val (show f p = 0 from hp))
  let l := f.liftOfSurjective hs g hk
  have hl (p) : l (f p) = g p := AlgHom.liftOfSurjective_apply _ _ _ _ _
  obtain ⟨J,i,hi,he⟩ := dim_subtuple K y
  have _ := Finite.of_injective i (Function.Injective.of_comp hi.injective)
  let w := fun j => f (X (i j))
  have hw : l ∘ w = y ∘ i := funext fun j => (hl _).trans (aeval_X y _)
  have hc : A ≤ (coords K x).toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin _ _
  have ht : Algebra.trdeg K A ≤ #J := by
    rw [he]
    exact (trdeg_le_of_injective (Subalgebra.inclusion hc) (Subalgebra.inclusion_injective _)).trans hd
  have hinj := injective_of_no_drop l w (hw.symm ▸ hi) ht
  intro P hp
  have hf : f P = 0 := hinj ((hl P).trans (hp.trans (map_zero _).symm))
  exact congrArg Subtype.val hf

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five Cardinal

variable {K L : Type} [Field K] [Field L] {a : Fin 9 → K}
  {u v : Fin 3 → Fin 9 → L}

def Cross (b : Fin 9 → L) (U V : Submodule L (Fin 9 → L)) : Prop :=
  ∃ x ∈ U, ∃ y ∈ V, B b x y ≠ 0

lemma cross_of_dim [Algebra K L] [CharZero K] (ha : ∀ i, a i ≠ 0)
    (hu : IsoRows (algebraMap K L ∘ a) u) {U : Submodule L (Fin 9 → L)}
    (hr : finrank L U = 3) (T : IntermediateField K L) (hf : DefinedOver U T)
    (hm : 2 ≤ finrank L (rowSpace u ⊓ U : Submodule L _))
    (ht : 14 ≤ dim T (flat u)) : Cross (algebraMap K L ∘ a) (rowSpace u) U := by
  by_contra h
  unfold Cross at h
  push Not at h
  obtain ⟨D,hd,hd'⟩ := select_subspace hm
  obtain ⟨S,hs,hf'⟩ := plane_subspace T (hd.trans inf_le_right) hd' hr hf
  obtain ⟨i,hi⟩ : ∃ i, u i ∉ D := by
    by_contra! hh
    have he := finrank_mono (show rowSpace u ≤ D from span_le.mpr (Set.range_subset_iff.mpr hh))
    rw [hu.rank,hd'] at he
    omega
  have hx : u i ∈ perp (algebraMap K L ∘ a) U :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x h' =>
      (Five.symm _ _ _).trans (h _ (row_mem u i) x h')
  have hl : dim S (u i) ≤ 5 :=
    defined_perp_dim (d := 5) ha (S.restrictScalars K) (defined_larger T hf S)
      (by rw [hr]; decide) (by rw [hr]) hx (hu.ortho i i)
  let F := coords S (u i)
  have he : D ⊔ L ∙ u i = rowSpace u := by
    apply eq_of_le_of_finrank_le (sup_le (hd.trans inf_le_left)
      (span_le.mpr (Set.singleton_subset_iff.mpr (row_mem u i))))
    rw [hu.rank, OGr.lines_grow hi, hd']
  have hs' : DefinedOver (rowSpace u) F := by
    rw [← he]
    apply DefinedOver.sup
    · exact defined_larger S hf' F
    · exact DefinedOver.line fun j => (coord S (u i) j).property
  have hb := two_more_rows F hu.rank hs' i fun j => (coord S (u i) j).property
  have hc := (dim_tower F (flat u)).trans (add_le_add hl hb)
  have hbad := ht.trans ((dim_tower S (flat u)).trans (add_le_add hs hc))
  norm_num at hbad

lemma incident_mirror [NeZero (2 : L)] {b : Fin 9 → L}
    (hu : IsoRows b u) (hv : IsoRows b v)
    (hm : 2 ≤ finrank L (rowSpace u ⊓ rowSpace v : Submodule L _))
    (hc : Cross b (rowSpace u) (rowSpace v)) :
    ∃ z, B b z z ≠ 0 ∧ ∀ i, mirror b z (u i) ∈ rowSpace v := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hc
  obtain ⟨hn,he⟩ := match_one (hu.space.perp x hx x hx) (hv.space.perp y hy y hy) hxy
  let D := rowSpace u ⊓ rowSpace v
  have hx' : x ∉ D := fun h => hxy (hv.space.perp x h.2 y hy)
  have hd : D ⊔ L ∙ x = rowSpace u := by
    apply eq_of_le_of_finrank_le (sup_le inf_le_left
      (span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    rw [OGr.lines_grow hx',hu.rank]
    exact Nat.succ_le_succ hm
  have hl : rowSpace u ≤ (rowSpace v).comap (mirror b (x-y)) := by
    rw [hd.symm]
    apply sup_le
    · intro w hw
      change mirror b (x-y) w ∈ rowSpace v
      rw [mirror_fixed (by rw [B_sub_right, hu.space.perp w hw.1 x hx,
        hv.space.perp w hw.2 y hy,sub_self])]
      exact hw.2
    · apply span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change mirror b (x-y) x ∈ rowSpace v
      rwa [he]
  exact ⟨_,hn,fun i => hl (row_mem u i)⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five

variable {R S L : Type} [CommRing R] [CommRing S] [Field L]
  {a z : Fin 9 → L} {v : Fin 3 → Fin 9 → L} {p : Fin 3 → Fin 9}

def combinations (v : Fin 3 → Fin 9 → R) (c : Fin 3 → R) : Fin 9 → R :=
  fun j => ∑ i, c i * v i j

def turn (a : Fin 9 → R) (v : Fin 3 → Fin 9 → R) (z : Fin 9 → R)
    (c : Fin 3 → Fin 3 → R) (i : Fin 3) :=
  rawMirror a z (combinations v (c i))

lemma combinations_mem (v : Fin 3 → Fin 9 → L) (c : Fin 3 → L) :
    combinations v c ∈ rowSpace v := by
  rw [show combinations v c = ∑ i, c i • v i by ext; simp [combinations]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row_mem _ _)

lemma turn_map (f : R →+* S) (a z : Fin 9 → R) (v : Fin 3 → Fin 9 → R)
    (c : Fin 3 → Fin 3 → R) (i) :
    f ∘ turn a v z c i = turn (f ∘ a) (fun k => f ∘ v k) (f ∘ z) (fun k => f ∘ c k) i := by
  rw [turn, turn, map_rawMirror]
  congr 1
  ext j
  simp [combinations]

lemma turn_rows (hv : IsoRows a v) (hp : UnitRows p v) (hz : B a z z ≠ 0)
    {c : Fin 3 → Fin 3 → L} (hc : LinearIndependent L c) :
    IsoRows a (turn a v z c) := by
  let w (i) := combinations v (c i)
  have hi : LinearIndependent L w := by
    apply Fintype.linearIndependent_iff.mpr
    intro d hd
    apply Fintype.linearIndependent_iff.mp hc
    ext j
    have he := congrFun hd (p j)
    have hf (i) : w i (p j) = c i j := hp.pivot _ _
    simpa only [Finset.sum_apply,Pi.smul_apply,hf,Pi.zero_apply] using he
  have hw : IsoRows a w := ⟨hi,fun i j =>
    hv.space.perp _ (combinations_mem _ _) _ (combinations_mem _ _)⟩
  have hr := hw.reflect hz
  have e : turn a v z c = fun i => B a z z • (mirror a z ∘ w) i :=
    funext fun i => rawMirror_eq hz _
  rw [e]
  constructor
  · have he := congrArg (fun S : Submodule L (Fin 9 → L) => finrank L S)
      (scale_space (mirror a z ∘ w) hz)
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      ((Fintype.card_fin _).trans (he.trans hr.rank).symm)
  · intro i j
    rw [B_smul_right, Five.symm a (_ • _) _, B_smul_right, hr.ortho]
    simp

lemma turn_meets (hv : IsoRows a v) {c : Fin 3 → Fin 3 → L}
    (hu : IsoRows a (turn a v z c)) :
    2 ≤ finrank L (rowSpace (turn a v z c) ⊓ rowSpace v : Submodule L _) := by
  let U := rowSpace (turn a v z c)
  let V := rowSpace v
  have hl : U ⊔ V ≤ V ⊔ L ∙ z := by
    apply sup_le _ le_sup_left
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left (V.smul_mem _ (combinations_mem _ _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (mem_span_singleton_self z)))
  have h := finrank_mono hl
  have h' := finrank_sup_add_finrank_inf_eq U V
  have h'' := finrank_sup_add_finrank_inf_eq V (L ∙ z)
  have hz : finrank L (L ∙ z : Submodule L _) ≤ 1 := by
    by_cases hn : z = 0
    · rw [Submodule.span_singleton_eq_bot.mpr hn, finrank_bot]; decide
    · rw [finrank_span_singleton hn]
  have hr : finrank L V = 3 := hv.rank
  have hr' : finrank L U = 3 := hu.rank
  change 2 ≤ finrank L (U ⊓ V : Submodule L _)
  omega

lemma realize_turn [NeZero (2 : L)] (hv : IsoRows a v) (hp : UnitRows p v)
    {u : Fin 3 → Fin 9 → L} (hu : IsoRows a u)
    (hm : 2 ≤ finrank L (rowSpace u ⊓ rowSpace v : Submodule L _))
    (hc : Cross a (rowSpace u) (rowSpace v)) :
    ∃ z c, B a z z ≠ 0 ∧ turn a v z c = u := by
  obtain ⟨z,hz,hs⟩ := incident_mirror hu hv hm hc
  let w (i) := (B a z z)⁻¹ • mirror a z (u i)
  refine ⟨z,fun i => w i ∘ p,hz,?_⟩
  funext i
  change rawMirror a z (comb v (w i ∘ p)) = _
  rw [hp.reconstruct (show w i ∈ rowSpace v from Submodule.smul_mem _ _ (hs i)), rawMirror_eq hz]
  unfold w
  rw [map_smul, mirror_mirror hz, smul_inv_smul₀ hz]

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five MvPolynomial

variable {K L M R : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

def direction (t : NineParams → R) (j : Fin 9) :=
  t (.inr (.inl ((finProdFinEquiv (m := 3) (n := 3)).symm j)))

def encode (z : Fin 9 → L) (c : Fin 3 → Fin 3 → L) : NineParams → L
  | .inl (i,j) => c i j
  | .inr (.inl x) => z (finProdFinEquiv x)
  | .inr (.inr _) => 0

lemma encode_dir (z : Fin 9 → L) (c : Fin 3 → Fin 3 → L) : direction (encode z c) = z := by
  ext j
  simp [direction,encode]

noncomputable def turnPoly (a : Fin 9 → K) (v : Fin 3 → Fin 9 → K) :=
  turn (C ∘ a) (fun i => C ∘ v i) (direction (X : NineParams → MvPolynomial NineParams K)) (leading X)

lemma turn_eval (a : Fin 9 → K) (v : Fin 3 → Fin 9 → K) (t : NineParams → L) :
    (fun i j => aeval t (turnPoly a v i j)) =
    turn (algebraMap K L ∘ a) (fun i => algebraMap K L ∘ v i) (direction t) (leading t) := by
  let f := (aeval t : MvPolynomial NineParams K →ₐ[K] L).toRingHom
  have h (w : Fin 9 → K) : f ∘ C ∘ w = algebraMap K L ∘ w := funext fun j => aeval_C t (w j)
  have hx : f ∘ direction X = direction t := by ext j; simp [f,direction]
  have hc : (fun i => f ∘ leading X i) = (fun i => leading t i) := by
    ext i j; simp [f,leading]
  funext i
  change f ∘ turn (C ∘ a) (fun i => C ∘ v i) (direction X) (leading X) i = _
  refine (turn_map f (C ∘ a) (direction X) (fun i => C ∘ v i) (leading X) i).trans ?_
  rw [h,hx,hc,show (fun k => f ∘ C ∘ v k) = _ from funext fun k => h (v k)]

lemma all_turns (a : Fin 9 → K) (v : Fin 3 → Fin 9 → K) {t : NineParams → L}
    (ht : AlgebraicIndependent K t) (P : MvPolynomial Grid K)
    (he : aeval (flat (turn (algebraMap K L ∘ a) (fun i => algebraMap K L ∘ v i)
      (direction t) (leading t))) P = 0) (z : Fin 9 → M) (c : Fin 3 → Fin 3 → M) :
    aeval (flat (turn (algebraMap K M ∘ a) (fun i => algebraMap K M ∘ v i) z c)) P = 0 := by
  rw [← turn_eval] at he
  have h := universal_eval ht (flat (turnPoly a v)) P he (encode z c)
  change aeval (flat (fun i j => aeval (encode z c) (turnPoly a v i j))) P = 0 at h
  rw [turn_eval,encode_dir] at h
  exact h

lemma direction_ne {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0) {t : NineParams → L}
    (ht : AlgebraicIndependent K t) :
    B (algebraMap K L ∘ a) (direction t) (direction t) ≠ 0 := by
  let P : MvPolynomial NineParams K := product (C ∘ a) (direction X) (direction X)
  have he {E : Type} [Field E] [Algebra K E] (s : NineParams → E) :
      aeval s P = B (algebraMap K E ∘ a) (direction s) (direction s) := by
    simp [P, product, B, direction]
  rw [← he]
  intro h
  have hh := congrArg (aeval (encode (Pi.single 0 1 : Fin 9 → K) 0))
    (algebraicIndependent_iff.mp ht P h)
  rw [he,encode_dir,map_zero] at hh
  exact ha 0 (by simpa [B, Pi.single_apply, mul_ite] using hh)

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five MvPolynomial IntermediateField

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  {a : Fin 9 → K} {v : Fin 3 → Fin 9 → K} {u : Fin 3 → Fin 9 → L}

def InFiber (a : Fin 9 → K) (v : Fin 3 → Fin 9 → K) (u : Fin 3 → Fin 9 → L) : Prop :=
  IsoRows (algebraMap K L ∘ a) u ∧
    2 ≤ finrank L (rowSpace u ⊓ rowSpace (extend (algebraMap K L) v) : Submodule L _)

def InOpen (a : Fin 9 → K) (v : Fin 3 → Fin 9 → K) (u : Fin 3 → Fin 9 → L) : Prop :=
  InFiber a v u ∧
    Cross (algebraMap K L ∘ a) (rowSpace u) (rowSpace (extend (algebraMap K L) v))

def GenericFiber (a : Fin 9 → K) (v : Fin 3 → Fin 9 → K) (u : Fin 3 → Fin 9 → L) : Prop :=
  ∀ P : MvPolynomial Grid K, aeval (flat u) P = 0 →
    ∀ (E : Type) [Field E] [Algebra K E] (w : Fin 3 → Fin 9 → E),
      InOpen a v w → aeval (flat w) P = 0

lemma defined_extension (K L : Type) [Field K] [Field L] [Algebra K L]
    (v : Fin 3 → Fin 9 → K) :
    DefinedOver (rowSpace (extend (algebraMap K L) v)) (⊥ : IntermediateField K L) := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact subset_span ⟨row_mem _ i,fun j => (⊥ : IntermediateField K L).algebraMap_mem _⟩

lemma dim_bot (K : Type) [Field K] [Algebra K L] {ι : Type} (x : ι → L) :
    dim (⊥ : IntermediateField K L) x = dim K x := by
  apply le_antisymm (dim_base _)
  have h := dim_tower (⊥ : IntermediateField K L) x
  rwa [trdeg_eq_zero,zero_add] at h

variable [CharZero K]

lemma InFiber.bound (ha : ∀ i, a i ≠ 0) (hv : IsoRows a v) (h : InFiber a v u) :
    dim K (flat u) ≤ 14 := by
  rw [← dim_bot]
  exact incidence_bound ha _ h.1 (hv.map (algebraMap K L)).rank (defined_extension K L v) h.2

lemma InFiber.open_of_full (ha : ∀ i, a i ≠ 0) (hv : IsoRows a v) (h : InFiber a v u)
    (hd : 14 ≤ dim K (flat u)) : InOpen a v u := by
  refine ⟨h,cross_of_dim ha h.1 (hv.map (algebraMap K L)).rank _
    (defined_extension K L v) h.2 ?_⟩
  rwa [dim_bot]

lemma turn_generic (ha : ∀ i, a i ≠ 0) (hv : IsoRows a v)
    {p : Fin 3 → Fin 9} (hp : UnitRows p v) {t : NineParams → L} (ht : AlgebraicIndependent K t) :
    let y := turn (algebraMap K L ∘ a) (extend (algebraMap K L) v) (direction t) (leading t)
    InFiber a v y ∧ GenericFiber a v y := by
  have h := hv.map (algebraMap K L)
  have hi := turn_rows h (hp.map _) (direction_ne ha ht)
    (Matrix.linearIndependent_rows_of_det_ne_zero (leading_ne ht))
  refine ⟨⟨hi,turn_meets h hi⟩,?_⟩
  intro P he E _ _ w hw
  have _ := charZero_of_injective_ringHom (algebraMap K E).injective
  obtain ⟨z,c,_,hc⟩ := realize_turn (hv.map _) (hp.map _) hw.1.1 hw.1.2 hw.2
  rw [← hc]
  exact all_turns a v ht P he z c

theorem generic_fiber (ha : ∀ i, a i ≠ 0) (hv : IsoRows a v)
    {p : Fin 3 → Fin 9} (hp : UnitRows p v) (h : InFiber a v u) (hd : 14 ≤ dim K (flat u)) :
    InOpen a v u ∧ GenericFiber a v u := by
  have ho := h.open_of_full ha hv hd
  obtain ⟨E,_,_,t,ht⟩ := variables_over K NineParams
  obtain ⟨he,hg⟩ := turn_generic ha hv hp ht
  refine ⟨ho,fun P hP => hg P ?_⟩
  exact no_drop (fun Q hQ => hg Q hQ L u ho) ((he.bound ha hv).trans hd) P hP

end Nine.Geo

namespace Nine.Geo

open Module IntermediateField MvPolynomial

variable {K L M N ι τ : Type} [Field K] [Field L] [Field M] [Field N]
  [Algebra K L] [Algebra K M] [Algebra K N]

def Same (K : Type) [Field K] [Algebra K L] [Algebra K M] (x : ι → L) (y : ι → M) : Prop :=
  ∀ P : MvPolynomial ι K, aeval x P = 0 ↔ aeval y P = 0

lemma Same.symm {x : ι → L} {y : ι → M} (h : Same K x y) : Same K y x :=
  fun P => (h P).symm

lemma Same.trans {x : ι → L} {y : ι → M} {z : ι → N} (h : Same K x y)
    (g : Same K y z) : Same K x z := fun P => (h P).trans (g P)

lemma Same.dim_eq {x : ι → L} {y : ι → M} (h : Same K x y) : dim K x = dim K y :=
  le_antisymm (dim_specialize fun P => (h P).mpr) (dim_specialize fun P => (h P).mp)

lemma Same.embed (f : L →ₐ[K] M) (x : ι → L) : Same K (f ∘ x) x := by
  intro P
  rw [show f ∘ x = fun i => f (x i) from rfl, ← comp_aeval_apply]
  exact map_eq_zero_iff _ f.injective

lemma Same.comp {x : ι → L} {y : ι → M} (h : Same K x y) (i : τ → ι) :
    Same K (x ∘ i) (y ∘ i) := by
  intro P
  rw [← eval_rename,← eval_rename]
  exact h _

lemma coords_pair (K : Type) [Field K] [Algebra K L] (x : ι → L) (y : τ → L) :
    coords K (Sum.elim x y) = (coords (coords K x) y).restrictScalars K := by
  rw [coords, Set.Sum.elim_range, ← adjoin_adjoin_left]

lemma coords_sup (K : Type) [Field K] [Algebra K L] (x : ι → L) (y : τ → L) :
    coords K (Sum.elim x y) = coords K x ⊔ coords K y := by
  rw [coords, Set.Sum.elim_range, adjoin_union]

noncomputable def pairDeg (K : Type) [Field K] [Algebra K L] (x : ι → L) (y : τ → L) : ℕ :=
  relfinrank (coords K x) (coords K (Sum.elim x y))

lemma pairDeg_eq (K : Type) [Field K] [Algebra K L] (x : ι → L) (y : τ → L) :
    pairDeg K x y = finrank (coords K x) (coords (coords K x) y) := by
  have h : coords K x ≤ (coords (coords K x) y).restrictScalars K := by
    rw [← coords_pair,coords_sup]
    exact le_sup_left
  rw [pairDeg,coords_pair,relfinrank_eq_finrank_of_le h]
  rfl

lemma pairDeg_map (f : L →ₐ[K] M) (x : ι → L) (y : τ → L) :
    pairDeg K (f ∘ x) (f ∘ y) = pairDeg K x y := by
  rw [pairDeg,pairDeg,show Sum.elim (f ∘ x) (f ∘ y) = f ∘ Sum.elim x y from
    funext fun i => by cases i <;> rfl, ← coords_map, ← coords_map, relfinrank_map_map]

lemma Same.degree {x : ι → L} {y : τ → L} {v : ι → M} {w : τ → M}
    (h : Same K (Sum.elim x y) (Sum.elim v w)) : pairDeg K x y = pairDeg K v w := by
  obtain ⟨f,hf⟩ := coords_embed h
  let T := coords K (Sum.elim x y)
  let z := coord K (Sum.elim x y)
  have e := pairDeg_map f (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [show f ∘ z ∘ Sum.inl = v from funext fun i => hf (.inl i),
    show f ∘ z ∘ Sum.inr = w from funext fun i => hf (.inr i)] at e
  exact (pairDeg_map T.val (z ∘ Sum.inl) (z ∘ Sum.inr)).trans e.symm

lemma dim_pair (K : Type) [Field K] [Algebra K L] (x : ι → L) (y : τ → L) :
    dim K (Sum.elim x y) = dim K x + dim (coords K x) y := by
  let T := coords K x
  let D := coords T y
  have _ : FaithfulSMul T D := (faithfulSMul_iff_algebraMap_injective T D).mpr
    (algebraMap T D).injective
  rw [dim,coords_pair]
  change Algebra.trdeg K D = _
  rw [← trdeg_add_eq K T]

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five MvPolynomial

variable {K L M F ι τ : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K M] [Algebra K F]

noncomputable def fiberPolynomial (z : τ → F) (P : MvPolynomial (ι ⊕ τ) K) :
    MvPolynomial ι F :=
  bind₁ (Sum.elim X (C ∘ z)) (MvPolynomial.map (algebraMap K F) P)

lemma eval_fiber [Algebra F L] [IsScalarTower K F L] (z : τ → F) (x : ι → L)
    (P : MvPolynomial (ι ⊕ τ) K) :
    aeval x (fiberPolynomial z P) = aeval (Sum.elim x (algebraMap F L ∘ z)) P := by
  rw [fiberPolynomial, aeval_bind₁, aeval_map_algebraMap]
  congr 2
  ext i
  cases i <;> simp

variable {a : Fin 9 → K} {u v : Fin 3 → Fin 9 → L} {w y : Fin 3 → Fin 9 → M}

lemma own_pivots (K : Type) [Field K] [Algebra K L] {p : Fin 3 → Fin 9}
    (hp : UnitRows p v) : UnitRows p (own K v) := by
  intro i j
  apply (frameField K v).val.injective
  change v i (p j) = _
  rw [hp]
  split <;> rfl

variable [CharZero K]

lemma Sharp.cross (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) :
    Cross (algebraMap K L ∘ a) (rowSpace u) (rowSpace v) := by
  obtain ⟨p,hp⟩ := h.normalized
  exact cross_of_dim ha h.first h.second.rank (frameField K v)
    ((hp.defined _).mpr fun i j => (coord K (flat v) (i,j)).property) h.meeting.ge h.fiber.ge

lemma Sharp.generic_fiber (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) :
    GenericFiber (algebraMap K (frameField K v) ∘ a) (own K v) u := by
  obtain ⟨p,hp⟩ := h.normalized
  let T := frameField K v
  have hb := map_ne_diag (algebraMap K T) ha
  have hi : InFiber (algebraMap K T ∘ a) (own K v) u := by
    unfold InFiber
    rw [show algebraMap T L ∘ algebraMap K T ∘ a = algebraMap K L ∘ a from
      funext fun i => (IsScalarTower.algebraMap_apply K T L _).symm]
    exact ⟨h.first,h.meeting.ge⟩
  exact (Geo.generic_fiber hb h.second.own (own_pivots K hp) hi h.fiber.ge).2

lemma Sharp.specialize (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) (h' : Sharp a w y)
    (hs : Same K (flat v) (flat y)) (P : MvPolynomial (Grid ⊕ Grid) K)
    (he : aeval (Sum.elim (flat u) (flat v)) P = 0) :
    aeval (Sum.elim (flat w) (flat y)) P = 0 := by
  let T := frameField K v
  obtain ⟨f,hf⟩ := coords_embed hs
  let _ : Algebra T M := f.toAlgebra
  have _ : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hy : extend (algebraMap T M) (own K v) = y :=
    funext fun i => funext fun j => hf (i,j)
  have hw : InOpen (algebraMap K T ∘ a) (own K v) w := by
    unfold InOpen InFiber
    rw [show algebraMap T M ∘ algebraMap K T ∘ a = algebraMap K M ∘ a from
      funext fun i => (IsScalarTower.algebraMap_apply K T M _).symm,hy]
    exact ⟨⟨h'.first,h'.meeting.ge⟩,h'.cross ha⟩
  let Q := fiberPolynomial (flat (own K v)) P
  have hQ : aeval (flat u) Q = 0 := by
    rw [show Q = _ from rfl, eval_fiber]
    exact he
  have e := h.generic_fiber ha Q hQ M w hw
  rw [show Q = _ from rfl,eval_fiber] at e
  rw [← hy]
  exact e

theorem Sharp.same_pair (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) (h' : Sharp a w y)
    (hs : Same K (flat v) (flat y)) :
    Same K (Sum.elim (flat u) (flat v)) (Sum.elim (flat w) (flat y)) :=
  fun P => ⟨h.specialize ha h' hs P,h'.specialize ha h hs.symm P⟩

theorem Sharp.degree (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) (h' : Sharp a w y)
    (hs : Same K (flat v) (flat y)) :
    pairDeg K (flat u) (flat v) = pairDeg K (flat w) (flat y) :=
  (h.same_pair ha h' hs).degree

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five

variable {K L M : Type} [Field K] [Field L] [Field M] {m n : ℕ}

lemma scalar_sup (f : L →+* M) (U V : Submodule L (Fin m → L)) :
    scalarSpace (U ⊔ V) f = scalarSpace U f ⊔ scalarSpace V f := by
  apply le_antisymm _ (sup_le (scalarSpace_mono _ le_sup_left) (scalarSpace_mono _ le_sup_right))
  apply span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  change f ∘ (x+y) ∈ (scalarSpace U f ⊔ scalarSpace V f : Submodule M _)
  rw [show f ∘ (x+y) = f ∘ x + f ∘ y from funext fun _ => map_add _ _ _]
  exact Submodule.add_mem _ (mem_sup_left (subset_span ⟨x,hx,rfl⟩))
    (mem_sup_right (subset_span ⟨y,hy,rfl⟩))

lemma scalar_intersection (f : L →+* M) (U V : Submodule L (Fin m → L)) :
    finrank M (scalarSpace U f ⊓ scalarSpace V f : Submodule M _) =
    finrank L (U ⊓ V : Submodule L _) := by
  have h := finrank_sup_add_finrank_inf_eq (scalarSpace U f) (scalarSpace V f)
  rw [← scalar_sup,scalarSpace_dim,scalarSpace_dim,scalarSpace_dim] at h
  exact Nat.add_left_cancel (h.trans (finrank_sup_add_finrank_inf_eq U V).symm)

lemma IsoRows.pull (f : L →+* M) {u : Fin n → Fin m → L} {a : Fin m → L}
    (h : IsoRows (f ∘ a) (fun i => f ∘ u i)) : IsoRows a u := by
  constructor
  · have he := scalarSpace_dim f (rowSpace u)
    rw [rowSpace_map,h.rank] at he
    exact linearIndependent_iff_card_eq_finrank_span.mpr ((Fintype.card_fin n).trans he)
  · intro i j
    apply f.injective
    rw [← map_B,map_zero,h.ortho]

variable [Algebra K L] [CharZero K] {a : Fin 9 → K} {u v : Fin 3 → Fin 9 → L}

lemma Sharp.even_pair (ha : ∀ i, a i ≠ 0) (h : Sharp a u v)
    (hp : IncidenceObstruction a) : Even (pairDeg K (flat u) (flat v)) := by
  rw [pairDeg_eq]
  let T := frameField K u
  let D := frameField T v
  change Even (finrank T D)
  by_contra hn
  have _ : FiniteDimensional T D :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun he => hn (by rw [he]; exact ⟨0,rfl⟩))
  let g := algebraMap D L
  have _ : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq' rfl
  let y := own T v
  have hy : IsoRows (algebraMap K D ∘ a) y := by
    apply IsoRows.pull g
    rw [show g ∘ algebraMap K D ∘ a = algebraMap K L ∘ a from
      funext fun i => (IsScalarTower.algebraMap_apply K D L _).symm]
    exact h.second
  have hl : dim K (flat y) = 7 := by
    rw [← dim_map (IsScalarTower.toAlgHom K D L)]
    exact h.base
  have hs : SmallSpace K hy.space := by
    refine ⟨frameField K y,hl.le,?_⟩
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨row_mem y i, fun j => (coord K (flat y) (i,j)).property⟩
  apply hn
  apply generic_passes ha hp h.first h.generic D hy.space hs
  rw [← scalar_intersection g, scalarSpace_comp,
    show g.comp (algebraMap T D) = algebraMap T L from
      RingHom.ext fun x => (IsScalarTower.algebraMap_apply T D L x).symm,
    rowSpace_map]
  change 2 ≤ finrank L (rowSpace u ⊓ scalarSpace (rowSpace y) g : Submodule L _)
  rw [rowSpace_map]
  exact h.meeting.ge

theorem pair_criterion (ha : ∀ i, a i ≠ 0) : IncidenceObstruction a ↔
    ∀ (M : Type) [Field M] [Algebra K M] (u v : Fin 3 → Fin 9 → M),
      Sharp a u v → Even (pairDeg K (flat u) (flat v)) := by
  refine ⟨fun h M _ _ _ _ hs => hs.even_pair ha h, fun h => (odd_criterion ha).mpr ?_⟩
  rintro ⟨M,_,_,u,v,hs,ho⟩
  have he := h M u v hs
  rw [pairDeg_eq] at he
  apply Nat.not_even_iff_odd.mpr ho
  rw [← Module.finrank_mul_finrank (frameField K u) (frameField (frameField K u) v) M]
  exact he.mul_right _

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five Cardinal

variable {K L M ι τ : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  {a : Fin 9 → K} {u v : Fin 3 → Fin 9 → L}

lemma finite_of_dim_zero [Finite ι] {x : ι → L} (h : dim K x = 0) :
    FiniteDimensional K (coords K x) := by
  have _ : Algebra.IsAlgebraic K (coords K x) := trdeg_eq_zero_iff.mp h
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := K) (coord K x i)).algHom
    (coords K x).val).isIntegral

lemma dim_swap (K : Type) [Field K] [Algebra K L] (x : ι → L) (y : τ → L) :
    dim K (Sum.elim x y) = dim K (Sum.elim y x) := by
  rw [dim,dim,coords_sup,coords_sup,sup_comm]

lemma pair_finite [Finite ι] [Finite τ] {x : ι → L} {y : τ → L}
    (h : dim K (Sum.elim x y) ≤ dim K x) :
    FiniteDimensional (coords K x) (coords (coords K x) y) := by
  apply finite_of_dim_zero
  by_contra hn
  rw [dim_pair] at h
  have hc := (add_le_add le_rfl (Cardinal.one_le_iff_ne_zero.mpr hn)).trans h
  have hf := dim_card K x
  let _ := Fintype.ofFinite ι
  rw [Cardinal.mk_fintype] at hf
  obtain ⟨n,he⟩ := Cardinal.lt_aleph0.mp (hf.trans_lt Cardinal.natCast_lt_aleph0)
  rw [he,Cardinal.natCast_add_one_le_iff] at hc
  exact lt_irrefl _ hc

def HasDegree (a : Fin 9 → K) (v : Fin 3 → Fin 9 → L) (d : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (s t : Fin 3 → Fin 9 → E),
    Sharp a s t ∧ Same K (flat v) (flat t) ∧ pairDeg K (flat s) (flat t) = d

noncomputable def incidenceNumber (a : Fin 9 → K) (v : Fin 3 → Fin 9 → L) : ℕ := by
  classical
  exact if h : ∃ d, HasDegree a v d then h.choose else 0

lemma number_cases (a : Fin 9 → K) (v : Fin 3 → Fin 9 → L) :
    HasDegree a v (incidenceNumber a v) ∨ incidenceNumber a v = 0 := by
  unfold incidenceNumber
  split
  · next h => exact Or.inl h.choose_spec
  · exact Or.inr rfl

variable [CharZero K]

lemma HasDegree.eq (ha : ∀ i, a i ≠ 0) {d r : ℕ} (h : HasDegree a v d)
    (h' : HasDegree a v r) : d = r := by
  obtain ⟨E,_,_,s,t,hs,ht,rfl⟩ := h
  obtain ⟨F,_,_,w,z,hw,hz,rfl⟩ := h'
  exact hs.degree ha hw (ht.symm.trans hz)

lemma HasDegree.number (ha : ∀ i, a i ≠ 0) {d : ℕ} (h : HasDegree a v d) :
    incidenceNumber a v = d := by
  unfold incidenceNumber
  rw [dif_pos (show ∃ d, HasDegree a v d from ⟨d,h⟩)]
  exact HasDegree.eq ha (Classical.choose_spec _) h

lemma Sharp.number (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) :
    incidenceNumber a v = pairDeg K (flat u) (flat v) :=
  HasDegree.number ha ⟨L,inferInstance,inferInstance,u,v,h,fun _ => Iff.rfl,rfl⟩

theorem number_criterion (ha : ∀ i, a i ≠ 0) : IncidenceObstruction a ↔
    ∀ (E : Type) [Field E] [Algebra K E] (w : Fin 3 → Fin 9 → E), Even (incidenceNumber a w) := by
  rw [pair_criterion ha]
  constructor
  · intro h E _ _ w
    rcases number_cases a w with ⟨F,_,_,s,t,hs,_,hd⟩ | he
    · rw [← hd]
      exact h F s t hs
    · rw [he]
      exact ⟨0,rfl⟩
  · intro h E _ _ s t hs
    rw [← hs.number ha]
    exact h _ _

end Nine.Geo

namespace Nine.Geo

open MvPolynomial IntermediateField

variable {K L M F ι τ : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K M] [Algebra K F]

lemma Same.swap {x : ι → L} {y : τ → L} {v : ι → M} {w : τ → M}
    (h : Same K (Sum.elim x y) (Sum.elim v w)) :
    Same K (Sum.elim y x) (Sum.elim w v) := by
  have e {E : Type} (x : ι → E) (y : τ → E) :
      Sum.elim y x = Sum.elim x y ∘ Sum.swap := funext fun i => by cases i <;> rfl
  rw [e x y,e v w]
  exact h.comp _

lemma generated_ext {z : ι → F} (h : coords K z = ⊤)
    {f g : F →ₐ[K] M} (he : ∀ i, f (z i) = g (z i)) : f = g := by
  have h' : f.comp (coords K z).val = g.comp (coords K z).val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact he i
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun h' (⟨x,by rw [h]; trivial⟩ : coords K z)

variable [Algebra F L] [Algebra F M] [IsScalarTower K F L] [IsScalarTower K F M]

lemma Same.include_base (K : Type) [Field K] [Algebra K F] [Algebra K L] [Algebra K M]
    [IsScalarTower K F L] [IsScalarTower K F M] (z : ι → F) {x : τ → L} {y : τ → M}
    (h : Same F x y) : Same K (Sum.elim (algebraMap F L ∘ z) x)
      (Sum.elim (algebraMap F M ∘ z) y) := by
  apply Same.swap
  intro P
  rw [← eval_fiber,← eval_fiber]
  exact h _

lemma generated_field {z : ι → F} (h : coords K z = ⊤) (x : τ → L) :
    ∀ a : F, algebraMap F L a ∈ coords K (Sum.elim (algebraMap F L ∘ z) x) := by
  intro a
  rw [coords_sup]
  apply le_sup_left (a := coords K (algebraMap F L ∘ z))
  let f := IsScalarTower.toAlgHom K F L
  change f a ∈ coords K (f ∘ z)
  rw [← coords_map,h]
  exact ⟨a,mem_top,rfl⟩

lemma Same.over_generators {z : ι → F} (hz : coords K z = ⊤)
    {x : τ → L} {y : τ → M}
    (h : Same K (Sum.elim (algebraMap F L ∘ z) x) (Sum.elim (algebraMap F M ∘ z) y)) :
    Same F x y := by
  let t := Sum.elim (algebraMap F L ∘ z) x
  let T := coords K t
  obtain ⟨f,hf⟩ := coords_embed h
  let g : F →ₐ[K] T := (IsScalarTower.toAlgHom K F L).codRestrict T.toSubalgebra
    (generated_field hz x)
  have he : f.comp g = IsScalarTower.toAlgHom K F M :=
    generated_ext hz fun i => hf (.inl i)
  let _ : Algebra F T := g.toAlgebra
  have _ : IsScalarTower F T L := IsScalarTower.of_algebraMap_eq' rfl
  let f' : T →ₐ[F] M := { f.toRingHom with commutes' := DFunLike.congr_fun he }
  let v : τ → T := coord K t ∘ Sum.inr
  have hy : y = f' ∘ v := funext fun i => (hf (.inr i)).symm
  rw [hy]
  exact (Same.embed (IsScalarTower.toAlgHom F T L) v).trans (Same.embed f' v).symm

end Nine.Geo

namespace Nine.Geo

open IntermediateField Module

variable {K L M ι τ : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

def conjugates (K : Type) [Field K] [Algebra K L] (M : Type) [Field M] [Algebra K M]
    (x : ι → L) := {y : ι → M // Same K x y}

lemma conjugate_bijection (K : Type) [Field K] [Algebra K L] (M : Type) [Field M]
    [Algebra K M] (x : ι → L) :
    Nonempty ((coords K x →ₐ[K] M) ≃ conjugates K M x) := by
  let w := coord K x
  have he := Same.embed (coords K x).val w
  let φ : (coords K x →ₐ[K] M) → conjugates K M x :=
    fun f => ⟨f ∘ w, he.trans (Same.embed f w).symm⟩
  refine ⟨Equiv.ofBijective φ ⟨?_,?_⟩⟩
  · intro f g h
    apply adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact congrFun (congrArg Subtype.val h) i
  · rintro ⟨y,hy⟩
    obtain ⟨f,hf⟩ := coords_embed hy
    exact ⟨f,Subtype.ext (funext hf)⟩

theorem conjugates_card (K : Type) [Field K] [CharZero K] [Algebra K L] (M : Type)
    [Field M] [Algebra K M] [IsAlgClosed M] (x : ι → L) [FiniteDimensional K (coords K x)] :
    Nat.card (conjugates K M x) = finrank K (coords K x) := by
  obtain ⟨e⟩ := conjugate_bijection K M x
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card]

def overPoint (K : Type) [Field K] [Algebra K L] [Algebra K M]
    (z : ι → L) (x : τ → L) (p : ι → M) :=
  {y : τ → M // Same K (Sum.elim z x) (Sum.elim p y)}

lemma overPoint_iff (K : Type) [Field K] [Algebra K L] [Algebra K M]
    (z : ι → L) [Algebra (coords K z) M] [IsScalarTower K (coords K z) M]
    (x : τ → L) (y : τ → M) :
    Same K (Sum.elim z x) (Sum.elim (algebraMap (coords K z) M ∘ coord K z) y) ↔
      Same (coords K z) x y :=
  ⟨fun h => Same.over_generators (coords_top K z) h,fun h => h.include_base K (coord K z)⟩

theorem overPoint_card [CharZero K] [IsAlgClosed M] {z : ι → L} (x : τ → L) {p : ι → M}
    (h : Same K z p) [FiniteDimensional (coords K z) (coords (coords K z) x)] :
    Nat.card (overPoint K z x p) = pairDeg K z x := by
  obtain ⟨f,hf⟩ := coords_embed h
  let T := coords K z
  let _ : Algebra T M := f.toAlgebra
  have _ : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have e : p = algebraMap T M ∘ coord K z := funext fun i => (hf i).symm
  have he : overPoint K z x p = conjugates T M x := by
    rw [e]
    exact congrArg Subtype (funext fun y => propext (overPoint_iff K z x y))
  rw [he,conjugates_card,pairDeg_eq]

end Nine.Geo

namespace Nine.Geo

open MvPolynomial IntermediateField Five

variable {K L : Type} [Field K] [Field L] [Algebra K L] {b : Fin 10 → K}

noncomputable abbrev QField (b : Fin 10 → K) :=
  QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) (radicand b) 0

def freePart {E : Type} (x : Fin 10 → E) (i : Fin 8) := x i.castSucc.castSucc

structure QuadPoint (b : Fin 10 → K) (x : Fin 10 → L) : Prop where
  one : x 9 = 1
  zero : ∑ j, algebraMap K L (b j) * x j ^ 2 = 0
  independent : AlgebraicIndependent K (freePart x)

noncomputable def qpoint (b : Fin 10 → K) : Fin 10 → QField b :=
  let R := MvPolynomial (Fin 8) K
  let F := FractionRing R
  Fin.snoc (Fin.snoc (fun i => algebraMap F (QField b) (algebraMap R F (X i)))
    QuadraticAlgebra.omega) 1

lemma qpoint_free (b : Fin 10 → K) (i : Fin 8) :
    qpoint b i.castSucc.castSucc =
      algebraMap (FractionRing (MvPolynomial (Fin 8) K)) (QField b)
        (algebraMap (MvPolynomial (Fin 8) K) _ (X i)) := by
  simp [qpoint]

lemma qpoint_omega (b : Fin 10 → K) : qpoint b 8 = QuadraticAlgebra.omega := by
  change qpoint b (Fin.last 8).castSucc = _
  simp only [qpoint,Fin.snoc_castSucc,Fin.snoc_last]

lemma qpoint_one (b : Fin 10 → K) : qpoint b 9 = 1 := by
  change qpoint b (Fin.last 9) = _
  simp only [qpoint,Fin.snoc_last]

variable [Fact (∀ r, r ^ 2 ≠ radicand b + 0*r)]

theorem generic_point (hb : ∀ i, b i ≠ 0) : QuadPoint b (qpoint b) := by
  let R := MvPolynomial (Fin 8) K
  let F := FractionRing R
  let f := algebraMap F (QField b)
  refine ⟨qpoint_one b,?_,?_⟩
  · rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    change (∑ i : Fin 8, algebraMap K (QField b) (b i.castSucc.castSucc) *
      qpoint b i.castSucc.castSucc ^ 2) + algebraMap K (QField b) (b 8) * qpoint b 8 ^ 2 +
      algebraMap K (QField b) (b 9) * qpoint b 9 ^ 2 = 0
    have h : (QuadraticAlgebra.omega : QField b) ^ 2 = f (radicand b) := by
      simpa [sq, f] using
        (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := radicand b) (b := (0 : F)))
    have ht (x : K) : algebraMap K (QField b) x = f (algebraMap K F x) := rfl
    simp only [qpoint_one,qpoint_omega,qpoint_free,h,one_pow,mul_one,ht]
    have h8 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr (hb 8)
    have hh : (∑ i : Fin 8, algebraMap K F (b i.castSucc.castSucc) *
        algebraMap R F (X i) ^ 2) + algebraMap K F (b 8) * radicand b + algebraMap K F (b 9) = 0 := by
      change _ + _ * (-algebraMap K F (b 8)⁻¹ * _) + _ = _
      rw [map_inv₀, ← mul_assoc (algebraMap K F (b 8)), mul_neg, mul_inv_cancel₀ h8]
      ring
    have e := congrArg f hh
    simp only [map_add,map_mul,map_sum,map_pow,map_zero] at e
    exact e
  · let g := (IsScalarTower.toAlgHom K F (QField b)).comp (IsScalarTower.toAlgHom K R F)
    have hi : Function.Injective g := f.injective.comp (IsFractionRing.injective R F)
    have he : freePart (qpoint b) = g ∘ X := funext (qpoint_free b)
    rw [he]
    exact (algebraicIndependent_X _ _).map' hi

end Nine.Geo

namespace Nine.Geo

open MvPolynomial IntermediateField Five
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  {b : Fin 10 → K}

lemma rational_mem (T : IntermediateField K L)
    (f : FractionRing (MvPolynomial ι K) →ₐ[K] L)
    (h : ∀ i, f (algebraMap (MvPolynomial ι K) _ (X i)) ∈ T) :
    ∀ z, f z ∈ T := by
  let R := MvPolynomial ι K
  let F := FractionRing R
  let g := f.comp (IsScalarTower.toAlgHom K R F)
  have he : Algebra.adjoin K (Set.range (X : ι → R)) ≤ T.toSubalgebra.comap g :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr h)
  rw [MvPolynomial.adjoin_range_X] at he
  have hh (P : R) : f (algebraMap R F P) ∈ T := he (show P ∈ (⊤ : Subalgebra K R) from trivial)
  intro z
  obtain ⟨P,Q,_,hz⟩ := IsFractionRing.div_surjective R z
  rw [← hz,map_div₀]
  exact T.div_mem (hh _) (hh _)

section

variable [Fact (∀ r, r ^ 2 ≠ radicand b + 0*r)]

theorem qpoint_generates :
    coords K (qpoint b) = ⊤ := by
  let R := MvPolynomial (Fin 8) K
  let F := FractionRing R
  let T := coords K (qpoint b)
  let f := IsScalarTower.toAlgHom K F (QField b)
  have hm (i) : qpoint b i ∈ T := (coord K (qpoint b) i).property
  have hf : ∀ z : F, algebraMap F (QField b) z ∈ T :=
    rational_mem T f fun i => qpoint_free b i ▸ hm i.castSucc.castSucc
  apply eq_top_iff.mpr
  rintro ⟨x,y⟩ _
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  exact T.add_mem (hf x) (T.mul_mem (hf y) (qpoint_omega b ▸ hm 8))

lemma QuadPoint.embed (hb : ∀ i, b i ≠ 0) {w : Fin 10 → L} (h : QuadPoint b w) :
    ∃ f : QField b →ₐ[K] L, f ∘ qpoint b = w := by
  let R := MvPolynomial (Fin 8) K
  let F := FractionRing R
  let e : R →ₐ[K] L := aeval (freePart w)
  have hi : Function.Injective e := h.independent
  let f : F →ₐ[K] L := IsFractionRing.liftAlgHom hi
  have hX (i : Fin 8) : f (algebraMap R F (X i)) = w i.castSucc.castSucc := by
    rw [show f = IsFractionRing.liftAlgHom hi from rfl,
      IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact aeval_X _ _
  have ha := (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hb 8)
  have hw := h.zero
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hw
  change (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * w i.castSucc.castSucc ^ 2) +
    algebraMap K L (b 8) * w 8 ^ 2 + algebraMap K L (b 9) * w 9 ^ 2 = 0 at hw
  rw [h.one,one_pow,mul_one] at hw
  have hd : w 8 * w 8 = f (radicand b) := by
    change w 8 * w 8 = f (-algebraMap K F (b 8)⁻¹ * (algebraMap K F (b 9) +
      ∑ i : Fin 8, algebraMap K F (b i.castSucc.castSucc) * (algebraMap R F (X i))^2))
    rw [map_mul, map_neg, f.commutes, map_inv₀]
    simp only [map_mul, map_add, map_pow, map_sum, f.commutes, hX]
    field_simp
    linear_combination hw
  let _ : Algebra F L := f.toAlgebra
  have _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  have root : w 8 * w 8 = radicand b • (1 : L) + (0 : F) • w 8 := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one]
    exact hd
  let g : QField b →ₐ[F] L := QuadraticAlgebra.lift ⟨w 8,root⟩
  refine ⟨g.restrictScalars K,?_⟩
  funext j
  change g (qpoint b j) = _
  cases j using Fin.lastCases with
  | last => change g (qpoint b 9) = w 9; rw [qpoint_one,map_one,h.one]
  | cast j =>
    cases j using Fin.lastCases with
    | last =>
      change g (qpoint b 8) = w 8
      rw [qpoint_omega]
      exact congrArg Subtype.val
        (QuadraticAlgebra.lift.symm_apply_apply (⟨w 8,root⟩ : {u : L //
          u * u = radicand b • (1 : L) + (0 : F) • u}))
    | cast i =>
      rw [qpoint_free,g.commutes]
      exact hX i

end

lemma QuadPoint.same [NeZero (2 : K)] (hb : ∀ i, b i ≠ 0)
    {w : Fin 10 → L} {y : Fin 10 → E} (h : QuadPoint b w) (h' : QuadPoint b y) :
    Same K w y := by
  have _ : Fact (∀ r, r ^ 2 ≠ radicand b + 0*r) := ⟨quadric_radicand_not_sq b hb⟩
  obtain ⟨f,rfl⟩ := h.embed hb
  obtain ⟨g,rfl⟩ := h'.embed hb
  exact (Same.embed f (qpoint b)).trans (Same.embed g (qpoint b)).symm

end Nine.Geo

namespace Nine.Geo

open Cardinal MvPolynomial

variable {K L M F ι τ κ : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K M] [Algebra K F]

lemma dim_reindex (K : Type) [Field K] [Algebra K L] (x : ι → L) (f : τ → ι) :
    dim K (x ∘ f) ≤ dim K x :=
  dim_le (T := coords K x) fun i => (coord K x (f i)).property

lemma dim_inject {x : ι → L} {y : τ → L}
    (h : ∀ i, ∃ j, y j = x i) (K : Type) [Field K] [Algebra K L] : dim K x ≤ dim K y := by
  choose f hf using h
  rw [← show y ∘ f = x from funext hf]
  exact dim_reindex _ _ _

lemma independent_plus_dim [Algebra F L] [IsScalarTower K F L] {x : ι → F}
    (hx : AlgebraicIndependent K x) (y : τ → L) :
    #ι + dim F y ≤ dim K (Sum.elim (algebraMap F L ∘ x) y) := by
  obtain ⟨J,f,hf,he⟩ := dim_subtuple F y
  let g := Sum.map (id : ι → ι) f ∘ (Sum.swap : J ⊕ ι → ι ⊕ J)
  have hi : AlgebraicIndependent K (Sum.elim (algebraMap F L ∘ x) y ∘ g) := by
    rw [show Sum.elim (algebraMap F L ∘ x) y ∘ g = Sum.elim (y ∘ f) (algebraMap F L ∘ x)
      from funext fun i => by cases i <;> rfl]
    exact hx.sumElim_comp hf
  have h := independent_le_dim g hi
  simpa only [Cardinal.mk_sum,Cardinal.lift_id,he,add_comm] using h

lemma full_29 [Algebra F L] [IsScalarTower K F L] {b : Fin 10 → K}
    {x : Fin 10 → F} (hx : QuadPoint b x) {u : ι → L} (hu : 21 ≤ dim F u) :
    29 ≤ dim K (Sum.elim (algebraMap F L ∘ freePart x) u) := by
  have h := independent_plus_dim hx.independent u
  rw [Cardinal.mk_fintype,Fintype.card_fin] at h
  exact le_trans (by norm_num : (29 : Cardinal) ≤ (↑(8 : ℕ) : Cardinal) + 21)
    ((add_le_add le_rfl hu).trans h)

lemma free_of_count {x : Fin 8 → L} {u : ι → L}
    (hu : dim K u ≤ 21) (h : 29 ≤ dim K (Sum.elim x u)) :
    AlgebraicIndependent (coords K u) x := by
  rw [dim_swap,dim_pair] at h
  apply independent_of_trdeg
  rw [Cardinal.mk_fintype,Fintype.card_fin]
  by_contra! he
  have hl : dim (coords K u) x ≤ (7 : ℕ) :=
    Cardinal.lt_natCast_add_one_iff.mp (by norm_num; exact he)
  have hc := h.trans (add_le_add hu hl)
  norm_num at hc

lemma free_over_copy {x : Fin 8 → M} {u : ι → L} (f : coords K u →ₐ[K] M)
    (hu : dim K u ≤ 21) (h : 29 ≤ dim K (Sum.elim x (f ∘ coord K u))) :
    let _ := f.toAlgebra
    AlgebraicIndependent (coords K u) x := by
  let T := coords K u
  let y := f ∘ coord K u
  have he : Same K y u := (Same.embed f (coord K u)).trans (Same.embed T.val (coord K u)).symm
  have hi : AlgebraicIndependent (coords K y) x := free_of_count (he.dim_eq.le.trans hu) h
  have hf : coords K y = f.fieldRange := coords_image _ f
  rw [hf] at hi
  let _ := f.toAlgebra
  let g : T →+* f.fieldRange := f.toRingHom.codRestrict _ (fun s => ⟨s,rfl⟩)
  let _ := g.toAlgebra
  have _ : IsScalarTower T f.fieldRange M := IsScalarTower.of_algebraMap_eq' rfl
  exact hi.restrictScalars g.injective

end Nine.Geo

namespace Nine.Geo

open Module Five

variable {K L M F ι τ : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K M] [Algebra K F] [Algebra F L] [Algebra F M]
  [IsScalarTower K F L] [IsScalarTower K F M] {b : Fin 10 → K}

lemma point_over [NeZero (2 : K)] {x : Fin 10 → F} (hx : QuadPoint b x)
    {T : Type} [Field T] [Algebra K T] [Algebra T L] [IsScalarTower K T L]
    (hi : AlgebraicIndependent T (algebraMap F L ∘ freePart x)) :
    QuadPoint (algebraMap K T ∘ b) (algebraMap F L ∘ x) := by
  refine ⟨by simp [hx.one],?_,hi⟩
  have h := congrArg (algebraMap F L) hx.zero
  simpa only [map_sum,map_mul,map_pow,map_zero,Function.comp_apply,
    ← IsScalarTower.algebraMap_apply] using h

variable [CharZero K] {x : Fin 10 → F}

lemma same_after_quadric (hb : ∀ i, b i ≠ 0) (hx : QuadPoint b x)
    (hgen : coords K x = ⊤) {y : ι → L} {w : ι → M} (h : Same K y w)
    (hd : dim K y ≤ 21) (hl : 21 ≤ dim F y) (hm : 21 ≤ dim F w) : Same F y w := by
  let T := coords K y
  obtain ⟨f,hf⟩ := coords_embed h
  have hi := free_of_count hd (full_29 hx hl)
  have he : w = f ∘ coord K y := funext fun i => (hf i).symm
  have high := full_29 hx hm
  rw [he] at high
  have hi' := free_over_copy f hd high
  let _ : Algebra T M := f.toAlgebra
  have _ : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have ht := QuadPoint.same (map_ne_diag (algebraMap K T) hb)
    (point_over hx hi) (point_over (T := T) hx hi')
  have h' := (ht.include_base K (coord K y)).swap
  rw [he]
  exact Same.over_generators hgen h'

lemma first_le (K : Type) [Field K] [Algebra K L] (z : ι → L) (y : τ → L) :
    dim K z ≤ dim K (Sum.elim z y) := dim_reindex K (Sum.elim z y) Sum.inl

lemma over_quadric (hb : ∀ i, b i ≠ 0) (hx : QuadPoint b x)
    (hgen : coords K x = ⊤) {z : ι → L} {y : τ → L} {p : ι → M}
    (hs : Same F z p) (hz : 21 ≤ dim F z) (hd : dim K (Sum.elim z y) ≤ 21) :
    overPoint F z y p = overPoint K z y p := by
  apply congrArg Subtype
  ext w
  constructor
  · intro h
    have hh := Same.include_base K x (show Same F (Sum.elim z y) (Sum.elim p w) from h)
    exact hh.comp Sum.inr
  · intro h
    exact same_after_quadric hb hx hgen h hd (hz.trans (first_le F z y))
      ((hz.trans hs.dim_eq.le).trans (first_le F p w))

end Nine.Geo

namespace Nine.Geo

open Module Five

variable {K L F ι τ : Type} [Field K] [Field L] [Field F]
  [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
  [CharZero K] {b : Fin 10 → K} {x : Fin 10 → F}

lemma degree_after_quadric (hb : ∀ i, b i ≠ 0) (hx : QuadPoint b x)
    (hgen : coords K x = ⊤) [Finite ι] [Finite τ] {z : ι → L} {y : τ → L}
    (hz : 21 ≤ dim F z) (hd : dim K (Sum.elim z y) ≤ 21) :
    pairDeg F z y = pairDeg K z y := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have _ : FiniteDimensional (coords K z) (coords (coords K z) y) :=
    pair_finite (hd.trans (hz.trans (dim_base _)))
  have _ : FiniteDimensional (coords F z) (coords (coords F z) y) :=
    pair_finite ((dim_base _).trans (hd.trans hz))
  let M := AlgebraicClosure L
  let f := IsScalarTower.toAlgHom F L M
  let p := f ∘ z
  have hs : Same F z p := (Same.embed f z).symm
  have ht : Same K z p := (Same.embed (IsScalarTower.toAlgHom K L M) z).symm
  rw [← overPoint_card y hs, ← overPoint_card y ht, over_quadric hb hx hgen hs hz hd]

variable {u v : Fin 3 → Fin 9 → L} {a : Fin 9 → K}

lemma Sharp.restrict (ha : ∀ i, a i ≠ 0) (h : Sharp (algebraMap K F ∘ a) u v)
    (hd : dim K (flat v) ≤ 7) : Sharp a u v := by
  have he : algebraMap F L ∘ algebraMap K F ∘ a = algebraMap K L ∘ a :=
    funext fun i => (IsScalarTower.algebraMap_apply K F L _).symm
  have hu := h.first
  have hv := h.second
  rw [he] at hu hv
  obtain ⟨p,hp⟩ := h.normalized
  have hs : SmallSpace K hv.space :=
    ⟨frameField K v,hd,(hp.defined _).mpr fun i j => (coord K (flat v) (i,j)).property⟩
  obtain ⟨hb,hf,_⟩ := small_chart ha hu h.generic.descent hs h.meeting.ge hp rfl
  exact ⟨hu,h.generic.descent,hv,h.normalized,h.meeting,hb,hf⟩

omit [CharZero K] in
lemma Sharp.pair_dim (h : Sharp a u v) :
    dim K (Sum.elim (flat u) (flat v)) = 21 := by
  rw [dim_swap,dim_pair,h.base,h.fiber]
  norm_num

theorem Sharp.stable (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hx : QuadPoint b x) (hgen : coords K x = ⊤)
    (h : Sharp (algebraMap K F ∘ a) u v) (hd : dim K (flat v) ≤ 7) :
    incidenceNumber (algebraMap K F ∘ a) v = incidenceNumber a v := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have h' := h.restrict ha hd
  have ha' := map_ne_diag (algebraMap K F) ha
  rw [h.number ha',h'.number ha]
  exact degree_after_quadric hb hx hgen (h.generic.lower ha') h'.pair_dim.le

theorem new_incidence (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hx : QuadPoint b x) (hgen : coords K x = ⊤) (hp : IncidenceObstruction a)
    (h : Sharp (algebraMap K F ∘ a) u v)
    (ho : Odd (incidenceNumber (algebraMap K F ∘ a) v)) : 8 ≤ dim K (flat v) := by
  suffices (↑(7 : ℕ) : Cardinal) + 1 ≤ dim K (flat v) by norm_num at this; exact this
  apply Cardinal.natCast_add_one_le_iff.mpr
  by_contra! hd
  rw [h.stable ha hb hx hgen hd] at ho
  exact Nat.not_even_iff_odd.mpr ho ((number_criterion ha).mp hp L v)

end Nine.Geo

namespace Nine.Geo

open Module Submodule Cardinal Five

variable {K L E ι τ κ : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {v : Fin 3 → Fin 9 → L} {p : Fin 3 → Fin 9} {a : Fin 9 → K}

lemma add_variables [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {x : ι → L} {t : τ → E} (h : AlgebraicIndependent L t) {y : κ → E}
    (hx : ∀ i, algebraMap L E (x i) ∈ coords K y) (ht : ∀ i, t i ∈ coords K y) :
    #τ + dim K x ≤ dim K y := by
  obtain ⟨J,f,hf,he⟩ := dim_subtuple K x
  let s := Sum.elim t (algebraMap L E ∘ x ∘ f)
  have hi : AlgebraicIndependent K s := hf.sumElim_comp h
  have hl : #(τ ⊕ J) ≤ dim K s := independent_le_dim id hi
  have hh : dim K s ≤ dim K y := by
    apply dim_le (T := coords K y)
    rintro (i | j)
    · exact ht i
    · exact hx (f j)
  simpa only [Cardinal.mk_sum,Cardinal.lift_id,he] using hl.trans hh

lemma mix_rows {b : Fin 9 → L} (hv : IsoRows b v) (hp : UnitRows p v)
    {c : Fin 3 → Fin 3 → L} (hc : LinearIndependent L c) :
    IsoRows b (fun i => combinations v (c i)) ∧
      rowSpace (fun i => combinations v (c i)) = rowSpace v := by
  let w (i) := combinations v (c i)
  have hi : LinearIndependent L w := by
    apply Fintype.linearIndependent_iff.mpr
    intro d hd
    apply Fintype.linearIndependent_iff.mp hc
    ext j
    have he := congrFun hd (p j)
    have hf (i) : w i (p j) = c i j := hp.pivot _ _
    simpa only [Finset.sum_apply,Pi.smul_apply,hf,Pi.zero_apply] using he
  have hw : IsoRows b w := ⟨hi,fun i j =>
    hv.space.perp _ (combinations_mem _ _) _ (combinations_mem _ _)⟩
  exact ⟨hw,eq_of_le_of_finrank_le
    (span_le.mpr (Set.range_subset_iff.mpr fun i => combinations_mem v (c i)))
    (hv.rank.le.trans hw.rank.ge)⟩

lemma free_frame (hv : IsoRows (algebraMap K L ∘ a) v) (hp : UnitRows p v) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra L M) (_ : Algebra K M) (_ : IsScalarTower K L M)
      (w : Fin 3 → Fin 9 → M), IsoRows (algebraMap K M ∘ a) w ∧
        rowSpace w = scalarSpace (rowSpace v) (algebraMap L M) ∧
        9 + dim K (flat v) ≤ dim K (flat w) := by
  obtain ⟨M,_,_,t,ht⟩ := variables_over L NineParams
  let _ : Algebra K M := Algebra.compHom M (algebraMap K L)
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  let f := algebraMap L M
  let u := extend f v
  let w (i) := combinations u (leading t i)
  obtain ⟨hw,he⟩ := mix_rows (hv.map f) (hp.map f)
    (Matrix.linearIndependent_rows_of_det_ne_zero (leading_ne ht))
  refine ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,w,hw,?_,?_⟩
  · rw [rowSpace_map]
    exact he
  · let T := frameField K w
    have hu : DefinedOver (rowSpace u) T := by
      rw [show rowSpace u = rowSpace w from he.symm]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span ⟨row_mem _ _,fun j => (coord K (flat w) (i,j)).property⟩
    have hi : AlgebraicIndependent L (fun ij : Fin 3 × Fin 3 => t (.inl ij)) :=
      ht.comp Sum.inl Sum.inl_injective
    have hm (ij : Fin 3 × Fin 3) : t (.inl ij) ∈ T := by
      obtain ⟨i,j⟩ := ij
      have h : w i (p j) = t (.inl (i,j)) := (hp.map f).pivot (leading t i) j
      exact h ▸ (show w i (p j) ∈ T from (coord K (flat w) (i,p j)).property)
    have hl := add_variables (x := flat v) (y := flat w) hi
      (fun ij => ((hp.map f).defined T).mp hu ij.1 ij.2) hm
    norm_num [Cardinal.mk_fintype] at hl
    exact hl

lemma nine_less (c : Cardinal.{0}) {n : ℕ} (h : 9 + c ≤ 9 + ↑n) : c ≤ n := by
  by_contra! hn
  obtain ⟨i,hi⟩ := Cardinal.lt_aleph0.mp
    ((le_add_self.trans h).trans_lt (by simpa using
      (Cardinal.natCast_lt_aleph0 (n := 9+n) : (↑(9+n : ℕ) : Cardinal) < Cardinal.aleph0)))
  rw [hi] at h hn
  norm_cast at h hn
  omega

theorem normalized_bound [CharZero K] (ha : ∀ i, a i ≠ 0)
    (hv : IsoRows (algebraMap K L ∘ a) v) (hp : UnitRows p v) :
    dim K (flat v) ≤ 12 := by
  obtain ⟨M,_,_,_,_,w,hw,_,hh⟩ := free_frame hv hp
  have h := nine_less (n := 12) (dim K (flat v))
    (hh.trans ((hw.upper ha).trans (by norm_num)))
  simpa using h

end Nine.Geo

namespace Nine.Geo

open IntermediateField Module Cardinal Five

variable {K L F ι τ : Type} [Field K] [Field L] [Field F] [Algebra K L]

lemma dim_mono_field {F G : IntermediateField K L} (h : F ≤ G) (y : ι → L) :
    dim G y ≤ dim F y := by
  let _ := (inclusion h).toAlgebra
  have _ : IsScalarTower F G L := IsScalarTower.of_algebraMap_eq' rfl
  exact dim_base y

variable [Algebra K F] [Algebra F L] [IsScalarTower K F L]

lemma dim_over_range (K : Type) [Field K] [Algebra K F] [Algebra K L]
    [IsScalarTower K F L] (y : ι → L) :
    dim (IsScalarTower.toAlgHom K F L).fieldRange y = dim F y := by
  let f := IsScalarTower.toAlgHom K F L
  let T := f.fieldRange
  let e := f.equivFieldRange
  apply le_antisymm
  · let _ : Algebra F T := e.toAlgHom.toAlgebra
    have _ : IsScalarTower F T L := IsScalarTower.of_algebraMap_eq' rfl
    exact dim_base y
  · let _ : Algebra T F := e.symm.toAlgHom.toAlgebra
    have _ : IsScalarTower T F L :=
      IsScalarTower.of_algebraMap_eq fun t => congrArg Subtype.val (e.apply_symm_apply t).symm
    exact dim_base y

lemma dim_with_generators {x : ι → F} (h : coords K x = ⊤) (y : τ → L) :
    dim K (Sum.elim (algebraMap F L ∘ x) y) = Algebra.trdeg K F + dim F y := by
  let f := IsScalarTower.toAlgHom K F L
  have e : coords K (f ∘ x) = f.fieldRange := by
    rw [← coords_map,h]
    ext z
    exact ⟨by rintro ⟨w,_,rfl⟩; exact ⟨w,rfl⟩,by rintro ⟨w,rfl⟩; exact ⟨w,mem_top,rfl⟩⟩
  change dim K (Sum.elim (f ∘ x) y) = _
  rw [dim_pair,dim,e,dim_over_range K,← f.equivFieldRange.trdeg_eq]

lemma dim_over_larger (K F : Type) [Field K] [Field F] [Algebra K L]
    [Algebra K F] [Algebra F L] [IsScalarTower K F L] (x : ι → L) (y : τ → L) :
    dim (coords F x) y ≤ dim (coords K x) y := by
  let D := coords F x
  let T := coords K x
  have _ : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply K F D, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have h : T ≤ (IsScalarTower.toAlgHom K D L).fieldRange :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i => ⟨coord F x i,rfl⟩)
  exact (dim_over_range (F := D) K y).ge.trans (dim_mono_field h _)

lemma quadric_dim (b : Fin 10 → K) [Fact (∀ r, r ^ 2 ≠ radicand b + 0*r)] :
    Algebra.trdeg K (QField b) = 8 := by
  let R := MvPolynomial (Fin 8) K
  let B := FractionRing R
  have _ : Algebra.IsAlgebraic R B := IsLocalization.isAlgebraic B (nonZeroDivisors R)
  have _ : Algebra.IsAlgebraic B (QField b) := Algebra.IsAlgebraic.of_finite _ _
  rw [← trdeg_add_eq K B, trdeg_eq_zero (R := B), add_zero,← trdeg_add_eq K R (A := B),
    trdeg_eq_zero (R := R), add_zero]
  simp [R,MvPolynomial.trdeg_of_isDomain]

end Nine.Geo

namespace Nine.Geo

open Module Submodule Cardinal Five

variable {K F L : Type} [Field K] [Field L] [Field F]
  [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
  {a : Fin 9 → K} {b : Fin 10 → K} {u v : Fin 3 → Fin 9 → L}

lemma nat_card_of_bound {c : Cardinal.{0}} {n : ℕ} (h : c ≤ n) : ∃ d : ℕ, c = d :=
  Cardinal.lt_aleph0.mp (h.trans_lt Cardinal.natCast_lt_aleph0)

lemma spread_arithmetic {r s t : Cardinal.{0}} (hl : 8 ≤ r) (hu : r ≤ 12)
    (he : r + 14 = 21 + s) (hf : r + t = 15) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 5 ∧ r = ↑(7+d) ∧ s = d ∧ t = ↑(8-d) := by
  obtain ⟨i,rfl⟩ := nat_card_of_bound (n := 12) (by simpa using hu)
  obtain ⟨j,rfl⟩ := nat_card_of_bound (c := s) (n := 26)
    (le_add_self.trans (he.ge.trans ((add_le_add hu le_rfl).trans (by norm_num))))
  obtain ⟨k,rfl⟩ := nat_card_of_bound (c := t) (n := 15)
    (le_add_self.trans (hf.le.trans (by norm_num)))
  norm_cast at hl hu he hf
  refine ⟨j,by omega,by omega,?_,rfl,?_⟩ <;> norm_cast <;> omega

lemma IsoRows.down {n : ℕ} {w : Fin n → Fin 9 → L}
    (h : IsoRows (algebraMap F L ∘ algebraMap K F ∘ a) w) :
    IsoRows (algebraMap K L ∘ a) w := by
  rwa [show algebraMap F L ∘ algebraMap K F ∘ a = algebraMap K L ∘ a from
    funext fun i => (IsScalarTower.algebraMap_apply K F L _).symm] at h

variable [CharZero K]

lemma Sharp.fiber_down (ha : ∀ i, a i ≠ 0) (h : Sharp (algebraMap K F ∘ a) u v) :
    dim (frameField K v) (flat u) = 14 := by
  obtain ⟨p,hp⟩ := h.normalized
  have he := incidence_bound ha (frameField K v) h.first.down h.second.rank
    ((hp.defined _).mpr fun i j => (coord K (flat v) (i,j)).property) h.meeting.ge
  exact le_antisymm he (h.fiber.ge.trans (dim_over_larger K F _ _))

theorem spread_dimensions (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    {x : Fin 10 → F} (hx : QuadPoint b x) (hgen : coords K x = ⊤) (ht : Algebra.trdeg K F = 8)
    (hp : IncidenceObstruction a) (h : Sharp (algebraMap K F ∘ a) u v)
    (ho : Odd (incidenceNumber (algebraMap K F ∘ a) v)) :
    dim K (Sum.elim (algebraMap F L ∘ x) (flat v)) = 15 ∧
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 5 ∧ dim K (flat v) = ↑(7+d) ∧
      dim (frameField K u) (flat v) = d ∧ dim (frameField K v) (algebraMap F L ∘ x) = ↑(8-d) := by
  have hdim : dim K (Sum.elim (algebraMap F L ∘ x) (flat v)) = 15 := by
    rw [dim_with_generators hgen, ht, h.base]
    norm_num
  obtain ⟨p,hpv⟩ := h.normalized
  have hmax := normalized_bound ha h.second.down hpv
  have hmin := new_incidence ha hb hx hgen hp h ho
  have hh := dim_swap K (flat v) (flat u)
  rw [dim_pair,dim_pair,h.fiber_down ha,generic_dimension ha h.first.down h.generic.descent] at hh
  refine ⟨hdim,spread_arithmetic hmin hmax hh ?_⟩
  rw [← dim_pair,dim_swap,hdim]

end Nine.Geo

namespace Nine.Geo

open Module Five
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K F M : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M] [Algebra K M]

structure Spread (a : Fin 9 → K) (b : Fin 10 → K) (x : Fin 10 → F)
    (u v : Fin 3 → Fin 9 → M) (d : ℕ) : Prop where
  point : QuadPoint b x
  generates : coords K x = ⊤
  family : Sharp (algebraMap K F ∘ a) u v
  degree : Odd (incidenceNumber (algebraMap K F ∘ a) v)
  total : dim K (Sum.elim (algebraMap F M ∘ x) (flat v)) = 15
  image : dim K (flat v) = ↑(7+d)
  overFirst : dim (frameField K u) (flat v) = d
  overSecond : dim (frameField K v) (algebraMap F M ∘ x) = ↑(8-d)

end Nine.Geo

namespace Nine.Geo

open Reduction Module Cardinal

variable {K R L k : Type} [Field K] [CommRing R] [IsDomain R] [Field L] [Field k]
  [Algebra K R] [Algebra K L] [Algebra R L] [IsScalarTower K R L] [Algebra K k]
  [IsFractionRing R L] [IsLocalRing R]

def Drops (r : R →ₐ[K] k) (T : IntermediateField K L) : Prop :=
  ∃ z : R, z ≠ 0 ∧ r z = 0 ∧ algebraMap R L z ∈ T

lemma fieldAt_strict (r : R →ₐ[K] k) (hr : Function.Surjective r)
    (T : IntermediateField K L) {n : ℕ} (ht : Algebra.trdeg K T ≤ n)
    (hd : Drops r T) : Algebra.trdeg K (fieldAt r hr T) < Algebra.trdeg K T := by
  by_contra! h
  let S := fieldAt r hr T
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K S
  have he : #s = Algebra.trdeg K S := hs.cardinalMk_eq_trdeg
  have _ : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    ((he.le.trans ((fieldAt_le r hr T).trans ht)).trans_lt Cardinal.natCast_lt_aleph0)
  let a (i : s) := i.val.val
  have ha : AlgebraicIndependent K a := hs.1.map' (f := S.val) Subtype.val_injective
  have hl (i : s) : HasLift (algebraMap R L) r.toRingHom T (a i) := i.val.property
  choose v hv hv' using hl
  let f := IsScalarTower.toAlgHom K R L
  let A := T.toSubalgebra.comap f
  let w : s → A := fun i => ⟨v i,hv i⟩
  let j : A →ₐ[K] T := (f.comp A.val).codRestrict T.toSubalgebra (fun z => z.property)
  have hj : Function.Injective j := by
    intro x y hxy
    exact Subtype.ext ((IsFractionRing.injective R L) (congrArg Subtype.val hxy))
  have hc : Algebra.trdeg K A ≤ #s := (trdeg_le_of_injective _ hj).trans (h.trans he.ge)
  have hi := injective_of_no_drop (r.comp A.val) w
    (by rw [show (r.comp A.val) ∘ w = a from funext hv']; exact ha) hc
  obtain ⟨z,hz,hz',hm⟩ := hd
  have heq : (⟨z,hm⟩ : A) = 0 := hi (hz'.trans (map_zero _).symm)
  exact hz (congrArg Subtype.val heq)

theorem fieldAt_drop (r : R →ₐ[K] k) (hr : Function.Surjective r)
    (T : IntermediateField K L) {n : ℕ} (ht : Algebra.trdeg K T ≤ ↑(n+1))
    (hd : Drops r T) : Algebra.trdeg K (fieldAt r hr T) ≤ n := by
  have h := (fieldAt_strict r hr T ht hd).trans_le ht
  rw [Nat.cast_add,Nat.cast_one,Cardinal.lt_natCast_add_one_iff] at h
  exact h

end Nine.Geo

namespace Nine.Geo

open Module Submodule

variable {S K M F : Type} [CommRing S] [Field K] [Field M] [Field F]

theorem dropped_meet [IsDomain S] [ValuationRing S] [Algebra S M] [IsFractionRing S M]
    [Algebra K S] [Algebra K M] [IsScalarTower K S M] [Algebra K F]
    (s : S →ₐ[K] F) (hs : Function.Surjective s)
    (A : Submodule M (Fin 9 → M)) {a : Fin 9 → K} (U : OGr (algebraMap K M ∘ a) 3)
    (T : IntermediateField K M) (ht : Algebra.trdeg K T ≤ 8) (hd : Drops s T)
    (hu : DefinedOver U.carrier T) (hm : 2 ≤ finrank M (A ⊓ U.carrier : Submodule M _)) :
    ∃ V : OGr (algebraMap K F ∘ a) 3, SmallSpace K V ∧
      2 ≤ finrank F (reduceSpace s.toRingHom A ⊓ V.carrier : Submodule F _) := by
  have he (x) (hx : x ∈ U.carrier) (y) (hy : y ∈ U.carrier) :
      Five.B (algebraMap S M ∘ algebraMap K S ∘ a) x y = 0 := by
    have e : algebraMap S M ∘ algebraMap K S ∘ a = algebraMap K M ∘ a :=
      funext fun i => (IsScalarTower.algebraMap_apply K S M _).symm
    rw [e]
    exact U.perp _ hx _ hy
  have hv := integral_perp s.toRingHom he
  rw [show s.toRingHom ∘ algebraMap K S ∘ a = algebraMap K F ∘ a from
    funext fun i => s.commutes _] at hv
  refine ⟨⟨reduceSpace s.toRingHom U.carrier, (reduceSpace_dim _ _).trans U.dim, hv⟩,
    ⟨fieldAt s hs T,fieldAt_drop s hs T (n := 7) (by norm_num; exact ht) hd,?_⟩,
    hm.trans (reduceSpace_meet _ _ _)⟩
  obtain ⟨p,u,h,e⟩ := integral_chart S U.carrier U.dim
  change DefinedOver (reduceSpace s.toRingHom U.carrier) (fieldAt s hs T)
  rw [← e] at hu ⊢
  rw [h.reduce, (h.map s.toRingHom).defined]
  intro i j
  exact ⟨u i j, ((h.map (algebraMap S M)).defined T).mp hu i j, rfl⟩

end Nine.Geo

namespace Nine.Geo

open Module IsLocalRing

variable {K R L k F E : Type} [Field K] [CommRing R] [Field L] [Field k] [Field F] [Field E]
  [Algebra K E] [Algebra E L]
variable [IsDomain R] [IsDiscreteValuationRing R] [Algebra R L] [IsFractionRing R L]
    [Algebra K R] [Algebra K L] [IsScalarTower K R L] [Algebra K k] [IsScalarTower K E L]

set_option maxHeartbeats 850000 in
theorem passes_drop [CharZero K] (r : R →ₐ[K] k) (hr : Function.Surjective r)
    {a : Fin 9 → K} {A : Submodule L (Fin 9 → L)} (h : Passes a (reduceSpace r.toRingHom A))
    (ht : Algebra.trdeg K E ≤ 1)
    (hd : ∃ z : R, z ≠ 0 ∧ r z = 0 ∧ ∃ y : E, algebraMap E L y = algebraMap R L z) :
    Passes (algebraMap K E ∘ a) A := by
  intro M _ _ _ _ _
  let _ : Algebra K M := Algebra.compHom M (algebraMap K E)
  have _ : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K E M, IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply E L M]
  rw [show algebraMap E M ∘ algebraMap K E ∘ a = algebraMap K M ∘ a from rfl]
  intro U hu hm
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  let _ : Algebra R M := Algebra.compHom M (algebraMap R L)
  have _ : IsScalarTower R L M := IsScalarTower.of_algebraMap_eq' rfl
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  obtain ⟨S,F,_,_,_,_,_,_,_,_,f,s,hF,hs,hf,he⟩ := Reduction.odd_place R L M ho
  obtain ⟨_,_,hodd,hsf⟩ := residue_extension r.toRingHom hr F hF
  let _ : Algebra K F := Algebra.compHom F (algebraMap K k)
  have _ : IsScalarTower K k F := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra K S := (f.comp (algebraMap K R)).toAlgebra
  have _ : IsScalarTower K S M := IsScalarTower.of_algebraMap_eq fun z => by
    change _ = algebraMap S M (f (algebraMap K R z))
    rw [hf, IsScalarTower.algebraMap_apply R L M, ← IsScalarTower.algebraMap_apply K R L,
      ← IsScalarTower.algebraMap_apply K L M]
  let s' : S →ₐ[K] F :=
    { s with
      commutes' := fun c => by
        change s (f (algebraMap K R c)) = _
        rw [he, ← hsf, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, r.commutes,
          ← IsScalarTower.algebraMap_apply] }
  obtain ⟨T,hT,hu⟩ := hu
  have _ : FaithfulSMul E T := (faithfulSMul_iff_algebraMap_injective E T).mpr
    (algebraMap E T).injective
  have hle : Algebra.trdeg K (T.restrictScalars K) ≤ 8 := by
    change Algebra.trdeg K T ≤ 8
    rw [← trdeg_add_eq K E]
    exact (add_le_add ht hT).trans (by norm_num)
  have hd' : Drops s' (T.restrictScalars K) := by
    obtain ⟨z,hz,hz',y,hy⟩ := hd
    refine ⟨f z,?_,?_,?_⟩
    · intro h0
      have hx := hf z
      rw [h0,map_zero,IsScalarTower.algebraMap_apply R L M] at hx
      exact hz ((IsFractionRing.injective R L) ((algebraMap L M).injective
        (hx.symm.trans ((map_zero _).symm.trans (congrArg _ (map_zero _).symm)))))
    · change s (f z) = 0
      rw [he, ← hsf]
      change algebraMap k F (r z) = 0
      rw [hz',map_zero]
    · rw [hf, IsScalarTower.algebraMap_apply R L M, ← hy,
        ← IsScalarTower.algebraMap_apply E L M]
      exact T.algebraMap_mem _
  obtain ⟨V,hv,hmeet⟩ := dropped_meet s' hs _ U (T.restrictScalars K) hle hd' hu hm
  have e : reduceSpace s'.toRingHom (scalarSpace A (algebraMap L M)) =
      scalarSpace (reduceSpace r.toRingHom A) (algebraMap k F) :=
    scalar_reduce f (algebraMap L M) _ _ s hf (fun z => (he z).trans (hsf z).symm) _
  rw [e] at hmeet
  exact Nat.not_even_iff_odd.mpr hodd (h F V hv hmeet)

end Nine.Geo

namespace Nine.Geo

open Module Submodule

variable {K L E M : Type} [Field K] [Field L] [Field E] [Field M] {a : Fin 9 → K}

lemma small_base (L : Type) [Field L] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] {b : Fin 9 → M} {V : OGr b 3} (h : SmallSpace K V) :
    SmallSpace L V := by
  obtain ⟨T,ht,hd⟩ := h
  obtain ⟨p,u,hp,hu⟩ := chart _ V.dim
  rw [← hu] at hd
  have he : dim K (flat u) ≤ 7 :=
    (dim_le (x := flat u) (T := T) fun ij => (hp.defined T).mp hd ij.1 ij.2).trans ht
  refine ⟨frameField L u,(dim_base (flat u)).trans he,?_⟩
  rw [← hu,hp.defined]
  exact fun i j => (coord L (flat u) (i,j)).property

lemma descend_obstruction (f : K →+* L)
    (h : IncidenceObstruction (f ∘ a)) : IncidenceObstruction a := by
  obtain ⟨B,_,_,A,hA⟩ := h
  let _ : Algebra K L := f.toAlgebra
  let _ : Algebra K B := Algebra.compHom B f
  have _ : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨B,inferInstance,inferInstance,A,?_⟩
  intro E _ _ _ _ _ V hs hm
  let _ : Algebra L E := Algebra.compHom E (algebraMap L B)
  have _ : IsScalarTower L B E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply K B E,IsScalarTower.algebraMap_apply K L B,
      ← IsScalarTower.algebraMap_apply L B E]
  have hh : Passes (f ∘ a) A.carrier := hA
  have hlev := hh E
  rw [show algebraMap L E ∘ f ∘ a = algebraMap K E ∘ a from funext fun i =>
    (IsScalarTower.algebraMap_apply K L E _).symm] at hlev
  exact hlev V (small_base L hs) hm

lemma generated_embed {ι : Type} [Algebra K L] [Algebra K M] {x : ι → L} {y : ι → M}
    (h : Same K x y) (hx : coords K x = ⊤) :
    ∃ f : L →ₐ[K] M, f ∘ x = y := by
  obtain ⟨f,hf⟩ := coords_embed h
  let g : L →ₐ[K] (coords K x) := (AlgHom.id K L).codRestrict (coords K x).toSubalgebra
    (fun _ => by rw [hx]; exact IntermediateField.mem_top)
  exact ⟨f.comp g,funext fun i => hf i⟩

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five

variable {K : Type} [Field K] [CharZero K] {a : Fin 9 → K}

set_option maxHeartbeats 600000 in
theorem add_parameter (h : IncidenceObstruction a) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (t : E), Transcendental K t ∧
      IncidenceObstruction (algebraMap K E ∘ a) := by
  obtain ⟨L,_,_,A,hA⟩ := h
  obtain ⟨u,hu,he⟩ := space_rows A
  obtain ⟨R,_,_,_,_,r,z,hz,ht⟩ := zero_param L
  obtain ⟨M,_,_,_⟩ : ∃ (M : Type) (_ : Field M) (_ : Algebra R M), IsFractionRing R M :=
    ⟨FractionRing R, inferInstance, inferInstance, inferInstance⟩
  let _ : Algebra L M := Algebra.compHom M (algebraMap L R)
  have _ : IsScalarTower L R M := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
  let _ : Algebra K M := Algebra.compHom M (algebraMap K L)
  have _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K R M := IsScalarTower.of_algebraMap_eq' rfl
  let w := extend (algebraMap L M) u
  let t : Unit → M := fun _ => algebraMap R M z
  let E := coords K t
  have hi : AlgebraicIndependent K t :=
    (show AlgebraicIndependent L t from algebraicIndependent_unique_type_iff.mpr
      ((transcendental_algebraMap_iff (IsFractionRing.injective R M)).mpr ht)).restrictScalars
        (algebraMap K L).injective
  have ht' : Transcendental K (coord K t ()) :=
    (AlgebraicIndependent.of_comp (x := coord K t) E.val hi).transcendental _
  refine ⟨E,inferInstance,inferInstance,_,ht',M,inferInstance,inferInstance,?_,?_⟩
  · have hw : IsoRows (algebraMap E M ∘ algebraMap K E ∘ a) w := by
      rw [show algebraMap E M ∘ algebraMap K E ∘ a = algebraMap L M ∘ algebraMap K L ∘ a
        from funext fun i => ((IsScalarTower.algebraMap_apply K E M _).symm.trans
          (IsScalarTower.algebraMap_apply K L M _))]
      exact hu.map _
    exact hw.space
  · let s := r.restrictScalars K
    have hs : Function.Surjective s := fun y => ⟨algebraMap L R y,r.commutes y⟩
    have hh : reduceSpace s.toRingHom (rowSpace w) = A.carrier := by
      let v := fun i => algebraMap L R ∘ u i
      have hv : (fun i => s.toRingHom ∘ v i) = u := funext fun i => funext fun j => r.commutes _
      have hr : finrank L (rowSpace (fun i => s.toRingHom ∘ v i)) = 3 := by rw [hv,hu.rank]
      have hl := (reduce_rows (M := M) s.toRingHom v hr).1
      rw [hv,he] at hl
      exact hl
    have hd : Algebra.trdeg K E ≤ 1 := (dim_card K t).trans (by norm_num [Cardinal.mk_fintype])
    change Passes (algebraMap K E ∘ a) (rowSpace w)
    apply passes_drop s hs _ hd
    · exact ⟨z,fun h0 => ht (by rw [h0]; exact isIntegral_zero.isAlgebraic),hz,coord K t (),rfl⟩
    · rw [hh]
      exact hA

end Nine.Geo

namespace Nine.Geo

open MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]

lemma independent_same {x : ι → L} {y : ι → E}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) : Same K x y := by
  intro P
  exact ⟨fun h => by rw [algebraicIndependent_iff.mp hx P h,map_zero],
    fun h => by rw [algebraicIndependent_iff.mp hy P h,map_zero]⟩

variable [CharZero K] {a : Fin 9 → K}

lemma parameters (h : IncidenceObstruction a) (n : ℕ) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (x : Fin n → M),
      AlgebraicIndependent K x ∧ IncidenceObstruction (algebraMap K M ∘ a) := by
  induction n generalizing K with
  | zero =>
    exact ⟨K,inferInstance,inferInstance,0,
      algebraicIndependent_empty_type_iff.mpr (algebraMap K K).injective,h⟩
  | succ n ih =>
    obtain ⟨B,_,_,t,ht,hb⟩ := add_parameter h
    have _ := charZero_of_injective_ringHom (algebraMap K B).injective
    obtain ⟨M,_,_,x,hx,hm⟩ := ih hb
    let _ : Algebra K M := Algebra.compHom M (algebraMap K B)
    have _ : IsScalarTower K B M := IsScalarTower.of_algebraMap_eq' rfl
    exact ⟨M,inferInstance,inferInstance,_,indep_cons ht hx,hm⟩

theorem pure_base [Finite ι] (h : IncidenceObstruction a) {x : ι → L}
    (hx : AlgebraicIndependent K x) (hgen : coords K x = ⊤) :
    IncidenceObstruction (algebraMap K L ∘ a) := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨M,_,_,y,hy,hm⟩ := parameters h (Fintype.card ι)
  obtain ⟨f,_⟩ := generated_embed (independent_same hx (hy.comp e e.injective)) hgen
  apply descend_obstruction f.toRingHom
  rw [show f.toRingHom ∘ algebraMap K L ∘ a = algebraMap K M ∘ a from
    funext fun i => f.commutes (a i)]
  exact hm

theorem pure_coords [Finite ι] (h : IncidenceObstruction a) {x : ι → L}
    (hx : AlgebraicIndependent K x) :
    IncidenceObstruction (algebraMap K (coords K x) ∘ a) :=
  pure_base h (AlgebraicIndependent.of_comp (x := coord K x) (coords K x).val hx)
    (coords_top K x)

end Nine.Geo

namespace Nine.Geo

open Polynomial
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  {α β : K}

noncomputable def binomial (α β : K) : RatFunc K :=
  algebraMap K (RatFunc K) β + algebraMap K (RatFunc K) α * RatFunc.X ^ 2

lemma binomial_nonsquare [NeZero (2 : K)] (ha : α ≠ 0) (hb : β ≠ 0) (r : RatFunc K) :
    r ^ 2 ≠ binomial α β := by
  intro h
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective K[X] r
  let f := algebraMap K[X] (RatFunc K)
  have hn := nonZeroDivisors.ne_zero hq
  have hd : f q ≠ 0 := RatFunc.algebraMap_ne_zero hn
  have hf : f (C β + C α * X^2) = binomial α β := by
    simp [f,binomial,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  apply poly_not_sq_of_quad hb ha (p := p) hn
  apply RatFunc.algebraMap_injective K
  change f _ = f _
  rw [← he,div_pow,div_eq_iff (pow_ne_zero 2 hd)] at h
  rw [map_mul,hf,map_pow,map_pow]
  exact h

lemma rat_eval {z : L} (hz : Transcendental K z) :
    ∃ f : RatFunc K →ₐ[K] L, f RatFunc.X = z := by
  have hi : Function.Injective (aeval (R := K) z) := transcendental_iff_injective.mp hz
  let f : RatFunc K →ₐ[K] L := IsFractionRing.liftAlgHom hi
  refine ⟨f,?_⟩
  rw [← RatFunc.algebraMap_X,show f = _ from rfl,
    IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact aeval_X _

structure ConicPoint (α β : K) (x : Fin 2 → L) : Prop where
  free : Transcendental K (x 0)
  root : x 1 ^ 2 = algebraMap K L β + algebraMap K L α * x 0 ^ 2

noncomputable abbrev CField (α β : K) := QuadraticAlgebra (RatFunc K) (binomial α β) 0

noncomputable def cpoint (α β : K) : Fin 2 → CField α β :=
  ![algebraMap (RatFunc K) (CField α β) RatFunc.X, QuadraticAlgebra.omega]

lemma conic_fact [NeZero (2 : K)] (ha : α ≠ 0) (hb : β ≠ 0) :
    Fact (∀ r, r^2 ≠ binomial α β + 0*r) :=
  ⟨fun r => by simpa only [zero_mul,add_zero] using binomial_nonsquare ha hb r⟩

section

variable [Fact (∀ r, r^2 ≠ binomial α β + 0*r)]

lemma ConicPoint.embed {x : Fin 2 → L} (h : ConicPoint α β x) :
    ∃ f : CField α β →ₐ[K] L, f ∘ cpoint α β = x := by
  obtain ⟨f,hf⟩ := rat_eval h.free
  let _ : Algebra (RatFunc K) L := f.toAlgebra
  have _ : IsScalarTower K (RatFunc K) L := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  have root : x 1 * x 1 = binomial α β • (1 : L) + (0 : RatFunc K) • x 1 := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one,← sq,h.root]
    change _ = f (binomial α β)
    rw [binomial,map_add,map_mul,map_pow,f.commutes,f.commutes,hf]
  let g : CField α β →ₐ[RatFunc K] L := QuadraticAlgebra.lift ⟨x 1,root⟩
  refine ⟨g.restrictScalars K,?_⟩
  funext j
  fin_cases j
  · exact (g.commutes RatFunc.X).trans hf
  · exact congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply
      (⟨x 1,root⟩ : {u : L // u * u = binomial α β • (1 : L) + (0 : RatFunc K) • u}))

end

lemma ConicPoint.same [NeZero (2 : K)] (ha : α ≠ 0) (hb : β ≠ 0)
    {x : Fin 2 → L} {y : Fin 2 → E} (h : ConicPoint α β x) (g : ConicPoint α β y) :
    Same K x y := by
  have _ := conic_fact ha hb
  obtain ⟨j,rfl⟩ := h.embed
  obtain ⟨k,rfl⟩ := g.embed
  exact (Same.embed j (cpoint α β)).trans (Same.embed k (cpoint α β)).symm

end Nine.Geo

namespace Nine.Geo

open Module Cardinal

variable {K L M F ι τ : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K M] [Algebra K F] [Algebra F L] [Algebra F M]
  [IsScalarTower K F L] [IsScalarTower K F M] {α β : K}

lemma free_constant {z : F} (hz : Transcendental K z) {y : ι → L} {n : ℕ}
    (h : dim K y ≤ n) (hf : (n : Cardinal) ≤ dim F y) :
    Transcendental (coords K y) (algebraMap F L z) := by
  let t := fun _ : Unit => z
  have hi : AlgebraicIndependent K t := algebraicIndependent_unique_type_iff.mpr hz
  have he := independent_plus_dim hi y
  rw [dim_swap,dim_pair,Cardinal.mk_fintype,Fintype.card_unit,Nat.cast_one] at he
  have hu : AlgebraicIndependent (coords K y) (algebraMap F L ∘ t) := by
    apply independent_of_trdeg
    rw [Cardinal.mk_fintype,Fintype.card_unit,Nat.cast_one]
    by_contra! ho
    change dim (coords K y) (algebraMap F L ∘ t) < 1 at ho
    rw [Cardinal.lt_one_iff.mp ho,add_zero] at he
    have hc := (add_le_add le_rfl hf).trans (he.trans h)
    rw [add_comm,Cardinal.natCast_add_one_le_iff] at hc
    exact lt_irrefl _ hc
  exact hu.transcendental ()

lemma conic_over {x : Fin 2 → F} (hx : ConicPoint α β x)
    {T : Type} [Field T] [Algebra K T] [Algebra T L] [IsScalarTower K T L]
    (ht : Transcendental T (algebraMap F L (x 0))) :
    ConicPoint (algebraMap K T α) (algebraMap K T β) (algebraMap F L ∘ x) := by
  refine ⟨ht,?_⟩
  simpa only [map_add,map_mul,map_pow,Function.comp_apply,
    ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap F L) hx.root

variable [CharZero K] {x : Fin 2 → F}

lemma same_after_conic (ha : α ≠ 0) (hb : β ≠ 0) (hx : ConicPoint α β x)
    (hgen : coords K x = ⊤) {y : ι → L} {w : ι → M} (h : Same K y w)
    {n : ℕ} (hd : dim K y ≤ n) (hl : (n : Cardinal) ≤ dim F y) (hm : (n : Cardinal) ≤ dim F w) :
    Same F y w := by
  let T := coords K y
  obtain ⟨f,hf⟩ := coords_embed h
  have hi := free_constant hx.free hd hl
  have he : w = f ∘ coord K y := funext fun i => (hf i).symm
  have hs := free_constant hx.free (h.dim_eq.ge.trans hd) hm
  rw [he,coords_image] at hs
  let _ : Algebra T M := f.toAlgebra
  have _ : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hi' : Transcendental T (algebraMap F M (x 0)) := by
    let g := f.equivFieldRange.toAlgHom
    let _ := g.toAlgebra
    have _ : IsScalarTower T f.fieldRange M := IsScalarTower.of_algebraMap_eq' rfl
    have hh : AlgebraicIndependent f.fieldRange (fun _ : Unit => algebraMap F M (x 0)) :=
      algebraicIndependent_unique_type_iff.mpr hs
    exact (hh.restrictScalars (algebraMap T f.fieldRange).injective).transcendental ()
  have hj (z : K) : algebraMap K T z ≠ 0 ↔ z ≠ 0 := map_ne_zero_iff _ (algebraMap K T).injective
  have ht := ConicPoint.same ((hj _).mpr ha) ((hj _).mpr hb)
    (conic_over hx hi) (conic_over (T := T) hx hi')
  have h' := (ht.include_base K (coord K y)).swap
  rw [he]
  exact Same.over_generators hgen h'

lemma degree_after_conic (ha : α ≠ 0) (hb : β ≠ 0) (hx : ConicPoint α β x)
    (hgen : coords K x = ⊤) [Finite ι] [Finite τ] {z : ι → L} {y : τ → L} {n : ℕ}
    (hz : (n : Cardinal) ≤ dim F z) (hd : dim K (Sum.elim z y) ≤ n) :
    pairDeg F z y = pairDeg K z y := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have _ : FiniteDimensional (coords K z) (coords (coords K z) y) :=
    pair_finite (hd.trans (hz.trans (dim_base _)))
  have _ : FiniteDimensional (coords F z) (coords (coords F z) y) :=
    pair_finite ((dim_base _).trans (hd.trans hz))
  let M := AlgebraicClosure L
  let f := IsScalarTower.toAlgHom F L M
  let p := f ∘ z
  have hs : Same F z p := (Same.embed f z).symm
  have ht : Same K z p := (Same.embed (IsScalarTower.toAlgHom K L M) z).symm
  have he : overPoint F z y p = overPoint K z y p := by
    apply congrArg Subtype
    ext w
    constructor
    · intro h
      have hh := Same.include_base K x (show Same F (Sum.elim z y) (Sum.elim p w) from h)
      exact hh.comp Sum.inr
    · intro h
      exact same_after_conic ha hb hx hgen h hd (hz.trans (first_le F z y))
        ((hz.trans hs.dim_eq.le).trans (first_le F p w))
  rw [← overPoint_card y hs, ← overPoint_card y ht, he]

end Nine.Geo

namespace Nine.Geo

open Module Submodule Five IntermediateField

variable {K L M F ι : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
  {α β : K} {x : Fin 2 → F} {a : Fin 9 → K} {u : Fin 3 → Fin 9 → L}

lemma degree_generated [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {v : ι → L} (hv : coords K v = ⊤) :
    finrank (coords K (algebraMap L M ∘ v)) M = finrank L M := by
  let f := IsScalarTower.toAlgHom K L M
  have he : coords K (algebraMap L M ∘ v) = f.fieldRange := by
    change coords K (f ∘ v) = _
    rw [← coords_map, hv]
    ext z
    exact ⟨by rintro ⟨w,_,rfl⟩; exact ⟨w,rfl⟩,by rintro ⟨w,rfl⟩; exact ⟨w,mem_top,rfl⟩⟩
  rw [he]
  exact image_degree

variable [CharZero K]

end Nine.Geo

namespace Nine.Geo

open IntermediateField Module
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L ι τ : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

lemma outside_coords {x : ι → L} (h : AlgebraicIndependent K x) {f : τ → ι}
    {i : ι} (hi : i ∉ Set.range f) : Transcendental (coords K (x ∘ f)) (x i) := by
  have hh := h.transcendental_adjoin hi
  rw [coords,Set.range_comp]
  exact hh.extendScalars _

end Nine.Geo

namespace Nine.Geo

open Five Cardinal

variable {K F M : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M] [CharZero K]
  {a : Fin 9 → K} {b : Fin 10 → K} {x : Fin 10 → F} {u v : Fin 3 → Fin 9 → M}

abbrev both (u v : Fin 3 → Fin 9 → M) := Sum.elim (flat u) (flat v)

end Nine.Geo

namespace Nine.Geo

open IntermediateField

variable {K F M ι τ : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M]

lemma coords_of_generators {x : ι → F} (hx : coords K x = ⊤) (v : τ → M) :
    (coords F v).restrictScalars K = coords K (Sum.elim (algebraMap F M ∘ x) v) := by
  let f := IsScalarTower.toAlgHom K F M
  have he : coords K (algebraMap F M ∘ x) = f.fieldRange := by
    change coords K (f ∘ x) = _
    rw [← coords_map, hx]
    ext z
    exact ⟨by rintro ⟨w,_,rfl⟩; exact ⟨w,rfl⟩,by rintro ⟨w,rfl⟩; exact ⟨w,mem_top,rfl⟩⟩
  rw [coords_sup,he]
  exact (restrictScalars_adjoin_of_algEquiv f.equivFieldRange rfl (Set.range v)).trans
    (restrictScalars_adjoin_eq_sup K _ _)

end Nine.Geo

namespace Nine.Geo

open Cardinal IntermediateField

variable {K F M ι τ : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M]

lemma independent_dim {x : ι → M} (hx : AlgebraicIndependent K x) : dim K x = #ι :=
  le_antisymm (dim_card _ _) (independent_le_dim id hx)

end Nine.Geo

namespace Nine.Geo

open Module Five IntermediateField Submodule

variable {K F M N ι τ : Type} [Field K] [Field F] [Field M] [Field N]
  [Algebra K F] [Algebra F M] [Algebra K M] [Algebra K N] [IsScalarTower K F M]

lemma generated_pair {x : ι → F} (hx : coords K x = ⊤) (v : τ → M) :
    coords K (Sum.elim (algebraMap F (coords F v) ∘ x) (coord F v)) = ⊤ := by
  rw [← coords_of_generators hx,coords_top]
  rfl

end Nine.Geo

namespace Nine.Geo

open Module Five MvPolynomial

variable {K F M N ι τ κ : Type} [Field K] [Field F] [Field M] [Field N]
  [Algebra K F] [Algebra F M] [Algebra K M] [Algebra K N] [IsScalarTower K F M]
  {a : Fin 9 → K} {α β : K} {x : Fin 2 → F} {u v : Fin 3 → Fin 9 → M}

lemma assoc_tuple {E : Type} (r : ι → E) (s : τ → E) (t : κ → E) :
    Sum.elim (Sum.elim r s) t =
      Sum.elim r (Sum.elim s t) ∘ (Equiv.sumAssoc ι τ κ) := by
  funext i
  rcases i with (i|j)|k <;> rfl

lemma dim_assoc (r : ι → M) (s : τ → M) (t : κ → M) :
    dim K (Sum.elim r (Sum.elim s t)) = dim K (Sum.elim (Sum.elim r s) t) := by
  rw [assoc_tuple]
  exact le_antisymm (dim_inject (by
    intro i
    obtain ⟨j,rfl⟩ := (Equiv.sumAssoc ι τ κ).surjective i
    exact ⟨j,rfl⟩) _) (dim_reindex _ _ _)

end Nine.Geo

namespace Nine.Curve

open IsLocalRing Module

variable {K H : Type} [Field K] [Field H] [Algebra K H]

def Over (K : Type) [Field K] [Algebra K H] (V : ValuationSubring H) : Prop :=
  ∀ c : K, algebraMap K H c ∈ V

def Simple (V : ValuationSubring H) (z : H) : Prop :=
  ∃ x : V, (x : H) = z ∧ Ideal.span {x} = maximalIdeal V

variable {V : ValuationSubring H} {z : H}

noncomputable def Over.lift (h : Over K V) : K →+* V :=
  (algebraMap K H).codRestrict V.toSubring h

noncomputable def Over.red (h : Over K V) : K →+* ResidueField V :=
  (residue V).comp h.lift

noncomputable def Over.degree (h : Over K V) : ℕ :=
  let _ := h.red.toAlgebra
  finrank K (ResidueField V)

lemma Over.tower (h : Over K V) :
    let _ := h.lift.toAlgebra
    IsScalarTower K V H := by
  let _ := h.lift.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' rfl

lemma zero_ne_top (hz : z ≠ 0) (h : z ∈ V.nonunits) : V ≠ ⊤ := by
  rintro rfl
  have hg := (ValuationSubring.mem_nonunits_iff _).mp h
  have hh := (ValuationSubring.valuation_le_one_iff _ _).mpr (ValuationSubring.mem_top z⁻¹)
  have he := mul_lt_one_of_lt_of_le hg hh
  rw [← map_mul,mul_inv_cancel₀ hz,map_one] at he
  exact lt_irrefl _ he

lemma simple_iff (x : V) : Simple V x ↔ Ideal.span {x} = maximalIdeal V := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact Subtype.ext hy ▸ h
  · exact fun h => ⟨x,rfl,h⟩

end Nine.Curve

namespace Nine.Curve

open IsLocalRing Module Ideal

variable {R C S T : Type} [CommRing R] [CommRing C] [CommRing S] [CommRing T]
  [Algebra R C] [Algebra C S] [Algebra C T]

lemma local_map_eq (e : S ≃ₐ[C] T) (p q : Ideal C)
    (h : p.map (algebraMap C S) = q.map (algebraMap C S)) :
    p.map (algebraMap C T) = q.map (algebraMap C T) := by
  have he := congrArg (Ideal.map e.toRingEquiv.toRingHom) h
  rw [Ideal.map_map,Ideal.map_map,show e.toRingEquiv.toRingHom.comp (algebraMap C S) =
    algebraMap C T from RingHom.ext e.commutes] at he
  exact he

lemma ramification_one (q : Ideal C) [q.IsPrime] [IsLocalRing S]
    [IsLocalization.AtPrime S q] (x : R) (hx : q.under R = Ideal.span {x}) :
    q.ramificationIdx R = 1 ↔
    Ideal.span {algebraMap C S (algebraMap R C x)} = maximalIdeal S := by
  let U := Localization.AtPrime q
  let e := IsLocalization.algEquiv q.primeCompl U S
  have hu := IsLocalization.AtPrime.map_eq_maximalIdeal q U
  have hs := IsLocalization.AtPrime.map_eq_maximalIdeal q S
  rw [ramificationIdx_def,ENat.toNat_eq_iff_eq_natCast,Nat.cast_one,Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom,← Ideal.isMaximal_def,IsLocalRing.isMaximal_iff]
  change (q.under R).map (algebraMap R U) = maximalIdeal U ↔ _
  rw [← hu,← hs,IsScalarTower.algebraMap_eq R C U,← Ideal.map_map,hx,
    show Ideal.span {algebraMap C S (algebraMap R C x)} =
      ((Ideal.span {x}).map (algebraMap R C)).map (algebraMap C S) by
        rw [Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]]
  exact ⟨local_map_eq e _ _,local_map_eq e.symm _ _⟩

end Nine.Curve

namespace Nine.Curve

open IsLocalRing

variable {R C S k : Type} [CommRing R] [CommRing C] [CommRing S] [Field k]

lemma quot_equiv (q : Ideal C) [q.IsMaximal] (s : C →+* k)
    (hs : ∀ c, s c = 0 ↔ c ∈ q) (hr : Function.Surjective s) :
    ∃ e : (C ⧸ q) ≃+* k, ∀ c, e (Ideal.Quotient.mk q c) = s c := by
  let _ := Ideal.Quotient.field q
  let j := Ideal.Quotient.lift q s (fun c h => (hs c).mpr h)
  have hj : Function.Surjective j := by
    intro z
    obtain ⟨c,rfl⟩ := hr z
    exact ⟨Ideal.Quotient.mk q c,rfl⟩
  exact ⟨RingEquiv.ofBijective j ⟨j.injective,hj⟩,fun _ => rfl⟩

lemma local_equiv (q : Ideal C) [q.IsMaximal] (S : Type) [CommRing S] [IsLocalRing S]
    [Algebra C S] [IsLocalization.AtPrime S q] :
    ∃ e : (C ⧸ q) ≃+* ResidueField S,
      ∀ c, e (Ideal.Quotient.mk q c) = residue S (algebraMap C S c) := by
  let s := (residue S).comp (algebraMap C S)
  have hs (c) : s c = 0 ↔ c ∈ q := by
    rw [RingHom.comp_apply,residue_eq_zero_iff]
    change c ∈ (maximalIdeal S).under C ↔ _
    rw [IsLocalization.AtPrime.under_maximalIdeal S q]
  apply quot_equiv q s hs
  let _ := Ideal.Quotient.field q
  let j := Ideal.Quotient.lift q s (fun c h => (hs c).mpr h)
  intro x
  obtain ⟨z,rfl⟩ := residue_surjective x
  obtain ⟨⟨a,d⟩,he⟩ := IsLocalization.surj q.primeCompl z
  have hd : s d ≠ 0 := fun e => d.property ((hs d).mp e)
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk q a / Ideal.Quotient.mk q d)
  refine ⟨b,?_⟩
  change j (Ideal.Quotient.mk q b) = _
  rw [hb,map_div₀]
  change s a / s d = _
  rw [div_eq_iff hd]
  exact (by simpa only [s,RingHom.comp_apply,map_mul] using congrArg (residue S) he.symm)

lemma inertia_local [Algebra R C] (p : Ideal R) [p.IsMaximal] (q : Ideal C)
    [q.IsMaximal] [q.LiesOver p] (S : Type) [CommRing S] [IsLocalRing S] [Algebra C S]
    [IsLocalization.AtPrime S q] (r : R →+* k)
    (hr : ∀ t, r t = 0 ↔ t ∈ p) (hs : Function.Surjective r)
    [Algebra k (ResidueField S)]
    (he : ∀ t, algebraMap k (ResidueField S) (r t) =
      residue S (algebraMap C S (algebraMap R C t))) :
    q.inertiaDeg R = Module.finrank k (ResidueField S) := by
  obtain ⟨i,hi⟩ := quot_equiv p r hr hs
  obtain ⟨j,hj⟩ := local_equiv q S
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q]
  apply Algebra.finrank_eq_of_equiv_equiv i j
  apply RingHom.ext
  intro x
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (congrArg (algebraMap k (ResidueField S)) (hi t)).trans
    ((he t).trans (hj (algebraMap R C t)).symm)

end Nine.Curve

namespace Nine.Curve

open Polynomial IsDedekindDomain HeightOneSpectrum IsLocalRing

variable {K H A : Type} [Field K] [Field H] [CommRing A] [IsDedekindDomain A]
  [Algebra A H] [IsFractionRing A H]

lemma prime_center (q : HeightOneSpectrum A) (z : A) :
    algebraMap A H z ∈ (valuationSubringAtPrime H q).nonunits ↔ z ∈ q.asIdeal := by
  let V := valuationSubringAtPrime H q
  change (algebraMap A V z : H) ∈ V.nonunits ↔ _
  rw [ValuationSubring.coe_mem_nonunits_iff]
  change z ∈ (maximalIdeal V).under A ↔ _
  rw [IsLocalization.AtPrime.under_maximalIdeal V q.asIdeal]

variable [Algebra K[X] A] [FaithfulSMul K[X] A]

abbrev Origin (K A : Type) [Field K] [CommRing A] [Algebra K[X] A] :=
  (idealX K).asIdeal.primesOver A

def originPrime (q : Origin K A) : HeightOneSpectrum A :=
  ⟨q.val,inferInstance,Ideal.ne_bot_of_mem_primesOver (idealX K).ne_bot q.property⟩

noncomputable abbrev branch (H : Type) [Field H] [Algebra A H] [IsFractionRing A H]
    (q : Origin K A) := valuationSubringAtPrime H (originPrime q)

lemma branch_center (q : Origin K A) (z : A) :
    algebraMap A H z ∈ (branch H q).nonunits ↔ z ∈ q.val :=
  prime_center (originPrime q) z

lemma branch_injective (H : Type) [Field H] [Algebra A H] [IsFractionRing A H] :
    Function.Injective (branch (K := K) (A := A) H) := by
  intro q r he
  apply Subtype.ext
  ext z
  rw [← branch_center (H := H),← branch_center (H := H),he]

lemma branch_polynomial (H : Type) [Field H] [Algebra A H] [IsFractionRing A H]
    [Algebra K[X] H] [IsScalarTower K[X] A H] (q : Origin K A) (P : K[X]) :
    algebraMap K[X] H P ∈ branch H q := by
  rw [IsScalarTower.algebraMap_apply K[X] A H]
  exact (algebraMap A (branch H q) (algebraMap K[X] A P)).property

variable [Algebra K H] [Algebra K[X] H] [IsScalarTower K K[X] H] [IsScalarTower K[X] A H]

lemma branch_over (q : Origin K A) : Over K (branch H q) := by
  intro c
  rw [IsScalarTower.algebraMap_apply K K[X] H]
  exact branch_polynomial H q _

omit [Algebra K H] [IsScalarTower K K[X] H] in
lemma branch_zero (q : Origin K A) :
    algebraMap K[X] H X ∈ (branch H q).nonunits := by
  rw [IsScalarTower.algebraMap_apply K[X] A H,branch_center]
  change X ∈ q.val.under K[X]
  rw [← Ideal.over_def q.val (idealX K).asIdeal,idealX_span]
  exact Ideal.subset_span (Set.mem_singleton _)

end Nine.Curve

namespace Nine.Curve

open Polynomial IsDedekindDomain HeightOneSpectrum IsLocalRing

variable {K H A : Type} [Field K] [Field H] [CommRing A] [IsDedekindDomain A]
  [Algebra A H] [IsFractionRing A H] [Algebra K[X] A] [FaithfulSMul K[X] A]
  [Algebra K[X] H] [IsScalarTower K[X] A H]

lemma branch_simple (q : Origin K A) :
    q.val.ramificationIdx K[X] = 1 ↔ Simple (branch H q) (algebraMap K[X] H X) := by
  let V := branch H q
  have _ : IsLocalization.AtPrime V q.val :=
    inferInstanceAs (IsLocalization.AtPrime V (originPrime q).asIdeal)
  rw [IsScalarTower.algebraMap_apply K[X] A H]
  exact (ramification_one (S := V) q.val X (Ideal.over_def q.val (idealX K).asIdeal).symm).trans
    (simple_iff (algebraMap A V (algebraMap K[X] A X))).symm

variable [Algebra K H] [IsScalarTower K K[X] H]

lemma branch_specialization (q : Origin K A) (P : K[X]) :
    (branch_over (H := H) q).red (constantCoeff P) =
      residue (branch H q) (algebraMap A (branch H q) (algebraMap K[X] A P)) := by
  let V := branch H q
  have _ : IsLocalization.AtPrime V q.val :=
    inferInstanceAs (IsLocalization.AtPrime V (originPrime q).asIdeal)
  let h : Over K V := branch_over q
  let f := (residue V).comp ((algebraMap A V).comp (algebraMap K[X] A))
  have he : h.red.comp constantCoeff = f := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,show constantCoeff (C c) = c by simp]
      apply congrArg (residue V)
      apply Subtype.ext
      change algebraMap K H c = algebraMap A H (algebraMap K[X] A (C c))
      rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply K K[X] H]
      rfl
    · rw [RingHom.comp_apply,show constantCoeff (X : K[X]) = 0 by simp,map_zero]
      symm
      apply (residue_eq_zero_iff _).mpr
      apply ValuationSubring.coe_mem_nonunits_iff.mp
      have hw := branch_zero (H := H) q
      rw [IsScalarTower.algebraMap_apply K[X] A H] at hw
      exact hw
  exact DFunLike.congr_fun he P

lemma branch_degree [Module.Finite K[X] A] (q : Origin K A) :
    q.val.inertiaDeg K[X] = (branch_over (H := H) q).degree := by
  let V := branch H q
  have _ : IsLocalization.AtPrime V q.val :=
    inferInstanceAs (IsLocalization.AtPrime V (originPrime q).asIdeal)
  let h : Over K V := branch_over q
  let _ := h.red.toAlgebra
  have _ : (idealX K).asIdeal.IsMaximal := (idealX K).isMaximal
  apply inertia_local (idealX K).asIdeal q.val V constantCoeff
  · intro P
    rw [← RingHom.mem_ker,ker_constantCoeff,idealX_span]
  · exact fun c => ⟨C c,by simp⟩
  · exact branch_specialization q

end Nine.Curve

namespace Nine.Curve

open Polynomial IsDedekindDomain HeightOneSpectrum IsLocalRing

variable {K H A : Type} [Field K] [Field H] [CommRing A] [IsDedekindDomain A]
  [Algebra A H] [IsFractionRing A H] [Algebra K[X] A] [FaithfulSMul K[X] A]
  [Algebra K[X] H] [IsScalarTower K[X] A H] {V : ValuationSubring H}

omit [IsDedekindDomain A] [IsFractionRing A H] [FaithfulSMul K[X] A] in
lemma integral_at [IsDomain A] [Algebra.IsIntegral K[X] A]
    (hp : ∀ P : K[X], algebraMap K[X] H P ∈ V) (a : A) : algebraMap A H a ∈ V := by
  let j := (algebraMap K[X] H).codRestrict V.toSubring hp
  let _ : Algebra K[X] V := j.toAlgebra
  have _ : IsScalarTower K[X] V H := IsScalarTower.of_algebraMap_eq' rfl
  have hi := (Algebra.IsIntegral.isIntegral (R := K[X]) a).map (IsScalarTower.toAlgHom K[X] A H)
  have hs : IsIntegral V (algebraMap A H a) := hi.tower_top
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
  rw [← hy]
  exact y.property

omit [Algebra K[X] H] [IsScalarTower K[X] A H] in
lemma branch_le (q : Origin K A) (ha : ∀ a : A, algebraMap A H a ∈ V)
    (he : ∀ a : A, algebraMap A H a ∈ V.nonunits ↔ a ∈ q.val) :
    branch H q ≤ V := by
  rintro x ⟨a,s,hs,rfl⟩
  have hn : s ∉ q.val := hs
  have hi : (algebraMap A H s)⁻¹ ∈ V := by
    have hn' := mt (he s).mp hn
    have hle := le_of_not_gt (mt (V.mem_nonunits_iff).mpr hn')
    rw [← V.valuation_le_one_iff,map_inv₀]
    exact inv_le_one_of_one_le₀ hle
  exact mul_mem (ha _) hi

variable [Algebra K H] [IsScalarTower K K[X] H]

lemma polynomial_at (h : Over K V) (hx : algebraMap K[X] H X ∈ V)
    (P : K[X]) : algebraMap K[X] H P ∈ V := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    have hc : algebraMap K[X] H (C c) ∈ V := by
      have he := h c
      rw [IsScalarTower.algebraMap_apply K K[X] H] at he
      exact he
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact mul_mem hc (pow_mem hx n)

theorem branch_surjective (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra A H] [IsFractionRing A H] [Algebra K[X] A] [FaithfulSMul K[X] A]
    [IsScalarTower K[X] A H] [Algebra.IsIntegral K[X] A]
    (h : Over K V) (hx : algebraMap K[X] H X ∈ V.nonunits) :
    ∃ q : Origin K A, branch H q = V := by
  have hp := polynomial_at h (ValuationSubring.nonunits_subset hx)
  have ha (a : A) := integral_at hp a
  let j : A →+* V := (algebraMap A H).codRestrict V.toSubring ha
  let q := (maximalIdeal V).comap j
  have he (a : A) : algebraMap A H a ∈ V.nonunits ↔ a ∈ q :=
    ValuationSubring.coe_mem_nonunits_iff (a := j a)
  have he' : algebraMap K[X] A X ∈ q := by
    rw [← he,← IsScalarTower.algebraMap_apply]
    exact hx
  have ho : q.LiesOver (idealX K).asIdeal := by
    rw [Ideal.liesOver_iff]
    exact (idealX K).isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he'))
  let w : Origin K A := ⟨q,inferInstance,ho⟩
  have hn : algebraMap K[X] H X ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] A H,
      map_ne_zero_iff _ (IsFractionRing.injective A H),
      map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] A)]
    exact X_ne_zero
  exact ⟨w,ValuationSubring.eq_of_le_of_ne_top _ (branch_le w ha he) (zero_ne_top hn hx)⟩

end Nine.Curve

namespace Nine.Curve

open Polynomial IsLocalRing Module

variable {K H : Type} [Field K] [Field H] [Algebra K H]

def ZeroFormula (K : Type) [Field K] [Algebra K H] (f : H) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → ValuationSubring H) (e d : I → ℕ),
    Function.Injective v ∧
    (∀ W, Over K W → f ∈ W.nonunits → ∃ i, v i = W) ∧
    (∀ i, ∃ h : Over K (v i), f ∈ (v i).nonunits ∧
      d i = h.degree ∧ 0 < d i ∧ 0 < e i ∧ (e i = 1 ↔ Simple (v i) f)) ∧
    ∑ i, e i * d i = n

variable [Algebra K[X] H] [IsScalarTower K K[X] H]

lemma formula_integral (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra A H] [IsFractionRing A H] [Algebra K[X] A] [FaithfulSMul K[X] A]
    [IsScalarTower K[X] A H] [Module.Finite K[X] A] :
    ZeroFormula K (algebraMap K[X] H X) (finrank K[X] A) := by
  classical
  have _ : Module.IsTorsionFree K[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (FaithfulSMul.algebraMap_injective K[X] A)
  have _ : (idealX K).asIdeal.IsMaximal := (idealX K).isMaximal
  refine ⟨Origin K A,inferInstance,branch H,fun q => q.val.ramificationIdx K[X],
    fun q => q.val.inertiaDeg K[X],branch_injective H,fun _ h hz => branch_surjective A h hz,?_,
    Ideal.sum_ramification_inertia_eq_finrank (idealX K).asIdeal A⟩
  intro q
  exact ⟨branch_over q,branch_zero q,branch_degree q,Ideal.inertiaDeg_pos _ _,
    Ideal.ramificationIdx_pos _ _,branch_simple q⟩

set_option maxHeartbeats 800000 in
theorem formula_fraction (L : Type) [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]
    [Algebra L H] [IsScalarTower K[X] L H] [FiniteDimensional L H] [Algebra.IsSeparable L H] :
    ZeroFormula K (algebraMap K[X] H X) (finrank L H) := by
  let A := integralClosure K[X] H
  have _ : Module.Finite K[X] A := IsIntegralClosure.finite K[X] L H A
  have _ : IsDedekindDomain A := integralClosure.isDedekindDomain K[X] L H
  have _ : IsFractionRing A H := IsIntegralClosure.isFractionRing_of_finite_extension K[X] L H A
  have _ : FaithfulSMul K[X] A := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    intro x y he
    apply IsFractionRing.injective K[X] L
    apply (algebraMap L H).injective
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K[X] A H, he,← IsScalarTower.algebraMap_apply])
  rw [IsFractionRing.finrank_eq K[X] L A H]
  exact formula_integral A

end Nine.Curve

namespace Nine.Curve

open IntermediateField Module Geo

variable {K H : Type} [Field K] [Field H] [Algebra K H] {f : H}

lemma parameter_inv (K : Type) [Field K] [Algebra K H] (f : H) :
    K⟮f⁻¹⟯ = K⟮f⟯ := by
  apply le_antisymm <;> rw [adjoin_le_iff,Set.singleton_subset_iff]
  · exact inv_mem (mem_adjoin_simple_self _ _)
  · change f ∈ K⟮f⁻¹⟯
    simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self K f⁻¹)

variable [CharZero K]

theorem zeros (ht : Transcendental K f) [FiniteDimensional K⟮f⟯ H] :
    ZeroFormula K f (finrank K⟮f⟯ H) := by
  let L := RatFunc K
  obtain ⟨j,hj⟩ := rat_eval ht
  let _ : Algebra L H := j.toAlgebra
  have _ : IsScalarTower K L H := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let _ : Algebra (Polynomial K) H := Algebra.compHom H (algebraMap (Polynomial K) L)
  have _ : IsScalarTower (Polynomial K) L H := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K (Polynomial K) H := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K L H,IsScalarTower.algebraMap_apply K (Polynomial K) L,
      ← IsScalarTower.algebraMap_apply]
  have hgen : coords K (fun _ : Unit => (RatFunc.X : L)) = ⊤ := by
    rw [coords,Set.range_const]
    exact RatFunc.adjoin_X
  have hd : finrank K⟮f⟯ H = finrank L H := by
    have hh := degree_generated (M := H) hgen
    rw [coords,show algebraMap L H ∘ (fun _ : Unit => RatFunc.X) = (fun _ => f) from
      funext fun _ => hj,Set.range_const] at hh
    exact hh
  have _ : FiniteDimensional L H := finite_of_finrank_pos (hd ▸ finrank_pos (R := K⟮f⟯))
  have he : algebraMap (Polynomial K) H Polynomial.X = f := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) L H,RatFunc.algebraMap_X]
    exact hj
  rw [hd]
  exact he ▸ formula_fraction (K := K) (H := H) L

theorem poles (ht : Transcendental K f) [FiniteDimensional K⟮f⟯ H] :
    ZeroFormula K f⁻¹ (finrank K⟮f⟯ H) := by
  have hi : Transcendental K f⁻¹ := fun h => ht (by simpa using h.inv)
  have _ : FiniteDimensional K⟮f⁻¹⟯ H := by rw [parameter_inv]; infer_instance
  exact (parameter_inv K f) ▸ zeros hi

end Nine.Curve

namespace Nine.Curve

open Module Finset

variable {K H : Type} [Field K] [Field H] [Algebra K H] {f : H} {n : ℕ}
  {W : ValuationSubring H}

lemma ZeroFormula.even (h : ZeroFormula K f n)
    (he : ∀ V : ValuationSubring H, ∀ h : Over K V, f ∈ V.nonunits → 0 < h.degree →
      Even h.degree) : Even n := by
  obtain ⟨I,_,v,e,d,_,_,hu,rfl⟩ := h
  apply Finset.even_sum
  intro i _
  obtain ⟨h,hf,hd,hp,_⟩ := hu i
  rw [hd] at hp ⊢
  exact (he _ h hf hp).mul_left _

lemma ZeroFormula.odd (h : ZeroFormula K f n) (hw : Over K W) (hf : f ∈ W.nonunits)
    (hd : Odd hw.degree) (hs : Simple W f)
    (he : ∀ V : ValuationSubring H, ∀ h : Over K V, f ∈ V.nonunits → 0 < h.degree → V ≠ W →
      Even h.degree) : Odd n := by
  classical
  obtain ⟨I,_,v,e,d,hi,hv,hu,rfl⟩ := h
  obtain ⟨i,rfl⟩ := hv W hw hf
  rw [← sum_erase_add _ _ (mem_univ i)]
  apply Even.add_odd
  · apply Finset.even_sum
    intro j hj
    obtain ⟨hh,hg,hde,hp,_⟩ := hu j
    rw [hde] at hp ⊢
    exact (he _ hh hg hp (hi.ne (mem_erase.mp hj).1)).mul_left _
  · obtain ⟨hh,_,hde,_,_,hsi⟩ := hu i
    rw [hsi.mpr hs,one_mul,hde]
    exact hd

end Nine.Curve

namespace Nine.Curve

open Polynomial IntermediateField Module Geo

variable {K H : Type} [Field K] [Field H] [Algebra K H] {n : ℕ}

lemma root_bound {p : K[X]} (hp : p ≠ 0) {z : H} (he : aeval z p = 0) :
    FiniteDimensional K K⟮z⟯ ∧ finrank K K⟮z⟯ ≤ p.natDegree := by
  have hi : IsIntegral K z := (show IsAlgebraic K z from ⟨p,hp,he⟩).isIntegral
  refine ⟨adjoin.finiteDimensional hi,?_⟩
  rw [adjoin.finrank hi]
  exact natDegree_le_of_dvd (minpoly.dvd K z he) hp

lemma finite_top {E : IntermediateField K H} (hg : E = ⊤) (hf : FiniteDimensional K E) :
    FiniteDimensional K H := by
  subst E
  exact FiniteDimensional.of_injective topEquiv.symm.toLinearMap topEquiv.symm.injective

lemma polynomial_in (K : Type) [Field K] [Algebra K H] (z : H) (p : K[X]) :
    aeval z p ∈ K⟮z⟯ :=
  algebra_adjoin_le_adjoin K {z} (aeval_mem_adjoin_singleton _ _)

end Nine.Curve

namespace Nine.Curve

open MvPolynomial IsLocalRing Geo

variable {K H ι τ : Type} [Field K] [Field H] [Algebra K H] {V : ValuationSubring H}

def Inside (V : ValuationSubring H) (x : ι → H) : Prop := ∀ i, x i ∈ V

variable {x : ι → H} {y : τ → H}

def Inside.lift (hx : Inside V x) (i : ι) : V := ⟨x i,hx i⟩

noncomputable def Inside.red (hx : Inside V x) := residue V ∘ hx.lift

lemma Inside.sum (hx : Inside V x) (hy : Inside V y) : Inside V (Sum.elim x y) := by
  intro i
  cases i with
  | inl i => exact hx i
  | inr i => exact hy i

lemma Inside.red_sum (hx : Inside V x) (hy : Inside V y) :
    (hx.sum hy).red = Sum.elim hx.red hy.red := by
  funext i
  cases i <;> rfl

lemma Inside.eval (h : Over K V) (hx : Inside V x) (P : MvPolynomial ι K) :
    let _ := h.red.toAlgebra
    ∃ z : V, (z : H) = aeval x P ∧ residue V z = aeval hx.red P := by
  let _ := h.lift.toAlgebra
  let _ := h.red.toAlgebra
  let i : V →ₐ[K] H := { V.subtype with commutes' := fun _ => rfl }
  let j : V →ₐ[K] ResidueField V := { residue V with commutes' := fun _ => rfl }
  refine ⟨aeval hx.lift P,?_,?_⟩
  · exact comp_aeval_apply hx.lift i P
  · exact comp_aeval_apply hx.lift j P

lemma Inside.residue_zero (h : Over K V) (hx : Inside V x) (P : MvPolynomial ι K) :
    let _ := h.red.toAlgebra
    aeval hx.red P = 0 ↔ aeval x P ∈ V.nonunits := by
  let _ := h.red.toAlgebra
  obtain ⟨z,he,hz⟩ := hx.eval h P
  dsimp only
  rw [← hz,← he,residue_eq_zero_iff,ValuationSubring.coe_mem_nonunits_iff]

end Nine.Curve

namespace Nine.Curve

open MvPolynomial Geo IsLocalRing

variable {K H M ι : Type} [Field K] [Field H] [Field M] [Algebra K H] [Algebra K M]
  {x : ι → H} {y : ι → M}

theorem specialization_place
    (h : ∀ P : MvPolynomial ι K, aeval x P = 0 → aeval y P = 0) :
    ∃ (V : ValuationSubring H) (_ : Over K V) (_ : Inside V x),
      ∀ P : MvPolynomial ι K, aeval y P = 0 → aeval x P ∈ V.nonunits := by
  let A := Algebra.adjoin K (Set.range x)
  have hr : ∀ p : MvPolynomial ι K, aeval x p ∈ A := by
    intro p
    unfold A
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  let f : MvPolynomial ι K →ₐ[K] A := (aeval x).codRestrict A hr
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    unfold A at hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨p,hp⟩ := hz
    exact ⟨p,Subtype.ext hp⟩
  let g : MvPolynomial ι K →ₐ[K] M := aeval y
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom :=
    fun p hp => h p (congrArg Subtype.val (show f p = 0 from hp))
  let l := f.liftOfSurjective hs g hk
  let I : Ideal A.toSubring := RingHom.ker l.toRingHom
  have hn : I ≠ ⊤ := by
    intro he
    have hz : l 1 = 0 := show (1 : A.toSubring) ∈ I from by rw [he]; trivial
    exact one_ne_zero ((map_one l).symm.trans hz)
  obtain ⟨V,hV,hI⟩ := Ideal.image_subset_nonunits_valuationSubring I hn
  refine ⟨V,fun c => hV (A.algebraMap_mem c),
    fun i => hV (Algebra.subset_adjoin (Set.mem_range_self i)),?_⟩
  intro P hp
  have he : l (f P) = g P := AlgHom.liftOfSurjective_apply _ _ _ _ _
  exact hI ⟨f P,he.trans hp,rfl⟩

theorem closed_place [Finite ι] [FiniteDimensional K (coords K y)]
    (h : ∀ P : MvPolynomial ι K, aeval x P = 0 → aeval y P = 0) :
    ∃ (V : ValuationSubring H) (hv : Over K V) (hx : Inside V x),
      let _ := hv.red.toAlgebra
      Same K y hx.red := by
  obtain ⟨V,hv,hx,hs⟩ := specialization_place h
  refine ⟨V,hv,hx,?_⟩
  let _ := hv.red.toAlgebra
  have he (P : MvPolynomial ι K) (hp : aeval y P = 0) : aeval hx.red P = 0 :=
    (hx.residue_zero hv P).mpr (hs P hp)
  have hd : dim K y ≤ dim K hx.red := by
    rw [dim,trdeg_eq_zero]
    exact zero_le
  exact fun P => ⟨he P,no_drop he hd P⟩

end Nine.Curve

namespace Nine.Curve

open MvPolynomial Geo Module IsLocalRing

variable {K H M ι : Type} [Field K] [Field H] [Field M] [Algebra K H] [Algebra K M]
  {n : ℕ} {V : ValuationSubring H}

lemma coord_rank {y : ι → M} {x : ι → H} (he : Same K y x) :
    finrank K (coords K y) = finrank K (coords K x) := by
  obtain ⟨f,hf⟩ := coords_embed he
  rw [← show f ∘ coord K y = x from funext hf,coords_image]
  exact f.equivFieldRange.toLinearEquiv.finrank_eq

lemma residue_rank (h : Over K V) {y : ι → M} {x : ι → H}
    (hx : Inside V x) (he : let _ := h.red.toAlgebra; Same K y hx.red)
    (hp : 0 < h.degree) : finrank K (coords K y) ≤ h.degree := by
  let _ := h.red.toAlgebra
  have _ : FiniteDimensional K (ResidueField V) := finite_of_finrank_pos hp
  rw [coord_rank (x := hx.red) he]
  exact LinearMap.finrank_le_finrank_of_injective (f := (coords K hx.red).val.toLinearMap)
    Subtype.val_injective

end Nine.Curve

namespace Nine.Curve

open Geo Module IsLocalRing IntermediateField

variable {K H M : Type} [Field K] [Field H] [Field M] [Algebra K H] [Algebra K M]
  {n : ℕ} {V : ValuationSubring H} {α β : K} {f : H}

lemma ZeroFormula.positive (h : ZeroFormula K f n) (hv : Over K V) (hf : f ∈ V.nonunits) :
    0 < hv.degree := by
  obtain ⟨I,_,v,_,d,_,hs,hu,_⟩ := h
  obtain ⟨i,rfl⟩ := hs V hv hf
  obtain ⟨_,_,he,hd,_⟩ := hu i
  exact he ▸ hd

end Nine.Curve

namespace Nine.Curve

open Geo IsLocalRing IntermediateField Cardinal

variable {K D H ι : Type} [Field K] [Field D] [Field H] [Algebra K H] [Algebra D H]
  {V : ValuationSubring H} {x : ι → H}

lemma Over.sub [Algebra K D] [IsScalarTower K D H] (hd : Over D V) : Over K V := by
  intro c
  rw [IsScalarTower.algebraMap_apply K D H]
  exact hd _

lemma Over.down {T U : IntermediateField K H} (h : Over U V) (hh : T ≤ U) : Over T V :=
  fun c => h (⟨c.val,hh c.property⟩ : U)

noncomputable def Over.res (h : Over K V) :
    let _ := h.lift.toAlgebra
    let _ := h.red.toAlgebra
    V →ₐ[K] ResidueField V := by
  let _ := h.lift.toAlgebra
  let _ := h.red.toAlgebra
  exact { residue V with commutes' := fun _ => rfl }

lemma Over.drops (h : Over K V) (T : IntermediateField K H) (ht : ¬ Over T V) :
    let _ := h.lift.toAlgebra
    let _ := h.red.toAlgebra
    Drops h.res T := by
  unfold Over at ht
  push Not at ht
  obtain ⟨z,hz⟩ := ht
  change (z : H) ∉ V at hz
  have hn : (z : H) ≠ 0 := fun he => hz (he ▸ zero_mem V)
  have he : (z : H)⁻¹ ∈ V.nonunits := (V.inv_mem_nonunits_iff).mpr (Or.inr hz)
  obtain ⟨hi,hh⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp he
  exact ⟨⟨_,hi⟩,fun h0 => inv_ne_zero hn (congrArg Subtype.val h0),
    (residue_eq_zero_iff _).mpr hh,T.inv_mem z.property⟩

lemma Inside.over_of_dim [Finite ι] (hx : Inside V x) (h : Over K V)
    (hd : let _ := h.red.toAlgebra; dim K x ≤ dim K hx.red) : Over (coords K x) V := by
  by_contra ho
  let _ := h.lift.toAlgebra
  let _ := h.red.toAlgebra
  have _ := h.tower
  let _ := Fintype.ofFinite ι
  let r : V →ₐ[K] ResidueField V := h.res
  have hr : Function.Surjective r := residue_surjective
  have hlt := fieldAt_strict r hr (coords K x) (n := Fintype.card ι)
    ((dim_card K x).trans (Cardinal.mk_fintype ι).le) (h.drops _ ho)
  have hm (i) : hx.red i ∈ fieldAt r hr (coords K x) :=
    ⟨hx.lift i,(coord K x i).property,rfl⟩
  exact hlt.not_ge (hd.trans (dim_le hm))

lemma Over.same (h : Over K V) (hx : Inside V x) (ht : Over (coords K x) V) :
    let _ := h.red.toAlgebra
    Same K x hx.red := by
  let _ := h.red.toAlgebra
  let f : coords K x →ₐ[K] ResidueField V := { ht.red with commutes' := fun _ => rfl }
  exact (Same.embed (coords K x).val (coord K x)).trans (Same.embed f (coord K x)).symm

end Nine.Curve

namespace Nine.Curve

open Geo Module IsLocalRing IntermediateField

variable {K B H ι τ : Type} [Field K] [Field B] [Field H]
  [Algebra K B] [Algebra K H] [Algebra B H] [IsScalarTower K B H]
  {V : ValuationSubring H} {p : ι → B}

lemma coords_range (hp : coords K p = ⊤) :
    coords K (algebraMap B H ∘ p) = (IsScalarTower.toAlgHom K B H).fieldRange := by
  let f := IsScalarTower.toAlgHom K B H
  change coords K (f ∘ p) = _
  rw [← coords_map,hp]
  ext z
  exact ⟨by rintro ⟨w,_,rfl⟩; exact ⟨w,rfl⟩,by rintro ⟨w,rfl⟩; exact ⟨w,mem_top,rfl⟩⟩

lemma dim_range (hp : coords K p = ⊤) :
    dim K (algebraMap B H ∘ p) = Algebra.trdeg K B := by
  rw [dim,coords_range hp,← (IsScalarTower.toAlgHom K B H).equivFieldRange.trdeg_eq]

lemma over_range (hp : coords K p = ⊤) :
    Over (coords K (algebraMap B H ∘ p)) V ↔ Over B V := by
  rw [coords_range hp]
  constructor
  · exact fun h c => h ⟨_,c,rfl⟩
  · rintro h ⟨_,c,rfl⟩
    exact h c

lemma over_of_generators (hp : coords K p = ⊤) (q : τ → H)
    (hg : coords K (Sum.elim (algebraMap B H ∘ p) q) = ⊤) : coords B q = ⊤ := by
  apply restrictScalars_injective K
  rw [coords_of_generators hp,hg]
  rfl

omit [Algebra K B] [Algebra K H] [IsScalarTower K B H] in
lemma Over.inside (h : Over B V) (p : ι → B) : Inside V (algebraMap B H ∘ p) :=
  fun _ => h _

lemma Over.residue_tower (h : Over K V) (hb : Over B V) :
    let _ := h.red.toAlgebra
    let _ := hb.red.toAlgebra
    IsScalarTower K B (ResidueField V) := by
  let _ := h.red.toAlgebra
  let _ := hb.red.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change residue V (h.lift c) = residue V (hb.lift (algebraMap K B c))
  exact congrArg (residue V) (Subtype.ext (IsScalarTower.algebraMap_apply K B H c))

omit [Algebra K B] [Algebra K H] [IsScalarTower K B H] in
lemma Over.red_inside (hb : Over B V) (p : ι → B) :
    let _ := hb.red.toAlgebra
    (hb.inside p).red = algebraMap B (ResidueField V) ∘ p := by
  let _ := hb.red.toAlgebra
  exact funext fun _ => rfl

lemma Over.res_dim (h : Over K V) (hb : Over B V) (hp : coords K p = ⊤) :
    let _ := h.red.toAlgebra
    dim K (hb.inside p).red = Algebra.trdeg K B := by
  let _ := h.red.toAlgebra
  let _ := hb.red.toAlgebra
  have _ := h.residue_tower hb
  dsimp only
  rw [hb.red_inside p,dim_range hp]

end Nine.Curve

namespace Nine.Curve

open Geo Module IntermediateField

variable {K D B H M ι τ κ : Type} [Field K] [Field D] [Field B] [Field H] [Field M]
  [Algebra K B] [Algebra K D] [Algebra K H] [Algebra D H] [Algebra B H]
  [IsScalarTower K D H] [IsScalarTower K B H]
  {p : ι → D} {r : τ → D} {w : κ ⊕ ι → B} {q : κ → H}

lemma comp_sum {A E : Type} (f : A → E) (x : ι → A) (y : τ → A) :
    f ∘ Sum.elim x y = Sum.elim (f ∘ x) (f ∘ y) := funext fun i => by cases i <;> rfl

lemma turn_generate (hd : coords K (Sum.elim p r) = ⊤) (hb : coords K w = ⊤)
    (hh : algebraMap B H ∘ w = Sum.elim q (algebraMap D H ∘ p)) (hg : coords D q = ⊤) :
    coords B (algebraMap D H ∘ r) = ⊤ := by
  apply over_of_generators hb
  rw [hh,coords_sup,coords_sup,sup_assoc,sup_comm,← coords_sup,← comp_sum,← coords_sup,
    ← coords_of_generators hd,hg]
  rfl

variable [Algebra K M] [Algebra D M] [Algebra B M]
  [IsScalarTower K D M] [IsScalarTower K B M] {x : κ → M}

lemma turn_rank (hd : coords K (Sum.elim p r) = ⊤) (hb : coords K w = ⊤)
    (hm : algebraMap B M ∘ w = Sum.elim x (algebraMap D M ∘ p))
    (hh : algebraMap B H ∘ w = Sum.elim q (algebraMap D H ∘ p))
    (he : Same D x q) (hg : coords D q = ⊤) :
    finrank B (coords B (algebraMap D M ∘ r)) = finrank B H := by
  have hs : Same B (algebraMap D M ∘ r) (algebraMap D H ∘ r) := by
    apply Same.over_generators hb
    rw [hm,hh,assoc_tuple,assoc_tuple]
    apply Same.comp
    rw [← comp_sum,← comp_sum]
    exact (he.include_base K (Sum.elim p r)).swap
  rw [coord_rank hs,turn_generate hd hb hh hg,finrank_top']

end Nine.Curve

namespace Nine.Curve

open Geo Module IsLocalRing

variable {K B H M ι : Type} [Field K] [Field B] [Field H] [Field M]
  [Algebra K B] [Algebra K H] {V : ValuationSubring H}
  {w : ι → B} {z : ι → H}

lemma Inside.congr {y : ι → H} (hx : Inside V z) (hy : Inside V y) (he : z = y) :
    hx.red = hy.red := by subst y; rfl

lemma Inside.embed [Algebra K M] [Algebra B M] [IsScalarTower K B M] [Finite ι]
    (h : Over K V) (hz : Inside V z) (hb : coords K w = ⊤)
    (hs : let _ := h.red.toAlgebra; Same K (algebraMap B M ∘ w) hz.red)
    (hd : dim K z ≤ Algebra.trdeg K B) :
    ∃ f : B →ₐ[K] H, f ∘ w = z ∧ Over (coords K z) V := by
  let _ := h.red.toAlgebra
  have hh : dim K z ≤ dim K hz.red := by
    rw [← (show Same K (algebraMap B M ∘ w) hz.red from hs).dim_eq,dim_range hb]
    exact hd
  have ho := hz.over_of_dim h hh
  have he := (h.same hz ho).symm
  have hf := (Same.embed (IsScalarTower.toAlgHom K B M) w).symm.trans
    ((show Same K (algebraMap B M ∘ w) hz.red from hs).trans he)
  obtain ⟨f,hf⟩ := generated_embed hf hb
  exact ⟨f,hf,ho⟩

variable [Algebra B H]

lemma Inside.red_eq_map (hb : Over B V) (hz : Inside V z) (he : algebraMap B H ∘ w = z) :
    let _ := hb.red.toAlgebra
    algebraMap B (ResidueField V) ∘ w = hz.red := by
  let _ := hb.red.toAlgebra
  dsimp only
  rw [← hb.red_inside w]
  exact (hb.inside w).congr hz he

end Nine.Curve

namespace Nine.Curve

open Geo Module IsLocalRing

variable {K D B H M ι τ κ : Type} [Field K] [Field D] [Field B] [Field H] [Field M]
  [Algebra K B] [Algebra K D] [Algebra K H] [Algebra D H] [IsScalarTower K D H]
  [Algebra K M] [Algebra D M] [Algebra B M] [IsScalarTower K D M] [IsScalarTower K B M]
  {p : ι → D} {r : τ → D} {w : κ ⊕ ι → B} {q : κ → H} {x : κ → M}
  {W : ValuationSubring H}

lemma turn_place [Finite ι] [Finite κ]
    (hb : coords K w = ⊤) (hm : algebraMap B M ∘ w = Sum.elim x (algebraMap D M ∘ p))
    (ho : Over D W) (hq : Inside W q)
    (he : let _ := ho.red.toAlgebra; Same D x hq.red)
    (hl : dim K (Sum.elim q (algebraMap D H ∘ p)) ≤ Algebra.trdeg K B) :
    ∃ f : B →ₐ[K] H, f ∘ w = Sum.elim q (algebraMap D H ∘ p) ∧
      Over (coords K (Sum.elim q (algebraMap D H ∘ p))) W := by
  have hk : Over K W := ho.sub
  let _ := hk.red.toAlgebra
  let _ := ho.red.toAlgebra
  have _ := hk.residue_tower ho
  refine Inside.embed (M := M) hk (hq.sum (ho.inside p)) hb ?_ hl
  dsimp only
  rw [hm,hq.red_sum (ho.inside p),ho.red_inside p]
  exact ((show Same D x hq.red from he).include_base K p).swap

variable [Algebra B H] [IsScalarTower K B H]

lemma turn_degree (hd : coords K (Sum.elim p r) = ⊤) (hb : coords K w = ⊤)
    (hm : algebraMap B M ∘ w = Sum.elim x (algebraMap D M ∘ p))
    (hh : algebraMap B H ∘ w = Sum.elim q (algebraMap D H ∘ p))
    (ho : Over D W) (hw : Over B W) (hq : Inside W q)
    (he : let _ := ho.red.toAlgebra; Same D x hq.red)
    (hg : let _ := ho.red.toAlgebra; coords D hq.red = ⊤) :
    finrank B (coords B (algebraMap D M ∘ r)) = hw.degree := by
  have hk : Over K W := ho.sub
  let _ := hk.red.toAlgebra
  let _ := ho.red.toAlgebra
  let _ := hw.red.toAlgebra
  have _ := hk.residue_tower ho
  have _ := hk.residue_tower hw
  have he' := (hq.sum (ho.inside p)).red_eq_map hw hh
  dsimp only at he'
  rw [hq.red_sum (ho.inside p),ho.red_inside p] at he'
  exact turn_rank hd hb hm he' he hg

end Nine.Curve

namespace Nine.Curve

open Geo Module IntermediateField Cardinal

variable {B H ι : Type} [Field B] [Field H] [Algebra B H]
  {V : ValuationSubring H} {f : H}

lemma Over.transcendental (h : Over B V) (hn : f ≠ 0) (hz : f ∈ V.nonunits) :
    Transcendental B f := by
  let _ := h.lift.toAlgebra
  have _ := h.tower
  intro ha
  have hi : IsIntegral V f⁻¹ := ha.inv.isIntegral.tower_top
  obtain ⟨z,hz'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hm : f⁻¹ ∈ V := hz' ▸ z.property
  have hu : (f⁻¹)⁻¹ ∈ V.nonunits := by rwa [inv_inv]
  exact ((V.inv_mem_nonunits_iff.mp hu).resolve_left (inv_ne_zero hn)) hm

lemma parameter_finite [Finite ι] {y : ι → H} (hg : coords B y = ⊤)
    (hd : Algebra.trdeg B H ≤ 1) (ht : Transcendental B f) :
    FiniteDimensional B⟮f⟯ H := by
  let z : Unit → H := fun _ => f
  have hz : AlgebraicIndependent B z := algebraicIndependent_unique_type_iff.mpr ht
  have hf : FiniteDimensional (coords B z) (coords (coords B z) y) := by
    apply pair_finite
    rw [independent_dim hz,dim,coords_sup,hg,sup_top_eq,topEquiv.trdeg_eq]
    simpa using hd
  have he : coords B z = B⟮f⟯ := by rw [coords,show z = (fun _ => f) from rfl,Set.range_const]
  rw [he] at hf
  exact finite_top (adjoin_eq_top_of_adjoin_eq_top (F := B) (E := B⟮f⟯) (K := H) hg) hf

end Nine.Curve

namespace Nine.Curve

open Geo Module IntermediateField IsLocalRing

variable {K J B D H ι τ κ : Type} [Field K] [Field J] [Field B] [Field D] [Field H]
  [Algebra K J] [Algebra K H] [Algebra J H] [IsScalarTower K J H]
  {t : τ → J} {q : κ → H} {p : ι → H}

lemma reduced_pair_dim (ht : coords K t = ⊤) (hz : dim J q = 0) (p : ι → H) :
    dim K (Sum.elim q p) ≤ dim K (Sum.elim p (algebraMap J H ∘ t)) := by
  let r := algebraMap J H ∘ t
  have hl : coords K r ≤ coords K (Sum.elim p r) := by rw [coords_sup]; exact le_sup_right
  have hm := dim_mono_field hl q
  rw [show r = algebraMap J H ∘ t from rfl,coords_range ht,dim_over_range K,hz] at hm
  have h := first_le K (Sum.elim q p) r
  rw [← dim_assoc,dim_swap K q (Sum.elim p r),dim_pair K (Sum.elim p r) q,le_antisymm hm bot_le,add_zero] at h
  exact h

variable [Algebra B H] {V : ValuationSubring H} {w : κ ⊕ ι → B}

lemma inside_parts (hh : algebraMap B H ∘ w = Sum.elim q p) (hb : Over B V) :
    Inside V q ∧ Inside V p := by
  have hu := hb.inside w
  rw [hh] at hu
  exact ⟨fun i => hu (.inl i),fun i => hu (.inr i)⟩

variable [Algebra K B] [IsScalarTower K B H] [Algebra K D] [Algebra D H]
  [IsScalarTower K D H] {z : ι ⊕ τ → D}

lemma over_pair [Finite ι] [Finite τ]
    (hb : coords K w = ⊤) (hd : coords K z = ⊤) (ht : coords K t = ⊤)
    (hbd : Algebra.trdeg K D ≤ Algebra.trdeg K B)
    (hh : algebraMap B H ∘ w = Sum.elim q p)
    (hg : algebraMap D H ∘ z = Sum.elim p (algebraMap J H ∘ t))
    (hB : Over B V) (hJ : Over J V) (hq : Inside V q)
    (hz : let _ := hJ.red.toAlgebra; dim J hq.red = 0) : Over D V := by
  have hK : Over K V := hJ.sub
  let _ := hK.red.toAlgebra
  let _ := hJ.red.toAlgebra
  have _ := hK.residue_tower hJ
  have hp := (inside_parts hh hB).2
  have hl := hK.res_dim hB hb
  dsimp only at hl
  rw [(hB.inside w).congr (hq.sum hp) hh,hq.red_sum hp] at hl
  rw [← over_range hd,hg]
  apply (hp.sum (hJ.inside t)).over_of_dim hK
  dsimp only
  rw [hp.red_sum (hJ.inside t),hJ.red_inside t,← hg,dim_range hd]
  exact hbd.trans (hl.ge.trans (reduced_pair_dim ht hz hp.red))

end Nine.Curve

namespace Nine.Curve

open Geo Module IsLocalRing Submodule

variable {K B J H : Type} [Field K] [Field B] [Field J] [Field H]
  [Algebra B H] {V : ValuationSubring H}
  {a : Fin 9 → K} {u : Fin 3 → Fin 9 → B} {v : Fin 3 → Fin 9 → J}

lemma Over.reduce_constant (h : Over B V) (hu : finrank B (rowSpace u) = 3) :
    reduceSpace (residue V) (scalarSpace (rowSpace u) (algebraMap B H)) =
      scalarSpace (rowSpace u) h.red := by
  have he := (scalarSpace_dim h.red (rowSpace u)).trans hu
  rw [rowSpace_map] at he
  rw [rowSpace_map,rowSpace_map]
  exact (reduce_rows (M := H) (residue V) (fun i => h.lift ∘ u i) he).1

variable [Algebra K B] [Algebra K J] [Algebra K H] [Algebra J H]
  [IsScalarTower K B H] [IsScalarTower K J H]

end Nine.Curve

namespace Nine.Curve

open Geo Module Submodule

variable {B J D H M : Type} [Field B] [Field J] [Field D] [Field H] [Field M]
  [Algebra B H] [Algebra J H] [Algebra D H] [Algebra B M] [Algebra J M] [Algebra D M]
  {u : Fin 3 → Fin 9 → B} {v : Fin 3 → Fin 9 → J} {p r : Grid → D}

def unpack {A : Type} (p : Grid → A) : Fin 3 → Fin 9 → A := fun i j => p (i,j)

lemma constant_space (he : algebraMap B H ∘ flat u = algebraMap D H ∘ p) :
    scalarSpace (rowSpace u) (algebraMap B H) =
      scalarSpace (rowSpace (unpack p)) (algebraMap D H) := by
  rw [rowSpace_map,rowSpace_map]
  exact congrArg rowSpace (funext fun i => funext fun j => congrFun he (i,j))

end Nine.Curve

namespace Nine.Curve

open Geo Module

variable {K B J D H : Type} [Field K] [Field B] [Field J] [Field D] [Field H]
  [Algebra K B] [Algebra K J] [Algebra K D] [Algebra J D]
variable [Algebra K H] [Algebra D H] [IsScalarTower K D H]
  {a : Fin 9 → K} {z : Fin 2 → B} {u : Fin 3 → Fin 9 → B}
  {v : Fin 3 → Fin 9 → J} {p : Grid → D} {q : Fin 2 → H}

lemma map_tower {ι : Type} [Algebra J H] (D : Type) [Field D]
    [Algebra J D] [Algebra D H] [IsScalarTower J D H] (t : ι → J) :
    algebraMap J H ∘ t = algebraMap D H ∘ algebraMap J D ∘ t :=
  funext fun _ => IsScalarTower.algebraMap_apply J D H _

end Nine.Curve

namespace Nine.Descent

open Geo Curve Five Module IntermediateField Cardinal

variable {J D M ι : Type} [Field J] [Field D] [Field M]
  [Algebra J D] [Algebra D M] [Algebra J M] [IsScalarTower J D M]
  {a : Fin 9 → J} {v : Fin 3 → Fin 9 → J} {p : Fin 3 → Fin 9 → D}

lemma finite_coordinates {x : ι → M} [Finite ι] [FiniteDimensional J (coords J x)] :
    FiniteDimensional D (coords D x) := by
  apply finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := J) (coord J x i)).algHom
    (coords J x).val).isIntegral.tower_top

lemma fiber_change {E : Type} [Field E] [Algebra J E] [Algebra E M] [IsScalarTower J E M]
    (h : InFiber a v p) :
    InFiber (algebraMap J E ∘ a) (extend (algebraMap J E) v) (extend (algebraMap D M) p) := by
  have ha : algebraMap E M ∘ algebraMap J E ∘ a = algebraMap D M ∘ algebraMap J D ∘ a :=
    funext fun i => by simp only [Function.comp_apply,← IsScalarTower.algebraMap_apply]
  have hv : extend (algebraMap E M) (extend (algebraMap J E) v) =
      extend (algebraMap D M) (extend (algebraMap J D) v) := by
    ext i j
    simp only [extend,Function.comp_apply,← IsScalarTower.algebraMap_apply]
  constructor
  · rw [ha]
    exact h.1.map _
  · rw [hv]
    have he := scalar_intersection (algebraMap D M) (rowSpace p)
      (rowSpace (extend (algebraMap J D) v))
    rw [rowSpace_map,rowSpace_map] at he
    exact h.2.trans he.ge

lemma fiber_size (hp : coords J (flat p) = ⊤) (hd : Algebra.trdeg J D = 14)
    (x : ι → M) [FiniteDimensional J (coords J x)] :
    14 ≤ dim (coords J x) (flat (extend (algebraMap D M) p)) := by
  have hl := first_le J (algebraMap D M ∘ flat p) x
  have he : dim J x = 0 := trdeg_eq_zero
  rw [dim_range hp,hd,dim_swap,dim_pair,he,zero_add] at hl
  exact hl

lemma fiber_open [CharZero J] (ha : ∀ i, a i ≠ 0) (hv : IsoRows a v)
    (h : InFiber a v p) (hp : coords J (flat p) = ⊤) (hd : Algebra.trdeg J D = 14)
    (x : ι → M) [FiniteDimensional J (coords J x)] :
    InOpen (algebraMap J (coords J x) ∘ a) (extend (algebraMap J (coords J x)) v)
      (extend (algebraMap D M) p) :=
  by
  have _ := charZero_of_injective_ringHom (algebraMap J (coords J x)).injective
  exact (fiber_change h).open_of_full (map_ne_diag _ ha) (hv.map _) (fiber_size hp hd x)

end Nine.Descent

namespace Nine.Descent

open Geo Curve Five Module MvPolynomial

variable {J D M N ι : Type} [Field J] [Field D] [Field M] [Field N]
  [Algebra J D] [Algebra D M] [Algebra J M] [IsScalarTower J D M]
  [Algebra D N] [Algebra J N] [IsScalarTower J D N]
  {a : Fin 9 → J} {v : Fin 3 → Fin 9 → J} {p : Fin 3 → Fin 9 → D}
  {x : ι → M} {y : ι → N}

structure FullFiber (a : Fin 9 → J) (v : Fin 3 → Fin 9 → J) (p : Fin 3 → Fin 9 → D) : Prop where
  diag : ∀ i, a i ≠ 0
  iso : IsoRows a v
  normal : ∃ r, UnitRows r v
  meets : InFiber a v p
  generated : coords J (flat p) = ⊤
  size : Algebra.trdeg J D = 14

variable [CharZero J] [Finite ι] (h : FullFiber a v p)

include h

lemma FullFiber.transfer [FiniteDimensional J (coords J x)] (hs : Same J x y)
    (P : MvPolynomial (Grid ⊕ ι) J)
    (he : aeval (Sum.elim (algebraMap D M ∘ flat p) x) P = 0) :
    aeval (Sum.elim (algebraMap D N ∘ flat p) y) P = 0 := by
  let E := coords J x
  have _ := charZero_of_injective_ringHom (algebraMap J E).injective
  have _ := finite_of_dim_zero (x := y) (K := J) (hs.dim_eq.symm.trans trdeg_eq_zero)
  obtain ⟨f,hf⟩ := coords_embed hs
  let _ : Algebra E N := f.toAlgebra
  have _ : IsScalarTower J E N := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨r,hr⟩ := h.normal
  have hg := (generic_fiber (map_ne_diag (algebraMap J E) h.diag) (h.iso.map _)
    (hr.map _) (fiber_change h.meets) (fiber_size h.generated h.size x)).2
  have hi : InOpen (algebraMap J E ∘ a) (extend (algebraMap J E) v)
      (extend (algebraMap D N) p) := by
    refine ⟨fiber_change h.meets,?_⟩
    have hi := (fiber_open h.diag h.iso h.meets h.generated h.size y).2
    unfold extend at hi ⊢
    simp only [Function.comp_def,← IsScalarTower.algebraMap_apply] at hi ⊢
    exact hi
  have hP : aeval (flat (extend (algebraMap D M) p)) (fiberPolynomial (coord J x) P) = 0 := by
    rw [eval_fiber]
    exact he
  have hh := hg _ hP N _ hi
  rw [eval_fiber,show algebraMap E N ∘ coord J x = y from funext hf] at hh
  exact hh

theorem FullFiber.degree (x : ι → M) [FiniteDimensional J (coords J x)] :
    finrank D (coords D x) = finrank J (coords J x) := by
  have _ := charZero_of_injective_ringHom (algebraMap J D).injective
  have _ := finite_coordinates (J := J) (D := D) (x := x)
  let N := AlgebraicClosure M
  have he : conjugates D N x = conjugates J N x := by
    apply congrArg Subtype
    ext y
    constructor
    · intro hs P
      simpa only [aeval_map_algebraMap] using hs (MvPolynomial.map (algebraMap J D) P)
    · intro hs
      have _ := finite_of_dim_zero (x := y) (K := J) (hs.dim_eq.symm.trans trdeg_eq_zero)
      exact Same.over_generators h.generated
        (fun P => ⟨h.transfer hs P,h.transfer hs.symm P⟩)
  rw [← conjugates_card D N,← conjugates_card J N,he]

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Finset IsLocalRing IntermediateField

variable {J M H ι : Type} [Field J] [Field M] [Field H]
  [Algebra J H] [Algebra J M] {n m : ℕ} {f : H} {W : ValuationSubring H}

theorem large_zero (h : ZeroFormula J f n) (hw : Over J W) (hf : f ∈ W.nonunits)
    (hd : m ≤ hw.degree) (hn : n < 2*m) :
    Simple W f ∧ hw.degree ≤ n ∧
    ∀ V : ValuationSubring H, ∀ hv : Over J V, f ∈ V.nonunits → V ≠ W → hv.degree < m := by
  classical
  obtain ⟨I,_,v,e,d,_,hs,hu,ht⟩ := h
  obtain ⟨i,rfl⟩ := hs W hw hf
  obtain ⟨hi,_,he,_,hei,hsi⟩ := hu i
  rw [← he] at hd ⊢
  have hsum := sum_erase_add univ (fun j => e j * d j) (mem_univ i)
  rw [ht] at hsum
  have h1 : e i = 1 := by
    by_contra hn'
    have hm := Nat.mul_le_mul (show 2 ≤ e i by omega) hd
    omega
  rw [h1,one_mul] at hsum
  refine ⟨hsi.mp h1,by omega,?_⟩
  intro V hv hg hj
  obtain ⟨j,rfl⟩ := hs V hv hg
  have hm : j ∈ univ.erase i :=
    mem_erase.mpr ⟨fun he => hj (congrArg v he),mem_univ _⟩
  have hh := single_le_sum (f := fun k => e k * d k) (fun _ _ => Nat.zero_le _) hm
  obtain ⟨_,_,he',_,hp,_⟩ := hu j
  rw [← he']
  have hl : d j ≤ e j * d j := Nat.le_mul_of_pos_left _ hp
  omega

lemma large_generated {y : ι → M} {x : ι → H}
    (hw : Over J W) (hx : Inside W x) (he : let _ := hw.red.toAlgebra; Same J y hx.red)
    (hp : 0 < hw.degree) (hd : hw.degree < 2 * finrank J (coords J y)) :
    let _ := hw.red.toAlgebra
    coords J hx.red = ⊤ := by
  let _ := hw.red.toAlgebra
  let T := coords J hx.red
  have hn : finrank J (ResidueField W) < 2 * finrank J T := by
    rw [coord_rank (x := hx.red) he] at hd
    exact hd
  have hm : 0 < finrank J (ResidueField W) := hp
  rw [← finrank_mul_finrank J T] at hm hn
  apply finrank_eq_one_iff_eq_top.mp
  by_contra hs
  have hl : 2 ≤ finrank T (ResidueField W) := by
    have := Nat.pos_of_mul_pos_left hm
    change finrank T (ResidueField W) ≠ 1 at hs
    omega
  rw [mul_comm] at hn
  exact hn.not_ge (Nat.mul_le_mul_right _ hl)

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Polynomial

variable {J M ι : Type} [Field J] [Field M] [Algebra J M] [Fintype ι]
  {b : ι → J} {c : J} {x : ι → M} {P : ι → J[X]} {m : ℕ}

def On (b : ι → J) (c : J) (x : ι → M) : Prop :=
  ∑ i, algebraMap J M (b i) * x i ^ 2 = algebraMap J M c

def NoPoint (b : ι → J) (c : J) : Prop := ∀ y : ι → J, ¬ On b c y

noncomputable def defect (b : ι → J) (c : J) (P : ι → J[X]) : J[X] :=
  (∑ i, C (b i) * (P i) ^ 2) - C c

lemma defect_value (b : ι → J) (c : J) (P : ι → J[X]) (t : M) :
    aeval t (defect b c P) =
      (∑ i, algebraMap J M (b i) * (aeval t (P i)) ^ 2) - algebraMap J M c := by
  simp only [defect,map_sub,map_sum,map_mul,map_pow,aeval_C]

lemma defect_zero (t : M) :
    aeval t (defect b c P) = 0 ↔ On b c (aeval t ∘ P) := by
  rw [defect_value,sub_eq_zero]
  rfl

lemma NoPoint.defect_ne (hn : NoPoint b c) (P : ι → J[X]) : defect b c P ≠ 0 := by
  intro h
  apply hn (aeval (0 : J) ∘ P)
  rw [← defect_zero,h,map_zero]

lemma path_degree (b : ι → J) (c : J) (hm : 0 < m) (hp : ∀ i, (P i).natDegree < m) :
    (defect b c P).natDegree < 2*m := by
  rw [defect,natDegree_sub_C]
  apply lt_of_le_of_lt (natDegree_sum_le _ _) _
  apply (Finset.sup_lt_iff (s := Finset.univ) (f := fun i => (C (b i) * P i ^ 2).natDegree) (by omega : 0 < 2*m)).mpr
  intro i _
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _) _
  rw [natDegree_pow]
  exact Nat.mul_lt_mul_of_pos_left (hp i) (by decide)

omit [Fintype ι] in
lemma polynomial_path [CharZero J] (x : ι → M) [FiniteDimensional J (coords J x)] :
    ∃ (t : M) (P : ι → J[X]), x = aeval t ∘ P ∧
      ∀ i, (P i).natDegree < finrank J (coords J x) := by
  let E := coords J x
  let e := Field.powerBasisOfFiniteOfSeparable J E
  choose P hp he using fun i => e.exists_eq_aeval (coord J x i)
  refine ⟨E.val e.gen,P,?_,fun i => (hp i).trans_eq e.finrank.symm⟩
  funext i
  have h := congrArg E.val (he i)
  rw [← aeval_algHom_apply] at h
  exact h

lemma moving_entry (hn : NoPoint b c) {t : M} (hx : On b c (aeval t ∘ P)) :
    ∃ i, 0 < (P i).natDegree := by
  by_contra! hc
  let d := ∑ i, b i * (P i).coeff 0 ^ 2
  have h : defect b c P = C (d-c) := by
    have hp (i) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hc i))
    unfold defect
    rw [funext hp]
    simp only [d,map_sum,map_sub,map_mul,map_pow]
  have he := (defect_zero t).mpr hx
  rw [h,aeval_C] at he
  apply hn.defect_ne P
  rw [h,(map_eq_zero_iff _ (algebraMap J M).injective).mp he,map_zero]

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Polynomial

variable {J H ι : Type} [Field J] [Field H] [Algebra J H] [Fintype ι] [DecidableEq ι]
  {b : ι → J} {c : J} {P : ι → J[X]} {j : ι} {t f : H}

def correct (x : ι → H) (j : ι) (f : H) (i : ι) : H := x i + if i = j then f else 0

def Corrects (a : J) (p g : J[X]) (t f : H) : Prop :=
  aeval t g + algebraMap J H a * (2 * aeval t p + f) * f = 0

lemma corrected (h : Corrects (b j) (P j) (defect b c P) t f) :
    On b c (correct (aeval t ∘ P) j f) := by
  let A (i : ι) := algebraMap J H (b i) * (aeval t (P i)) ^ 2
  let e := algebraMap J H (b j) * (2 * aeval t (P j) + f) * f
  have he (i) : algebraMap J H (b i) * (correct (aeval t ∘ P) j f i) ^ 2 =
      A i + if i = j then e else 0 := by
    by_cases hi : i = j
    · subst i
      simp [correct,A,e]
      ring
    · simp [correct,A,hi]
  unfold On
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Corrects,defect_value] at h
  change (∑ i, A i) - algebraMap J H c + e = 0 at h
  linear_combination h

omit [Fintype ι] [DecidableEq ι] in
lemma corrects_iff {a : J} {p g : J[X]} (ha : a ≠ 0) :
    Corrects a p g t f ↔ (aeval t p + f)^2 = (aeval t p)^2 - aeval t g / algebraMap J H a := by
  have hne := (map_ne_zero_iff _ (algebraMap J H).injective).mpr ha
  rw [Corrects,eq_sub_iff_add_eq]
  field_simp
  constructor <;> intro h <;> linear_combination h

lemma Corrects.nonzero {a : J} {p g : J[X]} (ht : Transcendental J t) (hg : g ≠ 0)
    (h : Corrects a p g t f) : f ≠ 0 := by
  rintro rfl
  rw [Corrects,mul_zero,add_zero] at h
  exact ht ⟨g,hg,h⟩

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial

variable {J H : Type} [Field J] [Field H] [Algebra J H]
  {V : ValuationSubring H} {t f : H} {a : J} {p g : J[X]}

lemma integral_mem {z : H} : IsIntegral V z ↔ z ∈ V := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  exact ⟨by rintro ⟨w,rfl⟩; exact w.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩

lemma polynomial_mem (h : Over J V) (ht : t ∈ V) (p : J[X]) : aeval t p ∈ V := by
  let _ := h.lift.toAlgebra
  have _ := h.tower
  let i := IsScalarTower.toAlgHom J V H
  have he := aeval_algHom_apply i (⟨t,ht⟩ : V) p
  exact he.symm ▸ (show i (aeval (⟨t,ht⟩ : V) p) ∈ V from Subtype.property _)

lemma argument_mem (h : Over J V) (hp : 0 < p.natDegree) (he : aeval t p ∈ V) :
    t ∈ V := by
  let _ := h.lift.toAlgebra
  have _ := h.tower
  let q := p * C p.leadingCoeff⁻¹
  have hn : p ≠ 0 := fun hz => by simp [hz] at hp
  have hm : q.Monic := monic_mul_leadingCoeff_inv hn
  have hd : q.natDegree ≠ 0 := by
    rw [show q = _ from rfl,natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn))]
    exact hp.ne'
  apply integral_mem.mp
  apply IsIntegral.of_aeval_monic (hm.map (algebraMap J V)) (by rw [natDegree_map]; exact hd)
  rw [aeval_map_algebraMap]
  apply integral_mem.mpr
  rw [show q = _ from rfl,map_mul,aeval_C]
  exact mul_mem he (h _)

lemma correction_mem (h : Over J V) (ht : t ∈ V) (ha : a ≠ 0) (he : Corrects a p g t f) :
    f ∈ V := by
  have hp := polynomial_mem h ht p
  have hh : (aeval t p + f)^2 ∈ V := by
    rw [(corrects_iff ha).mp he,div_eq_mul_inv,← map_inv₀]
    exact sub_mem (pow_mem hp _) (mul_mem (polynomial_mem h ht g) (h _))
  have hi := (integral_mem.mpr hh).of_pow (by decide : 0 < 2)
  simpa only [add_sub_cancel_left] using sub_mem (integral_mem.mp hi) hp

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial IntermediateField

variable {J H : Type} [Field J] [Field H] [Algebra J H]
  {V : ValuationSubring H} {t f : H} {a : J} {p g : J[X]}

noncomputable def other (p : J[X]) (t f : H) := -(2 * aeval t p + f)

lemma Corrects.factor (he : Corrects a p g t f) :
    aeval t g = algebraMap J H a * other p t f * f := by
  unfold Corrects at he
  unfold other
  linear_combination he

lemma Corrects.change (he : Corrects a p g t f) : Corrects a p g t (other p t f) := by
  unfold Corrects other
  rw [he.factor]
  unfold other
  ring

lemma times_small {x y : H} (hx : x ∈ V) (hy : y ∈ V.nonunits) : x*y ∈ V.nonunits := by
  rw [V.mem_nonunits_iff,map_mul]
  rw [mul_comm]
  exact mul_lt_one_of_lt_of_le (V.mem_nonunits_iff.mp hy) ((V.valuation_le_one_iff _).mpr hx)

lemma product_small {x y : H} (hxy : x*y ∈ V.nonunits) : x ∈ V.nonunits ∨ y ∈ V.nonunits := by
  rw [V.mem_nonunits_iff,map_mul] at hxy
  by_contra! he
  exact hxy.not_ge (one_le_mul_of_one_le_of_one_le
    (le_of_not_gt (mt V.mem_nonunits_iff.mpr he.1))
    (le_of_not_gt (mt V.mem_nonunits_iff.mpr he.2)))

lemma Corrects.pick (he : Corrects a p g t f) (ha : a ≠ 0) (hv : Over J V)
    (hz : aeval t g ∈ V.nonunits) : f ∈ V.nonunits ∨ other p t f ∈ V.nonunits := by
  rw [he.factor] at hz
  have hh := times_small (hv a⁻¹) hz
  rw [map_inv₀,← mul_assoc,← mul_assoc,inv_mul_cancel₀
    ((map_ne_zero_iff _ (algebraMap J H).injective).mpr ha),one_mul] at hh
  exact (product_small hh).symm

lemma Corrects.vanish (he : Corrects a p g t f) (hv : Over J V) (ht : t ∈ V)
    (hf : f ∈ V.nonunits) : aeval t g ∈ V.nonunits := by
  rw [he.factor]
  apply times_small _ hf
  exact mul_mem (hv _) (neg_mem (add_mem (mul_mem (by rw [← one_add_one_eq_two]; exact add_mem (one_mem V) (one_mem V) :
    (2 : H) ∈ V) (polynomial_mem hv ht p)) (ValuationSubring.nonunits_subset hf)))

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial IntermediateField

variable {D H : Type} [Field D] [Field H] [Algebra D H]
  {t f : H} {a : D} {p g : D[X]}

lemma correction_field (ha : a ≠ 0) (p g : D[X]) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra D E) (t f : E),
      Transcendental D t ∧ Corrects a p g t f ∧ coords D ![t,f] = ⊤ := by
  let L := AlgebraicClosure (RatFunc D)
  let z := algebraMap (RatFunc D) L RatFunc.X
  have hz : Transcendental D z :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc D) L).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    ((aeval z p)^2 - aeval z g / algebraMap D L a) (by decide : 0 < 2)
  let w := y - aeval z p
  have hw : Corrects a p g z w := (corrects_iff ha).mpr (by simpa [w] using hy)
  let E := coords D ![z,w]
  let v := coord D ![z,w]
  refine ⟨E,inferInstance,inferInstance,v 0,v 1,fun hh => hz (hh.algHom E.val),?_,?_⟩
  · apply (show Function.Injective E.val from E.val.injective)
    rw [map_add,map_mul,map_mul,map_add,map_mul,← aeval_algHom_apply,← aeval_algHom_apply,
      E.val.commutes,map_zero,map_ofNat]
    exact hw
  · rw [show ![v 0,v 1] = v from funext fun i => by fin_cases i <;> rfl]
    exact coords_top D _

lemma polynomial_in_field {S : IntermediateField D H} (ht : t ∈ S) (p : D[X]) :
    aeval t p ∈ S :=
  (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ht) : D⟮t⟯ ≤ S) (polynomial_in _ _ _)

lemma other_generates (hg : coords D ![t,f] = ⊤) (p : D[X]) :
    coords D ![t,other p t f] = ⊤ := by
  let S := coords D ![t,other p t f]
  have ht : t ∈ S := (coord D ![t,other p t f] 0).property
  have hf : other p t f ∈ S := (coord D ![t,other p t f] 1).property
  apply top_unique
  rw [← hg,coords,adjoin_le_iff,Set.range_subset_iff]
  intro i
  fin_cases i
  · exact ht
  · have h : 2 * aeval t p ∈ S := by
      rw [two_mul]
      exact add_mem (polynomial_in_field ht p) (polynomial_in_field ht p)
    have he : f = -other p t f - 2 * aeval t p := by simp [other]
    exact (show f ∈ S from he.symm ▸ sub_mem (neg_mem hf) h)

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Polynomial IntermediateField

variable {D H : Type} [Field D] [Field H] [Algebra D H]
  {t f : H} {a : D} {p g : D[X]} {m : ℕ}

noncomputable def shifted (a : D) (p g : D[X]) (z : H) : H[X] :=
  g.map (algebraMap D H) + C (algebraMap D H a * z) *
    (C 2 * p.map (algebraMap D H) + C z)

lemma shifted_bound (a : D) (z : H) (hp : p.natDegree < m) (hg : g.natDegree < 2*m) :
    (shifted a p g z).natDegree < 2*m := by
  apply lt_of_le_of_lt (natDegree_add_le _ _) (max_lt _ _)
  · rwa [natDegree_map]
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _) _
  rw [natDegree_add_C]
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _) _
  rw [natDegree_map]
  omega

lemma shifted_ne (p g : D[X]) (ha : a ≠ 0) (ht : Transcendental D f) :
    shifted a p g f ≠ 0 := by
  intro he
  have hv := congrArg (eval 0) he
  simp only [shifted,eval_add,eval_mul,eval_C,eval_zero] at hv
  apply ht
  refine ⟨C (eval 0 g) + C a * X * (C 2 * C (eval 0 p) + X),?_,?_⟩
  · intro h
    have hl := congrArg (fun q : D[X] => q.coeff 2) h
    rw [mul_add,mul_assoc,mul_comm X,← mul_assoc,← C_mul] at hl
    simp [coeff_mul_X,ha] at hl
  · simp only [map_add,map_mul,aeval_C,aeval_X,map_ofNat]
    simpa only [← coeff_zero_eq_eval_zero,coeff_map] using hv

lemma shifted_root (he : Corrects a p g t f) : let L := D⟮f⟯
    let z : L := ⟨f,mem_adjoin_simple_self _ _⟩
    aeval t (shifted a p g z) = 0 := by
  intro L z
  rw [shifted,map_add,map_mul,aeval_C,map_mul,map_add,map_mul,aeval_C,aeval_C,
    aeval_map_algebraMap,aeval_map_algebraMap,map_ofNat,← IsScalarTower.algebraMap_apply]
  change aeval t g + algebraMap D H a * f * (2 * aeval t p + f) = 0
  rw [mul_right_comm]
  exact he

lemma simple_generate (hg : coords D ![t,f] = ⊤) : (D⟮f⟯)⟮t⟯ = ⊤ := by
  apply restrictScalars_injective D
  change _ = (⊤ : IntermediateField D H)
  apply top_unique
  rw [← hg,coords,adjoin_le_iff,Set.range_subset_iff]
  intro i
  fin_cases i
  · exact mem_adjoin_simple_self _ t
  · exact (D⟮f⟯)⟮t⟯.algebraMap_mem (⟨f,mem_adjoin_simple_self _ _⟩ : D⟮f⟯)

lemma correction_degree (ha : a ≠ 0) (hp : p.natDegree < m) (hg : g.natDegree < 2*m)
    (he : Corrects a p g t f) (hgen : coords D ![t,f] = ⊤) (ht : Transcendental D f) :
    FiniteDimensional D⟮f⟯ H ∧ finrank D⟮f⟯ H < 2*m := by
  let L := D⟮f⟯
  let z : L := ⟨f,mem_adjoin_simple_self _ _⟩
  have hz : Transcendental D z := fun h => ht (h.algHom L.val)
  obtain ⟨hf,hr⟩ := root_bound (shifted_ne p g ha hz) (shifted_root he)
  have hh := simple_generate hgen
  refine ⟨finite_top hh hf,?_⟩
  rw [hh,finrank_top'] at hr
  exact hr.trans_lt (shifted_bound a z hp hg)

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial IntermediateField

variable {D H M ι : Type} [Field D] [Field H] [Field M] [Algebra D H] [Algebra D M]
  {t : H} {z : M} {V : ValuationSubring H}

lemma parameter_point (ht : Transcendental D t) (hz : IsAlgebraic D z) :
    ∃ (W : ValuationSubring H) (h : Over D W) (ht' : t ∈ W),
      let _ := h.red.toAlgebra
      Same D (fun _ : Unit => z) (fun _ => residue W (⟨t,ht'⟩ : W)) := by
  have hi : AlgebraicIndependent D (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have _ : FiniteDimensional D (coords D (fun _ : Unit => z)) := by
    rw [coords,Set.range_const]
    exact adjoin.finiteDimensional hz.isIntegral
  have he (P : MvPolynomial Unit D) (hp : MvPolynomial.aeval (fun _ => t) P = 0) :
      MvPolynomial.aeval (fun _ => z) P = 0 := by
    rw [algebraicIndependent_iff.mp hi P hp,map_zero]
  obtain ⟨W,h,hx,hs⟩ := closed_place he
  exact ⟨W,h,hx (),hs⟩

lemma same_path (hs : Same D (fun _ : Unit => z) (fun _ => t)) (P : ι → D[X]) :
    Same D (aeval z ∘ P) (aeval t ∘ P) := by
  intro Q
  have he := hs (MvPolynomial.bind₁ (fun i => aeval (MvPolynomial.X ()) (P i)) Q)
  simp only [MvPolynomial.aeval_bind₁,← aeval_algHom_apply,MvPolynomial.aeval_X] at he
  exact he

lemma same_eval (hs : Same D (fun _ : Unit => z) (fun _ => t)) (g : D[X]) :
    aeval z g = 0 ↔ aeval t g = 0 := by
  have he := hs (aeval (MvPolynomial.X ()) g)
  simpa only [← aeval_algHom_apply,MvPolynomial.aeval_X] using he

lemma reduce_eval (h : Over D V) (ht : t ∈ V) (g : D[X]) :
    let _ := h.red.toAlgebra
    residue V (⟨aeval t g,polynomial_mem h ht g⟩ : V) = aeval (residue V (⟨t,ht⟩ : V)) g := by
  let _ := h.lift.toAlgebra
  let _ := h.red.toAlgebra
  have _ := h.tower
  let i := IsScalarTower.toAlgHom D V H
  have he : (⟨aeval t g,polynomial_mem h ht g⟩ : V) = aeval (⟨t,ht⟩ : V) g :=
    Subtype.ext (aeval_algHom_apply i (⟨t,ht⟩ : V) g)
  dsimp only
  rw [he]
  exact (aeval_algHom_apply h.res (⟨t,ht⟩ : V) g).symm

lemma reduce_zero (h : Over D V) (ht : t ∈ V) (g : D[X]) :
    let _ := h.red.toAlgebra
    aeval (residue V (⟨t,ht⟩ : V)) g = 0 ↔ aeval t g ∈ V.nonunits := by
  let _ := h.red.toAlgebra
  dsimp only
  rw [← reduce_eval h ht g,residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff]

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial IntermediateField

variable {D H M ι : Type} [Field D] [Field H] [Field M] [Algebra D H] [Algebra D M]
  {t f : H} {z : M} {V : ValuationSubring H} {a : D} {p g : D[X]}

structure Branch (a : D) (p g : D[X]) (z : M) (t f : H) (V : ValuationSubring H) : Prop where
  free : Transcendental D t
  equation : Corrects a p g t f
  generates : coords D ![t,f] = ⊤
  base : Over D V
  integral : t ∈ V
  zero : f ∈ V.nonunits
  same : let _ := base.red.toAlgebra
         Same D (fun _ : Unit => z) (fun _ => residue V (⟨t,integral⟩ : V))

lemma choose_branch (ha : a ≠ 0) (p : D[X]) (hg : g ≠ 0) (hz : aeval z g = 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra D E) (t f : E) (W : ValuationSubring E),
      Branch a p g z t f W := by
  obtain ⟨E,_,_,t,f,ht,he,hgen⟩ := correction_field ha p g
  obtain ⟨W,h,ht',hs⟩ := parameter_point ht (show IsAlgebraic D z from ⟨g,hg,hz⟩)
  let _ := h.red.toAlgebra
  have h0 := (reduce_zero h ht' g).mp ((same_eval hs g).mp hz)
  rcases he.pick ha h h0 with hf|hf
  · exact ⟨E,inferInstance,inferInstance,t,f,W,ht,he,hgen,h,ht',hf,hs⟩
  · exact ⟨E,inferInstance,inferInstance,t,other p t f,W,ht,he.change,
      other_generates hgen p,h,ht',hf,hs⟩

variable [DecidableEq ι]

lemma inside_correct (hv : Over D V) (ht : t ∈ V) (hf : f ∈ V.nonunits)
    (P : ι → D[X]) (j : ι) : Inside V (correct (aeval t ∘ P) j f) := by
  intro i
  unfold correct
  apply add_mem (polynomial_mem hv ht _)
  split
  · exact ValuationSubring.nonunits_subset hf
  · exact zero_mem _

lemma reduce_correct (hv : Over D V) (ht : t ∈ V) (hf : f ∈ V.nonunits)
    {P : ι → D[X]} {j : ι} (hx : Inside V (correct (aeval t ∘ P) j f)) :
    let _ := hv.red.toAlgebra
    hx.red = aeval (residue V (⟨t,ht⟩ : V)) ∘ P := by
  let _ := hv.red.toAlgebra
  dsimp only
  funext i
  rw [Function.comp_apply,← reduce_eval hv ht (P i)]
  change residue V (hx.lift i) = _
  apply sub_eq_zero.mp
  rw [← map_sub,residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff]
  change aeval t (P i) + (if i = j then f else 0) - aeval t (P i) ∈ V.nonunits
  rw [add_sub_cancel_left]
  split
  · exact hf
  · exact zero_mem _

lemma Branch.point (h : Branch a p g z t f V) {P : ι → D[X]} {j : ι}
    (hx : Inside V (correct (aeval t ∘ P) j f)) :
    let _ := h.base.red.toAlgebra
    Same D (aeval z ∘ P) hx.red := by
  let _ := h.base.red.toAlgebra
  dsimp only
  rw [reduce_correct h.base h.integral h.zero hx]
  exact same_path h.same P

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial IntermediateField Cardinal

variable {D H M ι : Type} [Field D] [Field H] [Field M] [Algebra D H] [Algebra D M]
  {t f : H} {z : M} {V : ValuationSubring H} {a : D} {p g : D[X]} {m : ℕ}

lemma trdeg_one (ht : Transcendental D f) [FiniteDimensional D⟮f⟯ H] :
    Algebra.trdeg D H = 1 := by
  have hi : AlgebraicIndependent D (fun _ : Unit => f) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hd := independent_dim hi
  rw [dim,coords,Set.range_const] at hd
  rw [← trdeg_add_eq D D⟮f⟯,trdeg_eq_zero (R := ↥D⟮f⟯),add_zero,hd]
  simp

structure MainZero (D : Type) [Field D] [Algebra D H] (f : H) (V : ValuationSubring H)
    (m : ℕ) : Prop where
  base : Over D V
  zero : f ∈ V.nonunits
  simple : Simple V f
  low : ∀ W : ValuationSubring H, ∀ hw : Over D W, f ∈ W.nonunits → W ≠ V → 0 < hw.degree ∧ hw.degree < m

lemma Branch.main [CharZero D] [DecidableEq ι] (h : Branch a p g z t f V)
    (ha : a ≠ 0) (hg : g ≠ 0) (hp : p.natDegree < m) (hd : g.natDegree < 2*m)
    {P : ι → D[X]} {j : ι} (hx : Inside V (correct (aeval t ∘ P) j f))
    (hm : finrank D (coords D (aeval z ∘ P)) = m) :
    Algebra.trdeg D H = 1 ∧ MainZero D f V m ∧
    let _ := h.base.red.toAlgebra
    coords D hx.red = ⊤ := by
  have hn := h.equation.nonzero h.free hg
  have hf := h.base.transcendental hn h.zero
  obtain ⟨hfin,hlt⟩ := correction_degree ha hp hd h.equation h.generates hf
  have hcount := zeros hf
  have hpos := hcount.positive h.base h.zero
  have hr := residue_rank h.base hx (h.point hx) hpos
  obtain ⟨hs,hu,hl⟩ := large_zero hcount h.base h.zero (hm.ge.trans hr) hlt
  exact ⟨trdeg_one hf,⟨h.base,h.zero,hs,fun W hW hf' hne => ⟨hcount.positive hW hf',hl W hW hf' hne⟩⟩,
    large_generated h.base hx (h.point hx) hpos (by rw [hm]; exact hu.trans_lt hlt)⟩

end Nine.Descent

namespace Nine.Descent

open Geo Curve Polynomial IntermediateField Cardinal

variable {J H ι : Type} [Field J] [Field H] [Algebra J H]
  {t f : H} {a : J} {p g : J[X]} {P : ι → J[X]} {j : ι}

lemma dim_correct [DecidableEq ι] (he : Corrects a p g t f) (ha : a ≠ 0) (P : ι → J[X]) (j : ι) :
    dim J (correct (aeval t ∘ P) j f) ≤ 1 := by
  let L := J⟮t⟯
  let y := aeval t p + f
  let E := L⟮y⟯
  have hy : y^2 ∈ L := by
    rw [show y = _ from rfl,(corrects_iff ha).mp he]
    exact L.sub_mem (pow_mem (polynomial_in J t p) 2) (L.div_mem
      (polynomial_in J t g) (L.algebraMap_mem a))
  have hi : IsIntegral L y := IsIntegral.of_pow (by decide : 0 < 2)
    (isIntegral_algebraMap (x := (⟨y^2,hy⟩ : L)))
  have _ : FiniteDimensional L E := adjoin.finiteDimensional hi
  have hd : Algebra.trdeg J L ≤ 1 := by
    have h := dim_card J (fun _ : Unit => t)
    rw [dim,coords,Set.range_const] at h
    simpa using h
  have _ : FaithfulSMul L E := (faithfulSMul_iff_algebraMap_injective L E).mpr (algebraMap L E).injective
  have hl : Algebra.trdeg J (E.restrictScalars J) ≤ 1 := by
    change Algebra.trdeg J E ≤ 1
    rw [← trdeg_add_eq J L,trdeg_eq_zero (R := ↥L),add_zero]
    exact hd
  apply le_trans _ hl
  apply dim_le
  intro i
  have he' (r : J[X]) : aeval t r ∈ E := E.algebraMap_mem (⟨_,polynomial_in J t r⟩ : L)
  have hf : f ∈ E := by
    have hm : y ∈ E := mem_adjoin_simple_self L _
    simpa [y] using E.sub_mem hm (he' p)
  unfold correct
  apply E.add_mem (he' _)
  split
  · exact hf
  · exact E.zero_mem

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial IntermediateField Cardinal

variable {J H ι : Type} [Field J] [Field H] [Algebra J H]
  {t f : H} {a : J} {p g : J[X]} {P : ι → J[X]} {j k : ι}

structure Controlled (J : Type) [Field J] [Algebra J H] (q : ι → H) (f : H) : Prop where
  size : dim J q ≤ 1
  regular : ∀ V : ValuationSubring H, Over J V → Inside V q → f ∈ V
  finite : ∀ V : ValuationSubring H, ∀ hv : Over J V, ∀ hx : Inside V q, f ∈ V.nonunits →
    let _ := hv.red.toAlgebra
    dim J hx.red = 0

lemma root_dim (hg : g ≠ 0) (ht : aeval t g = 0) (P : ι → J[X]) :
    dim J (aeval t ∘ P) = 0 := by
  have _ := (root_bound hg ht).1
  exact le_antisymm ((dim_le (T := J⟮t⟯) (fun i => polynomial_in J t (P i))).trans
    trdeg_eq_zero.le) bot_le

variable [DecidableEq ι]

lemma control_parameter {V : ValuationSubring H}
    (hk : k ≠ j) (hp : 0 < (P k).natDegree) (hv : Over J V)
    (hx : Inside V (correct (aeval t ∘ P) j f)) : t ∈ V := by
  apply argument_mem hv hp
  simpa only [correct,hk,if_false,add_zero,Function.comp_apply] using hx k

lemma control_correction (he : Corrects a p g t f) (ha : a ≠ 0) (hg : g ≠ 0)
    (hk : k ≠ j) (hp : 0 < (P k).natDegree) :
    Controlled J (correct (aeval t ∘ P) j f) f := by
  refine ⟨dim_correct he ha _ _,?_,?_⟩
  · intro V hv hx
    exact correction_mem hv (control_parameter hk hp hv hx) ha he
  · intro V hv hx hf
    let _ := hv.red.toAlgebra
    have ht := control_parameter hk hp hv hx
    have h := (reduce_zero hv ht g).mpr (he.vanish hv ht hf)
    dsimp only
    rw [reduce_correct hv ht hf hx]
    exact root_dim hg h _

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Polynomial IntermediateField

variable {J D H M ι : Type} [Field J] [Field D] [Field H] [Field M]
  [Algebra J D] [Algebra D H] [Algebra D M]
  {m : ℕ} {z : M} {t f : H} {V : ValuationSubring H}

structure Along (D : Type) [Field D] [Algebra D H] [Algebra D M] (x : ι → M)
    (q : ι → H) (f : H) (V : ValuationSubring H) (m : ℕ) : Prop where
  size : Algebra.trdeg D H = 1
  generated : ∃ w : Fin 2 → H, coords D w = ⊤
  nonzero : f ≠ 0
  main : MainZero D f V m
  inside : Inside V q
  closed_pt : let _ := main.base.red.toAlgebra
              Same D x inside.red ∧ coords D inside.red = ⊤

lemma Branch.along [CharZero D] [DecidableEq ι] {p g : D[X]} {a : D}
    (h : Branch a p g z t f V) (ha : a ≠ 0) (hg : g ≠ 0) (hp : p.natDegree < m)
    (hd : g.natDegree < 2*m) (P : ι → D[X]) (j : ι)
    (hm : finrank D (coords D (aeval z ∘ P)) = m) :
    Along D (aeval z ∘ P) (correct (aeval t ∘ P) j f) f V m := by
  have hx := inside_correct h.base h.integral h.zero P j
  obtain ⟨ht,hw,hr⟩ := h.main ha hg hp hd hx hm
  exact ⟨ht,⟨_,h.generates⟩,h.equation.nonzero h.free hg,hw,hx,h.point hx,hr⟩

variable [Algebra J M] [IsScalarTower J D M] [Fintype ι] [Nontrivial ι]
  {b : ι → J} {c : J} {x : ι → M}

theorem through [CharZero J] (hn : NoPoint b c) (hb : ∀ i, b i ≠ 0) (hx : On b c x)
    [FiniteDimensional J (coords J x)] (hm : finrank D (coords D x) = finrank J (coords J x)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra D E) (_ : Algebra J E)
      (_ : IsScalarTower J D E) (q : ι → E) (u : E) (W : ValuationSubring E),
      On b c q ∧ Controlled J q u ∧ Along D x q u W (finrank J (coords J x)) := by
  classical
  have _ := charZero_of_injective_ringHom (algebraMap J D).injective
  obtain ⟨s,P,hx',hp⟩ := polynomial_path (J := J) x
  rw [hx'] at hx
  obtain ⟨k,hk⟩ := moving_entry hn hx
  obtain ⟨j,hj⟩ := exists_ne k
  let i := algebraMap J D
  let Q := fun l => (P l).map i
  let g := defect b c P
  have ha := (map_ne_zero_iff _ i.injective).mpr (hb j)
  have hg := (Polynomial.map_ne_zero_iff i.injective).mpr (hn.defect_ne P)
  have hz : aeval s (g.map i) = 0 := by
    rw [aeval_map_algebraMap]
    exact (defect_zero s).mpr hx
  obtain ⟨E,_,_,r,w,W,h⟩ := choose_branch ha (Q j) hg hz
  let _ : Algebra J E := Algebra.compHom E (algebraMap J D)
  have _ : IsScalarTower J D E := IsScalarTower.of_algebraMap_eq' rfl
  have he : Corrects (b j) (P j) g r w := by
    have h' := h.equation
    simp only [Corrects,Q,i,aeval_map_algebraMap,← IsScalarTower.algebraMap_apply] at h'
    exact h'
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,_,w,W,corrected he,
    control_correction he (hb j) (hn.defect_ne P) hj.symm hk,?_⟩
  have hQ : aeval r ∘ Q = aeval r ∘ P := by
    ext
    simp only [Function.comp_apply,Q,i,aeval_map_algebraMap]
  have hs : aeval s ∘ Q = x := by
    rw [hx']
    ext
    simp only [Function.comp_apply,Q,i,aeval_map_algebraMap]
  rw [← hQ]
  nth_rw 1 [← hs]
  refine h.along ha hg ?_ ?_ Q j (by rw [hs]; exact hm)
  · rw [show Q j = _ from rfl,natDegree_map]
    exact hp j
  · rw [natDegree_map]
    exact path_degree b c finrank_pos hp

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing Submodule

def BoundedSpace (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    {a : Fin 9 → L} (U : OGr a 3) (n : ℕ) : Prop :=
  ∃ T : IntermediateField K L, Algebra.trdeg K T ≤ n ∧ DefinedOver U.carrier T

def JointSpace (K : Type) [Field K] {L ι : Type} [Field L] [Algebra K L]
    {a : Fin 9 → L} (U : OGr a 3) (z : ι → L) (n : ℕ) : Prop :=
  ∃ T : IntermediateField K L, Algebra.trdeg K T ≤ n ∧ DefinedOver U.carrier T ∧ ∀ i, z i ∈ T

def PassBelow {K L ι : Type} [Field K] [Field L] [Algebra K L] (a : Fin 9 → K)
    (A : Submodule L (Fin 9 → L)) (z : ι → L) (n : ℕ) : Prop :=
  ∀ (N : Type) [Field N] [Algebra K N] [Algebra L N] [IsScalarTower K L N]
    [FiniteDimensional L N] (U : OGr (algebraMap K N ∘ a) 3), BoundedSpace K U n →
    JointSpace K U (algebraMap L N ∘ z) (n+1) →
    2 ≤ finrank N (scalarSpace A (algebraMap L N) ⊓ U.carrier : Submodule N _) →
    Even (finrank L N)

variable {n : ℕ} {ι : Type}

section

variable {S K M F : Type} [CommRing S] [Field K] [Field M] [Field F]

theorem bounded_meet [IsDomain S] [ValuationRing S] [Algebra S M] [IsFractionRing S M]
    [Algebra K S] [Algebra K M] [IsScalarTower K S M] [Algebra K F]
    (s : S →ₐ[K] F) (hs : Function.Surjective s)
    (A : Submodule M (Fin 9 → M)) {a : Fin 9 → K} (U : OGr (algebraMap K M ∘ a) 3)
    (T : IntermediateField K M) (ht : Algebra.trdeg K T ≤ ↑(n+1)) (hd : Drops s T)
    (T' : IntermediateField K M) (hl : T ≤ T') (ht' : Algebra.trdeg K T' ≤ ↑(n+1+1))
    (hd' : Drops s T') (z : ι → F) (hz : ∀ i, z i ∈ fieldAt s hs T')
    (hu : DefinedOver U.carrier T) (hm : 2 ≤ finrank M (A ⊓ U.carrier : Submodule M _)) :
    ∃ V : OGr (algebraMap K F ∘ a) 3, BoundedSpace K V n ∧ JointSpace K V z (n+1) ∧
      2 ≤ finrank F (reduceSpace s.toRingHom A ⊓ V.carrier : Submodule F _) := by
  have he (x) (hx : x ∈ U.carrier) (y) (hy : y ∈ U.carrier) :
      Five.B (algebraMap S M ∘ algebraMap K S ∘ a) x y = 0 := by
    have e : algebraMap S M ∘ algebraMap K S ∘ a = algebraMap K M ∘ a :=
      funext fun i => (IsScalarTower.algebraMap_apply K S M _).symm
    rw [e]
    exact U.perp _ hx _ hy
  have hv := integral_perp s.toRingHom he
  rw [show s.toRingHom ∘ algebraMap K S ∘ a = algebraMap K F ∘ a from
    funext fun i => s.commutes _] at hv
  have hdef (R : IntermediateField K M) (hr : DefinedOver U.carrier R) :
      DefinedOver (reduceSpace s.toRingHom U.carrier) (fieldAt s hs R) := by
    obtain ⟨p,u,h,e⟩ := integral_chart S U.carrier U.dim
    rw [← e] at hr ⊢
    rw [h.reduce, (h.map s.toRingHom).defined]
    intro i j
    exact ⟨u i j, ((h.map (algebraMap S M)).defined R).mp hr i j, rfl⟩
  have hu' : DefinedOver U.carrier T' := by
    apply le_trans hu
    exact span_mono (fun _ hx => ⟨hx.1,fun i => hl (hx.2 i)⟩)
  exact ⟨⟨reduceSpace s.toRingHom U.carrier, (reduceSpace_dim _ _).trans U.dim, hv⟩,
    ⟨fieldAt s hs T,fieldAt_drop s hs T (n := n) ht hd,hdef _ hu⟩,
    ⟨fieldAt s hs T',fieldAt_drop s hs T' (n := n+1) ht' hd',hdef _ hu',hz⟩,
    hm.trans (reduceSpace_meet _ _ _)⟩

end

variable {K B J H : Type} [Field K] [Field B] [Field J] [Field H]
  [Algebra B H] {V : ValuationSubring H}
  {a : Fin 9 → K} {u : Fin 3 → Fin 9 → B} {v : Fin 3 → Fin 9 → J}
variable [Algebra K B] [Algebra K J] [Algebra K H] [Algebra J H]
  [IsScalarTower K B H] [IsScalarTower K J H]

theorem bounded_degree {z : ι → B} (hu : finrank B (rowSpace u) = 3 ∧ PassBelow a (rowSpace u) z n)
    (hq : dim J (algebraMap B H ∘ z) ≤ 1) (hv : IsoRows (algebraMap K J ∘ a) v)
    (ht : coords K (flat v) = ⊤) (hj : Algebra.trdeg K J ≤ ↑(n+1))
    (hm : 2 ≤ finrank H (scalarSpace (rowSpace u) (algebraMap B H) ⊓
      scalarSpace (rowSpace v) (algebraMap J H) : Submodule H _))
    (hb : Over B V) (hn : ¬ Over J V) (hp : 0 < hb.degree) :
    Even hb.degree := by
  have hk : Over K V := hb.sub
  let _ := hk.lift.toAlgebra
  let _ := hk.red.toAlgebra
  let _ := hb.red.toAlgebra
  have _ := hk.residue_tower hb
  have _ := hk.tower
  have _ : FiniteDimensional B (ResidueField V) := finite_of_finrank_pos hp
  let T := coords K (algebraMap J H ∘ flat v)
  have hd : Drops hk.res T := hk.drops T (fun he => hn ((over_range ht).mp he))
  have hl : Algebra.trdeg K T ≤ ↑(n+1) := (dim_range (H := H) ht).le.trans hj
  have hw := (hv.map (algebraMap J H)).down
  have hf : DefinedOver hw.space.carrier T := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨row_mem _ i,fun j => (coord K (algebraMap J H ∘ flat v) (i,j)).property⟩
  rw [rowSpace_map v] at hm
  let T' := coords K (Sum.elim (algebraMap J H ∘ flat v) (algebraMap B H ∘ z))
  have hl' : T ≤ T' := by unfold T'; rw [coords_sup]; exact le_sup_left
  have ht' : Algebra.trdeg K T' ≤ ↑(n+1+1) := by
    change dim K (Sum.elim (algebraMap J H ∘ flat v) (algebraMap B H ∘ z)) ≤ _
    rw [dim_with_generators ht,Nat.cast_add,Nat.cast_one]
    exact add_le_add hj hq
  have hd' : Drops hk.res T' := hk.drops T' (fun he => hn ((over_range ht).mp (he.down hl')))
  have hz (i) : (algebraMap B (ResidueField V) ∘ z) i ∈ fieldAt hk.res residue_surjective T' :=
    ⟨hb.lift (z i),(coord K (Sum.elim (algebraMap J H ∘ flat v)
      (algebraMap B H ∘ z)) (.inr i)).property,rfl⟩
  obtain ⟨U,hs,hs',he⟩ := bounded_meet hk.res residue_surjective _ hw.space T hl hd T'
    hl' ht' hd' _ hz hf hm
  change 2 ≤ finrank (ResidueField V) (reduceSpace (residue V)
    (scalarSpace (rowSpace u) (algebraMap B H)) ⊓ U.carrier : Submodule (ResidueField V) _) at he
  rw [hb.reduce_constant hu.1] at he
  exact hu.2 _ U hs hs' he

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Cardinal IntermediateField

variable {K J D B H ι : Type} [Field K] [Field J] [Field D] [Field B] [Field H]
  [Algebra K J] [Algebra K D] [Algebra K B] [Algebra J D] [Fintype ι]

structure Data (a : Fin 9 → K) (b : ι → K) (c : K) (z : ι → B)
    (u : Fin 3 → Fin 9 → B) (v : Fin 3 → Fin 9 → J) (p : Fin 3 → Fin 9 → D) (n : ℕ) : Prop where
  diag : ∀ i, a i ≠ 0
  coeff : ∀ i, b i ≠ 0
  constant : c ≠ 0
  card : Fintype.card ι = n+1
  root : On b c z
  nonsplit : NoPoint (algebraMap K J ∘ b) (algebraMap K J c)
  lower : finrank B (rowSpace u) = 3 ∧ PassBelow a (rowSpace u) z (6+n)
  full : FullFiber (algebraMap K J ∘ a) v p
  first : coords K (Sum.elim z (flat u)) = ⊤
  second : coords K (flat v) = ⊤
  sizeB : Algebra.trdeg K B = ↑(21+n)
  sizeJ : Algebra.trdeg K J = ↑(7+n)

variable {a : Fin 9 → K} {b : ι → K} {c : K} {z : ι → B} {u : Fin 3 → Fin 9 → B}
  {v : Fin 3 → Fin 9 → J} {p : Fin 3 → Fin 9 → D} {n : ℕ}
  [IsScalarTower K J D] (h : Data a b c z u v p n)

include h

lemma Data.both :
    coords K (Sum.elim (flat p) (algebraMap J D ∘ flat v)) = ⊤ := by
  rw [coords_sup,sup_comm,← coords_sup,← coords_of_generators h.second,h.full.generated]
  rfl

lemma Data.sizeD : Algebra.trdeg K D = ↑(21+n) := by
  rw [← trdeg_add_eq K J,h.sizeJ,h.full.size,show 21+n = (7+n)+14 by omega,Nat.cast_add]
  norm_num

variable [Algebra K H] [Algebra D H] [IsScalarTower K D H] {q : ι → H}

lemma Data.bound [CharZero K] (he : On b c q) :
    dim K (Sum.elim q (algebraMap D H ∘ flat p)) ≤ Algebra.trdeg K B := by
  have hd : dim K q ≤ ↑n := quad_trdeg h.card b (neg_ne_zero.mpr h.constant) q (by
    rw [map_neg,show ∑ i, algebraMap K H (b i) * q i ^ 2 = algebraMap K H c from he,neg_add_cancel])
  have hl : dim K (algebraMap D H ∘ flat p) ≤ 21 :=
    (dim_map (IsScalarTower.toAlgHom K D H) (flat p)).le.trans
      (h.full.meets.1.down.upper h.diag)
  rw [dim_pair,h.sizeB,Nat.cast_add,add_comm (↑(21 : ℕ) : Cardinal)]
  exact add_le_add hd ((dim_base _).trans (by norm_num; exact hl))

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing IntermediateField

variable {K J D B H ι : Type} [Field K] [Field J] [Field D] [Field B] [Field H]
  [Algebra K J] [Algebra K D] [Algebra K B] [Algebra J D]

def Linked (K : Type) [Field K] [Algebra K J] [Algebra K D] [Algebra K B]
    (z : ι → B) (u : Fin 3 → Fin 9 → B) (v : Fin 3 → Fin 9 → J)
    (p : Fin 3 → Fin 9 → D) (m : ℕ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : Algebra B M) (_ : Algebra D M)
    (_ : Algebra J M) (_ : IsScalarTower K B M) (_ : IsScalarTower K D M)
    (_ : IsScalarTower J D M),
    algebraMap B M ∘ flat u = algebraMap D M ∘ flat p ∧
    dim J (algebraMap B M ∘ z) = 0 ∧
    Odd (finrank B (coords B (algebraMap J M ∘ flat v))) ∧
    finrank D (coords D (algebraMap B M ∘ z)) = m

variable [Algebra K H] [Algebra B H] [Algebra D H] [Algebra J H]
  [IsScalarTower K B H] [IsScalarTower K D H] [IsScalarTower J D H]
  {z : ι → B} {u : Fin 3 → Fin 9 → B} {v : Fin 3 → Fin 9 → J}
  {p : Fin 3 → Fin 9 → D} {q : ι → H} {m : ℕ} {V : ValuationSubring H}

lemma next_link (K : Type) [Field K] [Algebra K B] [Algebra K D] [Algebra K J]
    [Algebra K H] [IsScalarTower K B H] [IsScalarTower K D H]
    (hh : algebraMap B H ∘ Sum.elim z (flat u) = Sum.elim q (algebraMap D H ∘ flat p))
    (hb : Over B V) (hd : Over D V) (hj : Over J V)
    (hq : Inside V q) (hz : let _ := hj.red.toAlgebra; dim J hq.red = 0)
    (hp : 0 < hd.degree) (hl : hd.degree < m) (ho : Odd hb.degree) :
    ∃ l, l < m ∧ Linked K z u v p l := by
  let R := ResidueField V
  have hk : Over K V := hb.sub
  let _ := hk.red.toAlgebra
  let _ := hb.red.toAlgebra
  let _ := hd.red.toAlgebra
  let _ := hj.red.toAlgebra
  have _ := hk.residue_tower hb
  have _ := hk.residue_tower hd
  have _ := hj.residue_tower hd
  have hu : algebraMap B H ∘ flat u = algebraMap D H ∘ flat p :=
    funext fun i => congrFun hh (.inr i)
  have hx : algebraMap B H ∘ z = q := funext fun i => congrFun hh (.inl i)
  have hred : algebraMap B R ∘ z = hq.red := hq.red_eq_map hb hx
  have he : algebraMap B R ∘ flat u = algebraMap D R ∘ flat p := by
    have e := (hd.inside (flat p)).red_eq_map hb hu
    exact e.trans (hd.red_inside _)
  have _ : FiniteDimensional D R := finite_of_finrank_pos hp
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := (coords D (algebraMap B R ∘ z)).val.toLinearMap) Subtype.val_injective
  refine ⟨_,hle.trans_lt hl,R,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,he,?_,?_,rfl⟩
  · rw [hred]; exact hz
  · let T := coords B (algebraMap J R ∘ flat v)
    have h : Odd (finrank B R) := ho
    rw [← finrank_mul_finrank B T] at h
    exact Nat.not_even_iff_odd.mp fun hn => Nat.not_even_iff_odd.mpr h (hn.mul_right _)

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing IntermediateField Cardinal

variable {K J D B H ι : Type} [Field K] [Field J] [Field D] [Field B] [Field H]
  [Algebra K D] [Algebra K B] [Algebra K H] [Algebra B H] [Algebra D H]
  [IsScalarTower K B H] [IsScalarTower K D H] {n : ℕ}

lemma dimension_change (hd : Algebra.trdeg K D = ↑n) (hb : Algebra.trdeg K B = ↑n)
    (hq : Algebra.trdeg D H = 1) : Algebra.trdeg B H ≤ 1 := by
  have he := (trdeg_add_eq K B (A := H)).trans (trdeg_add_eq K D (A := H)).symm
  rw [hd,hb,hq] at he
  by_contra! h
  have hl : (↑(1 : ℕ) : Cardinal) + 1 ≤ Algebra.trdeg B H :=
    natCast_add_one_le_iff.mpr (by simpa using h)
  have hc := (add_le_add le_rfl hl).trans he.le
  have hx : (↑((n+1)+1) : Cardinal) ≤ ↑(n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hc
  norm_cast at hx
  omega

lemma parameter_change [Finite ι] {z : ι → D} {f : H} (hg : coords K z = ⊤)
    (hd : Algebra.trdeg K D = ↑n) (hb : Algebra.trdeg K B = ↑n)
    (hq : Algebra.trdeg D H = 1) (hw : ∃ w : Fin 2 → H, coords D w = ⊤)
    (ht : Transcendental B f) : FiniteDimensional B⟮f⟯ H := by
  obtain ⟨w,hw⟩ := hw
  have he : coords K (Sum.elim (algebraMap D H ∘ z) w) = ⊤ := by
    rw [← coords_of_generators hg,hw]
    rfl
  have hf := adjoin_eq_top_of_adjoin_eq_top (F := K) (E := B) (K := H) he
  exact parameter_finite hf (dimension_change hd hb hq) ht

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing IntermediateField Cardinal

variable {K J D B H M ι : Type} [Field K] [Field J] [Field D] [Field B] [Field H] [Field M]
  [Algebra K J] [Algebra K D] [Algebra K B] [Algebra J D] [Fintype ι]
  [Algebra K H] [Algebra D H] [Algebra B H] [Algebra J H]
  [IsScalarTower K B H] [IsScalarTower K D H] [IsScalarTower K J H] [IsScalarTower J D H]
  {a : Fin 9 → K} {b : ι → K} {c : K} {z : ι → B} {u : Fin 3 → Fin 9 → B}
  {v : Fin 3 → Fin 9 → J} {p : Fin 3 → Fin 9 → D} {n m : ℕ}
  {q : ι → H} {W : ValuationSubring H} {f : H} (h : Data a b c z u v p n)

include h

omit [Algebra K D] [IsScalarTower K D H] in
lemma Data.drop (hq : dim J q ≤ 1) (hh : algebraMap B H ∘ Sum.elim z (flat u) = Sum.elim q (algebraMap D H ∘ flat p))
    (V : ValuationSubring H) (hv : Over B V) (hd : ¬ Over J V) (hp : 0 < hv.degree) :
    Even hv.degree := by
  have hu : algebraMap B H ∘ flat u = algebraMap D H ∘ flat p :=
    funext fun i => congrFun hh (.inr i)
  have hl : Algebra.trdeg K J ≤ ↑(6+n+1) := by rw [h.sizeJ,show 6+n+1 = 7+n by omega]
  have he : algebraMap B H ∘ z = q := funext fun i => congrFun hh (.inl i)
  apply bounded_degree h.lower (he.symm ▸ hq) h.full.iso h.second hl _ hv hd hp
  rw [constant_space hu,constant_space (map_tower D (flat v)),scalar_intersection]
  exact h.full.meets.2

variable [IsScalarTower K J D] [Algebra D M] {x : ι → M}

theorem Data.smaller [CharZero K]
    (hh : algebraMap B H ∘ Sum.elim z (flat u) = Sum.elim q (algebraMap D H ∘ flat p))
    (hc : Controlled J q f) (hx : Along D x q f W m) (hw : Over B W) (ho : Odd hw.degree) :
    ∃ l, l < m ∧ Linked K z u v p l := by
  have _ := charZero_of_injective_ringHom (algebraMap K B).injective
  have ht := hw.transcendental hx.nonzero hx.main.zero
  have _ := parameter_change h.both h.sizeD h.sizeB hx.size hx.generated ht
  by_contra hn
  apply Nat.not_even_iff_odd.mpr ((zeros ht).odd hw hx.main.zero ho hx.main.simple ?_)
  · apply (poles ht).even
    intro V hv hp hl
    apply h.drop hc.size hh V hv _ hl
    intro hj
    have hm := hc.regular V hj (inside_parts hh hv).1
    exact ((V.inv_mem_nonunits_iff.mp hp).resolve_left hx.nonzero) hm
  · intro V hv hf hl hne
    by_cases hj : Over J V
    · have hq := (inside_parts hh hv).1
      have hz := hc.finite V hj hq hf
      have hd : Over D V := over_pair h.first h.both h.second
        (h.sizeD.le.trans h.sizeB.ge) hh (by rw [comp_sum,← map_tower D]) hv hj hq hz
      obtain ⟨hpos,hlt⟩ := hx.main.low V hd hf hne
      exact Nat.not_odd_iff_even.mp fun he => hn (next_link K hh hv hd hj hq hz hpos hlt he)
    · exact h.drop hc.size hh V hv hj hl

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Cardinal

variable {K F M ι : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M] {a : Fin 9 → K} {x : ι → F} {n : ℕ}
  {U : OGr (algebraMap K M ∘ a) 3} {v : Fin 3 → Fin 9 → M}
  {r : Fin 3 → Fin 9}

omit [Algebra K F] [Algebra F M] [IsScalarTower K F M] in
lemma bounded_chart (h : BoundedSpace K U n) (hr : UnitRows r v) (he : rowSpace v = U.carrier) :
    dim K (flat v) ≤ n := by
  obtain ⟨T,hd,ht⟩ := h
  rw [← he] at ht
  exact (dim_le (T := T) (x := flat v) (fun i => (hr.defined T).mp ht _ _)).trans hd

lemma joint_chart (hx : coords K x = ⊤) (hd : Algebra.trdeg K F = ↑n)
    (h : JointSpace K U (algebraMap F M ∘ x) (6+n+1))
    (hr : UnitRows r v) (he : rowSpace v = U.carrier) :
    dim F (flat v) ≤ 7 := by
  obtain ⟨T,ht,hv,hp⟩ := h
  rw [← he] at hv
  have hh : dim K (Sum.elim (algebraMap F M ∘ x) (flat v)) ≤ ↑(6+n+1) := by
    apply le_trans _ ht
    apply dim_le
    rintro (i|i)
    · exact hp i
    · exact (hr.defined T).mp hv _ _
  rw [dim_with_generators hx,hd] at hh
  obtain ⟨l,hl⟩ := nat_card_of_bound (le_add_self.trans hh)
  rw [hl,← Nat.cast_add] at hh
  rw [hl]
  norm_cast at hh ⊢
  omega

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IsLocalRing IntermediateField

variable {K J D B H ι : Type} [Field K] [Field J] [Field D] [Field B] [Field H]
  [Algebra K J] [Algebra K D] [Algebra K B] [Algebra J D] [Fintype ι]
  [IsScalarTower K J D]
  {a : Fin 9 → K} {b : ι → K} {c : K} {z : ι → B} {u : Fin 3 → Fin 9 → B}
  {v : Fin 3 → Fin 9 → J} {p : Fin 3 → Fin 9 → D} {n m : ℕ}

lemma on_tower [Algebra K H] [Algebra J H] [IsScalarTower K J H] {x : ι → H} :
    On (algebraMap K J ∘ b) (algebraMap K J c) x ↔ On b c x := by
  simp only [On,Function.comp_apply,← IsScalarTower.algebraMap_apply]

lemma On.up [Algebra K H] [Algebra B H] [IsScalarTower K B H] (h : On b c z) :
    On b c (algebraMap B H ∘ z) := by
  unfold On at *
  simpa only [map_sum,map_mul,map_pow,Function.comp_apply,← IsScalarTower.algebraMap_apply]
    using congrArg (algebraMap B H) h

variable [Nontrivial ι] [CharZero K] (h : Data a b c z u v p n)

include h

theorem Data.descend (hl : Linked K z u v p m) : ∃ l, l < m ∧ Linked K z u v p l := by
  obtain ⟨M,_,_,_,_,_,_,_,_,hu,hx,ho,hm⟩ := hl
  have _ := charZero_of_injective_ringHom (algebraMap K J).injective
  have _ : IsScalarTower K J M := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K D M,IsScalarTower.algebraMap_apply K J D,
      ← IsScalarTower.algebraMap_apply]
  let x := algebraMap B M ∘ z
  have _ := finite_of_dim_zero hx
  have hd := h.full.degree x
  have he := (on_tower (J := J)).mpr (h.root.up (H := M))
  obtain ⟨E,_,_,_,_,q,f,W,hq,hc,hp⟩ := through h.nonsplit (fun i => (map_ne_zero_iff _ (algebraMap K J).injective).mpr (h.coeff i)) he hd
  let _ : Algebra K E := Algebra.compHom E (algebraMap K D)
  have _ : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K J E := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K D E,IsScalarTower.algebraMap_apply K J D,
      ← IsScalarTower.algebraMap_apply]
  have hx' : algebraMap B M ∘ Sum.elim z (flat u) = Sum.elim x (algebraMap D M ∘ flat p) := by
    rw [comp_sum,hu]
  obtain ⟨g,hg,hw⟩ := turn_place h.first hx' hp.main.base hp.inside hp.closed_pt.1
    (h.bound (on_tower.mp hq))
  let _ : Algebra B E := g.toAlgebra
  have _ : IsScalarTower K B E := IsScalarTower.of_algebraMap_eq fun k => (g.commutes k).symm
  have hh : algebraMap B E ∘ Sum.elim z (flat u) = Sum.elim q (algebraMap D E ∘ flat p) := hg
  have hb : Over B W := (over_range h.first).mp (by rw [hh]; exact hw)
  have ht := turn_degree h.both h.first hx' hh hp.main.base hb hp.inside
    hp.closed_pt.1 hp.closed_pt.2
  rw [← map_tower D] at ht
  have hs := h.smaller hh hc hp hb (ht ▸ ho)
  rw [← hd,hm] at hs
  exact hs

theorem Data.impossible (m : ℕ) : ¬ Linked K z u v p m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hl
    obtain ⟨l,hlt,h'⟩ := h.descend hl
    exact ih l hlt h'

end Nine.Descent

namespace Nine.Descent

open Geo Curve Five Module Cardinal IntermediateField

variable {K F M ι : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M] {a : Fin 9 → K} {x : ι → F}
  {u v : Fin 3 → Fin 9 → M} {n : ℕ}

lemma point_dim (hx : coords K x = ⊤) (hd : Algebra.trdeg K F = ↑n)
    (h : Sharp (algebraMap K F ∘ a) u v) (hv : dim K (flat v) = ↑(7+n)) :
    dim (frameField K v) (algebraMap F M ∘ x) = 0 := by
  have h1 := dim_with_generators hx (flat v)
  rw [dim_swap,dim_pair,hv,hd,h.base,Nat.cast_add,Nat.cast_ofNat,add_comm (7 : Cardinal)] at h1
  by_contra hn
  have he := (add_le_add le_rfl (Cardinal.one_le_iff_ne_zero.mpr hn)).trans h1.le
  have hlt : (↑(n+7) : Cardinal) + 1 ≤ ↑(n+7) := by
    simpa [Nat.cast_add] using he
  exact lt_irrefl _ (natCast_add_one_le_iff.mp hlt)

variable [CharZero K]

lemma frame_size (h : Sharp (algebraMap K F ∘ a) u v) (ha : ∀ i, a i ≠ 0)
    (hd : Algebra.trdeg K F = ↑n) : Algebra.trdeg K (frameField F u) = ↑(21+n) := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have he : Algebra.trdeg F (frameField F u) = 21 :=
    generic_dimension (map_ne_diag _ ha) h.first h.generic
  rw [← trdeg_add_eq K F,he,hd,Nat.cast_add,add_comm]
  norm_num

lemma full_data (h : Sharp (algebraMap K F ∘ a) u v) (ha : ∀ i, a i ≠ 0)
    {D : Type} [Field D] [Algebra K D] [Algebra D M] [IsScalarTower K D M]
    [Algebra (frameField K v) D] [IsScalarTower K (frameField K v) D]
    [IsScalarTower (frameField K v) D M] {p : Fin 3 → Fin 9 → D}
    (hg : coords (frameField K v) (flat p) = ⊤) (hu : extend (algebraMap D M) p = u) :
    FullFiber (algebraMap K (frameField K v) ∘ a) (own K v) p := by
  let J := frameField K v
  have he : extend (algebraMap D M) (extend (algebraMap J D) (own K v)) = v :=
    funext fun i => funext fun j => (IsScalarTower.algebraMap_apply J D M _).symm
  obtain ⟨r,hr⟩ := h.normalized
  refine ⟨map_ne_diag _ ha,h.second.down.own,⟨r,own_pivots K hr⟩,⟨?_,?_⟩,hg,?_⟩
  · apply IsoRows.pull (algebraMap D M)
    rw [show algebraMap D M ∘ algebraMap J D ∘ algebraMap K J ∘ a = algebraMap K M ∘ a from
      funext fun i => by simp only [Function.comp_apply,← IsScalarTower.algebraMap_apply]]
    change IsoRows _ (extend (algebraMap D M) p)
    rw [hu]
    exact h.first.down
  · rw [← scalar_intersection (algebraMap D M),rowSpace_map,rowSpace_map]
    change 2 ≤ finrank M (rowSpace (extend (algebraMap D M) p) ⊓
      rowSpace (extend (algebraMap D M) (extend (algebraMap J D) (own K v))) : Submodule M _)
    rw [hu,he,h.meeting]
  · rw [← dim_range (H := M) hg]
    have hh := h.fiber_down ha
    rw [← hu] at hh
    exact hh

end Nine.Descent

namespace Nine.Descent

open Geo Curve Five Module Cardinal IntermediateField

variable {K F M ι : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M] {a : Fin 9 → K} {x : ι → F}
  {u v : Fin 3 → Fin 9 → M} {n : ℕ} [CharZero K] [Fintype ι] [Nontrivial ι]
  {b : ι → K} {c : K}

theorem descent_pair (hn : Fintype.card ι = n+1) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) (hx : On b c x) (hg : coords K x = ⊤)
    (hd : Algebra.trdeg K F = ↑n) (h : Sharp (algebraMap K F ∘ a) u v)
    (hv : dim K (flat v) = ↑(7+n))
    (hs : NoPoint (algebraMap K (frameField K v) ∘ b) (algebraMap K (frameField K v) c))
    (ht : PassBelow a (rowSpace (own F u)) (algebraMap F (frameField F u) ∘ x) (6+n)) : Even (pairDeg F (flat u) (flat v)) := by
  by_contra ho
  let B := frameField F u
  let J := frameField K v
  let D := coords K (both u v)
  have hl : J ≤ D := by
    unfold D both
    rw [coords_sup]
    exact le_sup_right
  let _ : Algebra J D := (inclusion hl).toAlgebra
  have _ : IsScalarTower K J D := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower J D M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K B M := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K F B,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  let p := unpack (coord K (both u v) ∘ Sum.inl)
  let z := algebraMap F B ∘ x
  have hp : coords J (flat p) = ⊤ := by
    apply over_of_generators (p := flat (own K v)) (K := K) (coords_top K (flat v))
    rw [coords_sup K (algebraMap J D ∘ flat (own K v)) (flat p),sup_comm,← coords_sup]
    rw [show Sum.elim (flat p) (algebraMap J D ∘ flat (own K v)) = coord K (both u v) from
      funext fun i => by cases i <;> rfl]
    exact coords_top K _
  have hh : Data a b c z (own F u) (own K v) p n :=
    ⟨ha,hb,hc,hn,hx.up,hs,⟨h.first.own.rank,ht⟩,full_data h ha hp rfl,
      generated_pair hg (flat u),coords_top K (flat v),frame_size h ha hd,hv⟩
  rw [pairDeg_eq] at ho
  apply hh.impossible (finrank D (coords D (algebraMap F M ∘ x)))
  exact ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,rfl,point_dim (x := x) (v := v) hg hd h hv,Nat.not_even_iff_odd.mp ho,rfl⟩

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Cardinal IntermediateField

variable {K F M L ι : Type} [Field K] [Field F] [Field M] [Field L]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  {a : Fin 9 → K} {x : ι → F} {n : ℕ}

def PairEven (F : Type) [Field F] [Algebra K F] (a : Fin 9 → K) (n : ℕ) : Prop :=
  ∀ (N : Type) [Field N] [Algebra F N] [Algebra K N] [IsScalarTower K F N]
    (u v : Fin 3 → Fin 9 → N), Sharp (algebraMap K F ∘ a) u v →
    dim K (flat v) ≤ n → Even (pairDeg F (flat u) (flat v))

variable [CharZero K]

lemma PairEven.over (h : PairEven F a (6+n)) (ha : ∀ i, a i ≠ 0)
    (hx : coords K x = ⊤) (hd : Algebra.trdeg K F = ↑n)
    {u : Fin 3 → Fin 9 → M} (hu : IsoRows (algebraMap K M ∘ a) u)
    (hg : GenericRows (algebraMap K F ∘ a) u)
    {U : OGr (algebraMap K M ∘ a) 3} (hb : BoundedSpace K U (6+n))
    (hj : JointSpace K U (algebraMap F M ∘ x) (6+n+1))
    (hm : 2 ≤ finrank M (rowSpace u ⊓ U.carrier : Submodule M _)) :
    Even (finrank (frameField F u) M) := by
  obtain ⟨p,v,hp,hv⟩ := chart U.carrier U.dim
  have hv' := joint_chart hx hd hj hp hv
  have hkv := bounded_chart hb hp hv
  have he : algebraMap F M ∘ algebraMap K F ∘ a = algebraMap K M ∘ a :=
    funext fun i => (IsScalarTower.algebraMap_apply K F M _).symm
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  let T : OGr (algebraMap F M ∘ algebraMap K F ∘ a) 3 := ⟨U.carrier,U.dim,by rw [he]; exact U.perp⟩
  have hs : SmallSpace F T :=
    ⟨frameField F v,hv',show DefinedOver U.carrier _ from by
      rw [← hv]; exact (hp.defined _).mpr fun i j => (coord F (flat v) (i,j)).property⟩
  obtain ⟨w,hw,hw'⟩ := normalize_incident (map_ne_diag _ ha) (by rw [he]; exact hu) hg hs hm
  obtain ⟨r,hr⟩ := hw.normalized
  have hc := h M u w hw (bounded_chart hb hr hw')
  rw [pairDeg_eq] at hc
  rw [← finrank_mul_finrank (frameField F u) (frameField (frameField F u) w)]
  exact hc.mul_right _

variable [Algebra K L] [Algebra F L] [IsScalarTower K F L]

theorem PairEven.passes (h : PairEven F a (6+n)) (ha : ∀ i, a i ≠ 0)
    (hx : coords K x = ⊤) (hd : Algebra.trdeg K F = ↑n)
    {u : Fin 3 → Fin 9 → L} (hu : IsoRows (algebraMap K L ∘ a) u)
    (hg : GenericRows (algebraMap K F ∘ a) u)
    (hf : frameField F u = ⊤) :
    PassBelow a (rowSpace u) (algebraMap F L ∘ x) (6+n) := by
  intro B _ _ _ _ _ U hs hj hm
  let _ : Algebra F B := Algebra.compHom B (algebraMap F L)
  have _ : IsScalarTower F L B := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K F B := IsScalarTower.of_algebraMap_eq fun t => by
    rw [IsScalarTower.algebraMap_apply K L B,IsScalarTower.algebraMap_apply K F L,
      ← IsScalarTower.algebraMap_apply]
  let f := IsScalarTower.toAlgHom F L B
  let w := Five.extend (algebraMap L B) u
  have hi : IsoRows (algebraMap K B ∘ a) w := (hu.map _).down
  rw [rowSpace_map] at hm
  have he := h.over ha hx hd hi (hg.map f) hs hj hm
  rw [← degree_generated (M := B) (K := F) hf]
  exact he

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module

variable {K F M ι : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M] {a : Fin 9 → K} {x : ι → F}
  {u v : Fin 3 → Fin 9 → M} {n : ℕ} [CharZero K] [Fintype ι] [Nontrivial ι]
  {b : ι → K} {c : K}

theorem projection_step (hn : Fintype.card ι = n+1) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) (hx : On b c x) (hg : coords K x = ⊤)
    (hd : Algebra.trdeg K F = ↑n) (h : Sharp (algebraMap K F ∘ a) u v)
    (hv : dim K (flat v) = ↑(7+n))
    (hs : NoPoint (algebraMap K (frameField K v) ∘ b) (algebraMap K (frameField K v) c))
    (ht : PairEven F a (6+n)) : Even (pairDeg F (flat u) (flat v)) := by
  apply descent_pair hn ha hb hc hx hg hd h hv hs
  exact ht.passes ha hg hd h.first.own.down h.generic.own (coords_top F (flat u))

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Five MvPolynomial

variable {J D M N ι : Type} [Field J] [Field D] [Field M] [Field N]
  [Algebra J D] [Algebra D M] [Algebra J M] [IsScalarTower J D M]
  [Algebra D N] [Algebra J N] [IsScalarTower J D N]
  {a : Fin 9 → J} {p : Fin 3 → Fin 9 → D} [CharZero J]
  {x : ι → M} {y : ι → N}

lemma generic_of_size (ha : ∀ i, a i ≠ 0) (hp : IsoRows (algebraMap J D ∘ a) p)
    (hd : 21 ≤ dim J (flat p)) : GenericRows a p := by
  obtain ⟨L,_,_,w,hw,hg⟩ := generic_exists ha
  intro P he
  apply hg P
  exact no_drop (fun Q hQ => hg Q hQ D p hp) ((hw.upper ha).trans hd) P he

variable (ha : ∀ i, a i ≠ 0) (hp : IsoRows (algebraMap J D ∘ a) p)
  (hg : GenericRows a p)

include ha hp hg

end Nine.Descent

namespace Nine.Descent

open Geo Curve Five Module IntermediateField

variable {K F M : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
  [Algebra K M] [IsScalarTower K F M] [CharZero K]
  {a : Fin 9 → K} {u v : Fin 3 → Fin 9 → M} {r : K}

lemma conic_stable {α β : K} {q : Fin 2 → F} (ha : ∀ i, a i ≠ 0)
    (hp : IncidenceObstruction a) (hα : α ≠ 0) (hβ : β ≠ 0) (hx : ConicPoint α β q)
    (hg : coords K q = ⊤) (h : Sharp (algebraMap K F ∘ a) u v) (hd : dim K (flat v) ≤ 7) :
    Even (pairDeg F (flat u) (flat v)) := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have h' := h.restrict ha hd
  have h1 : (↑(21 : ℕ) : Cardinal) ≤ dim F (flat u) := by
    norm_num
    exact h.generic.lower (map_ne_diag _ ha)
  rw [degree_after_conic hα hβ hx hg h1 (by rw [h'.pair_dim]; norm_num)]
  exact h'.even_pair ha hp

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module Cardinal IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {n : ℕ} {b : Fin (n+1) → K} {c : K} {x : Fin (n+1) → F}

theorem on_dimension (hb : b 0 ≠ 0) (hx : On b c x) :
    dim K x = dim K (x ∘ Fin.succ) := by
  let T := coords K (x ∘ Fin.succ)
  have hl : dim K (x ∘ Fin.succ) ≤ dim K x := by
    exact dim_le (T := coords K x) fun i => (coord K x i.succ).property
  apply le_antisymm _ hl
  have hz : x 0 ^ 2 ∈ T := by
    have hn : algebraMap K F (b 0) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).mpr hb
    rw [On,Fin.sum_univ_succ] at hx
    rw [show x 0 ^ 2 = (algebraMap K F c -
        ∑ i : Fin n, algebraMap K F (b i.succ) * x i.succ ^ 2) / algebraMap K F (b 0) by
      apply (eq_div_iff hn).mpr
      rw [← hx,add_sub_cancel_right,mul_comm]]
    apply T.div_mem _ (T.algebraMap_mem _)
    apply T.sub_mem (T.algebraMap_mem _)
    exact sum_mem fun i _ => T.mul_mem (T.algebraMap_mem _) (pow_mem (coord K (x ∘ Fin.succ) i).property _)
  have _ : FiniteDimensional T (coords T x) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      exact IsIntegral.of_pow (by decide : 0 < 2) (isIntegral_algebraMap (x := (⟨_,hz⟩ : T)))
    | succ i => exact isIntegral_algebraMap (x := coord K (x ∘ Fin.succ) i)
  have ht := dim_tower T x
  rw [show dim T x = 0 from trdeg_eq_zero,add_zero] at ht
  exact ht

lemma on_free (hb : b 0 ≠ 0) (hx : On b c x) (hg : coords K x = ⊤)
    (hd : Algebra.trdeg K F = ↑n) : AlgebraicIndependent K (x ∘ Fin.succ) := by
  apply independent_of_trdeg
  change #(Fin n) ≤ dim K (x ∘ Fin.succ)
  rw [← on_dimension hb hx,dim,hg,topEquiv.trdeg_eq,hd,Cardinal.mk_fintype,Fintype.card_fin]

end Nine.Descent

namespace Nine.Descent

open Geo Curve Module IntermediateField MvPolynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m n : ℕ}

lemma variables_embed {x : Fin n → L} (hi : AlgebraicIndependent K x)
    (hg : coords K x = ⊤) :
    let R := MvPolynomial (Fin n) K
    let E := FractionRing R
    ∃ f : L →ₐ[K] E, f ∘ x = algebraMap R E ∘ X := by
  intro R E
  let g := IsScalarTower.toAlgHom K R E
  exact generated_embed (independent_same hi
    ((algebraicIndependent_X (Fin n) K).map' (f := g) (IsFractionRing.injective R E))) hg

lemma pure_noZero [Infinite K] {x : Fin m → L} (hi : AlgebraicIndependent K x)
    (hg : coords K x = ⊤) {a : Fin n → K} (ha : NoZero a) : NoZero (algebraMap K L ∘ a) := by
  obtain ⟨f,_⟩ := variables_embed hi hg
  intro v hv
  have he := congrArg f hv
  simp only [Function.comp_apply,map_sum,map_mul,map_pow,map_zero,f.commutes] at he
  have hz := anisotropic_pure (m := m) a ha (f ∘ v) he
  exact funext fun i => f.injective ((congrFun hz i).trans (map_zero f).symm)

end Nine.Descent

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K L : Type} [Field K] [Field L] {m k n : ℕ}
  {b : Fin m → K} {x : Fin m → K}

def Bound (b x : Fin m → K) (k : ℕ) : Prop :=
  ∀ W : Submodule K (Fin m → K), (∀ u ∈ W, ∀ v ∈ W, B b u v = 0) →
    (∀ v ∈ W, B b x v = 0) → finrank K W ≤ k

lemma witt_sub (h : WittBound b k) {W : Submodule K (Fin m → K)}
    (hw : ∀ u ∈ W, ∀ v ∈ W, B b u v = 0) : finrank K W ≤ k :=
  h W W.subtype Subtype.val_injective (fun u v => hw _ u.property _ v.property)

lemma witt_of_sub (h : ∀ W : Submodule K (Fin m → K),
    (∀ u ∈ W, ∀ v ∈ W, B b u v = 0) → finrank K W ≤ k) : WittBound b k := by
  intro V _ _ _ f hi hf
  rw [← LinearMap.finrank_range_of_inj hi]
  apply h
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  exact hf u v

lemma bound_zero : Bound b 0 k ↔ WittBound b k :=
  ⟨fun h => witt_of_sub fun W hw => h W hw (by simp [B]),fun h _ hw _ => witt_sub h hw⟩

lemma bound_of_witt (h : WittBound b k) (x : Fin m → K) : Bound b x k :=
  fun _ hw _ => witt_sub h hw

lemma bound_mono (h : Bound b x n) (hl : n ≤ k) : Bound b x k :=
  fun W hw hp => (h W hw hp).trans hl

lemma witt_mono (h : WittBound b n) (hl : n ≤ k) : WittBound b k :=
  fun V _ _ _ f hi hf => (h V f hi hf).trans hl

lemma witt_iff : WittBound b k ↔ ∀ n, IsotropicSpace b n → n ≤ k := by
  refine ⟨fun h _ => h.le,fun h => witt_of_sub ?_⟩
  exact fun W hw => h _ (space_iff.mpr ⟨W,rfl,hw⟩)

lemma witt_half (hb : ∀ i, b i ≠ 0) : WittBound b (m/2) := by
  apply witt_of_sub
  intro W hw
  have hl : W ≤ perp b W := fun _ hv =>
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hu => hw _ hu _ hv
  have hd := finrank_mono hl
  rw [perp_rank hb] at hd
  omega

lemma Bound.down (f : K →+* L) (h : Bound (f ∘ b) (f ∘ x) k) : Bound b x k := by
  intro W hw hp
  rw [← reduceSpace_dim f]
  apply h
  · exact integral_perp f (a := b) hw
  · have hl : reduceSpace f W ≤ (OGr.pair (f ∘ b) (f ∘ x)).ker := by
      apply span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      apply LinearMap.mem_ker.mpr
      change B (f ∘ b) (f ∘ x) (f ∘ u) = 0
      rw [map_B,hp _ hu,map_zero]
    exact fun y hy => LinearMap.mem_ker.mp (hl hy)

lemma witt_down (f : K →+* L) (h : WittBound (f ∘ b) k) : WittBound b k :=
  bound_zero.mp (Bound.down f (bound_of_witt h _))

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K L : Type} [Field K] [Field L] {m k n : ℕ}
  {b : Fin m → K} {x : Fin m → K}

lemma noZero_of_bound (h : WittBound b 0) : NoZero b := by
  intro x hx
  by_contra hn
  have hz : B b x x = 0 := (Five.self b x).trans hx
  have hl : finrank K (K ∙ x) ≤ 0 := by
    apply witt_sub h
    intro u hu v hv
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hv
    rw [B_smul_right,Five.symm,B_smul_right,hz,mul_zero,mul_zero]
  rw [finrank_span_singleton hn] at hl
  omega

lemma witt_extension [NeZero (2 : K)] (f : K →+* L)
    (keep : ∀ {j : ℕ} (d : Fin j → K), NoZero d → NoZero (f ∘ d))
    (hb : ∀ i, b i ≠ 0) (h : WittBound b k) : WittBound (f ∘ b) k := by
  induction k generalizing m with
  | zero => exact (keep b (noZero_of_bound h)).witt
  | succ k ih =>
    by_cases hz : NoZero b
    · exact witt_mono (keep b hz).witt (Nat.zero_le _)
    match m with
    | 0 => exact witt_mono (witt_half (map_ne_diag f hb)) (by omega)
    | 1 => exact witt_mono (witt_half (map_ne_diag f hb)) (by omega)
    | m+2 =>
      obtain ⟨c,d,hd⟩ := split_hyp b hb hz
      have ht : WittBound d k := witt_iff.mpr fun j hj =>
        Nat.le_of_succ_le_succ (h.le (hd.space (hj.add_hyp c)))
      obtain ⟨hc,hne⟩ := frame_hyp_ne hd
      apply (hd.map f).witt
      rw [hyp_map]
      exact (ih hne ht).add_hyp ((map_ne_zero_iff _ f.injective).mpr hc)

variable [Algebra K L] [CharZero K]

lemma witt_pure {t : Fin n → L} (hi : AlgebraicIndependent K t) (hg : coords K t = ⊤)
    (hb : ∀ i, b i ≠ 0) (h : WittBound b k) : WittBound (algebraMap K L ∘ b) k :=
  witt_extension _ (fun _ h => pure_noZero hi hg h) hb h

lemma witt_odd (ho : Odd (finrank K L)) (hb : ∀ i, b i ≠ 0) (h : WittBound b k) :
    WittBound (algebraMap K L ∘ b) k := by
  have _ : FiniteDimensional K L := finite_of_finrank_pos ho.pos
  exact witt_extension _ (fun _ h => h.odd ho) hb h

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Polynomial IsLocalRing

theorem simple_param (L : Type) [Field L] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra L R)
      (r : R →ₐ[L] L) (z : R), r z = 0 ∧ Transcendental L z ∧
        ∀ u, r u = 0 → z ∣ u := by
  let p := (idealX L).asIdeal
  let R := Localization.AtPrime p
  let f := algebraMap L[X] R
  have hf : Function.Injective f := IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  have _ : IsDiscreteValuationRing R :=
    @IsDedekindDomainDvr.is_dvr_at_nonzero_prime L[X] _ (inferInstanceAs (IsDomain L[X]))
      inferInstance p (idealX L).ne_bot inferInstance
  let g : L[X] →+* L := constantCoeff
  have hg (s : p.primeCompl) : IsUnit (g s.val) :=
    isUnit_iff_ne_zero.mpr fun h => s.property (by
      have hp : RingHom.ker g ≤ p := le_of_eq ker_constantCoeff
      exact hp h)
  let r : R →+* L := IsLocalization.lift hg
  have he (z) : r (f z) = g z := IsLocalization.lift_eq _ _
  let ρ : R →ₐ[L] L :=
    { r with
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply L L[X] R]
        exact (he (C a)).trans (by simp [g]) }
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, ρ, f X,
    (he X).trans (by simp [g]), ?_⟩
  refine ⟨(transcendental_algebraMap_iff hf).mpr (Polynomial.transcendental_X L),?_⟩
  intro u hu
  have h : u ∈ maximalIdeal R := fun ht => (ht.map ρ).ne_zero hu
  have heq : maximalIdeal R = Ideal.span {f X} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R]
    change Ideal.map f (idealX L).asIdeal = _
    rw [idealX_span,Ideal.map_span,Set.image_singleton]
  rw [heq,Ideal.mem_span_singleton] at h
  exact h

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K R H : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  [Field H] [Algebra R H] [IsFractionRing R H] {m : ℕ}
  {b e f : Fin m → K} {z : R}

def perturb (e f : Fin m → K) (z : R) : Fin m → R :=
  fun i => algebraMap K R (e i) + z * algebraMap K R (f i)

lemma first_order [NeZero (2 : K)] (r : R →ₐ[K] K)
    (hz : z ≠ 0) (hr : r z = 0) (hs : ∀ u, r u = 0 → z ∣ u)
    (he : B b e e = 0) (hf : B b e f ≠ 0) (v : Fin m → R) (hv : r ∘ v = e)
    (hv' : B (algebraMap R H ∘ algebraMap K R ∘ b) (algebraMap R H ∘ v) (algebraMap R H ∘ v) = 0)
    (hp : B (algebraMap R H ∘ algebraMap K R ∘ b)
      (algebraMap R H ∘ perturb e f z) (algebraMap R H ∘ v) = 0) : False := by
  let i := algebraMap K R
  have h1 : ∑ j, i (b j) * v j * v j = 0 := by
    apply IsFractionRing.injective R H
    rw [map_sum,map_zero]
    simp only [map_mul]
    exact hv'
  have h2 : ∑ j, i (b j) * (i (e j) + z * i (f j)) * v j = 0 := by
    apply IsFractionRing.injective R H
    rw [map_sum,map_zero]
    simp only [map_mul]
    exact hp
  have h3 : ∑ j, i (b j) * i (e j) * i (e j) = 0 := by
    simpa only [B,map_sum,map_mul,map_zero] using congrArg i he
  choose d hd using fun j => hs (v j - i (e j))
    (by rw [map_sub,r.commutes,Algebra.algebraMap_self_apply,show r (v j) = e j from congrFun hv j,sub_self])
  have h4 : z * (z * (∑ j, i (b j) * d j * d j) - 2 * (∑ j, i (b j) * v j * i (f j))) = 0 := by
    calc
      _ = (∑ j, i (b j) * v j * v j) + (∑ j, i (b j) * i (e j) * i (e j)) -
          2 * (∑ j, i (b j) * (i (e j) + z * i (f j)) * v j) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [show v j = z*d j + i (e j) from (sub_eq_iff_eq_add.mp (hd j))]
        ring
      _ = 0 := by rw [h1,h2,h3]; ring
  have h5 := congrArg r ((mul_eq_zero.mp h4).resolve_left hz)
  simp only [map_sub,map_mul,map_sum,map_zero,map_ofNat,hr,zero_mul,zero_sub,neg_eq_zero,
    show ∀ j, r (v j) = e j from fun j => congrFun hv j,show ∀ c, r (i c) = c from r.commutes] at h5
  exact hf ((mul_eq_zero.mp h5).resolve_left (two_ne_zero' K))

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K R H : Type} [Field K] [CommRing R] [Algebra K R] [Field H] [Algebra R H]
  {m k : ℕ} {b e f : Fin m → K} {z : R}

lemma reduce_lift (r : R →ₐ[K] K) (W : Submodule H (Fin m → H))
    (he : e ∈ reduceSpace r.toRingHom W) :
    ∃ v : Fin m → R, algebraMap R H ∘ v ∈ W ∧ r ∘ v = e := by
  induction he using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨v,hv,rfl⟩
  | zero =>
    refine ⟨0,?_,?_⟩
    · simp only [Function.comp_def,Pi.zero_apply,map_zero]; exact W.zero_mem
    · ext
      simp
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    refine ⟨u + v,?_,?_⟩
    · simp only [Function.comp_def,Pi.add_apply,map_add]; exact W.add_mem hu hv
    · ext
      simp
  | smul a v _ hv =>
    obtain ⟨u,hu,rfl⟩ := hv
    refine ⟨algebraMap K R a • u,?_,?_⟩
    · simp only [Function.comp_def,Pi.smul_apply,smul_eq_mul,map_mul]; exact W.smul_mem (algebraMap R H (algebraMap K R a)) hu
    · ext
      simp

lemma plus_line (h : WittBound b (k+1)) {W : Submodule K (Fin m → K)}
    (ho : ∀ x ∈ W, ∀ y ∈ W, B b x y = 0) (he : e ∉ W) (hz : B b e e = 0)
    (hp : ∀ x ∈ W, B b e x = 0) : finrank K W ≤ k := by
  have hi : ∀ x ∈ W ⊔ K ∙ e, ∀ y ∈ W ⊔ K ∙ e, B b x y = 0 := by
    intro u hu v hv
    obtain ⟨z, hzw, _, h1, rfl⟩ := mem_sup.mp hu
    obtain ⟨y, hyw, _, h2, rfl⟩ := mem_sup.mp hv
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp h1
    obtain ⟨d, rfl⟩ := mem_span_singleton.mp h2
    rw [right_add, B_smul_right, Five.symm, right_add, B_smul_right, Five.symm b y e,
      Five.symm b _ e, right_add, B_smul_right, hz, hp _ hzw, hp _ hyw, ho _ hyw _ hzw]
    ring
  have hd := disjoint_span_singleton_of_notMem he
  have hn : e ≠ 0 := fun hh => he (hh ▸ W.zero_mem)
  have ht := finrank_sup_add_finrank_inf_eq W (K ∙ e)
  rw [hd.eq_bot,finrank_bot,finrank_span_singleton hn] at ht
  have hu := witt_sub h hi
  omega

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K R H : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  [ValuationRing R] [Field H] [Algebra R H] [IsFractionRing R H] {m k : ℕ}
  {b e f : Fin m → K} {z : R} [NeZero (2 : K)]

lemma tangent_bound (r : R →ₐ[K] K) (hz : z ≠ 0) (hr : r z = 0) (hs : ∀ u, r u = 0 → z ∣ u)
    (he : B b e e = 0) (hf : B b e f ≠ 0) (h : WittBound b (k+1)) :
    Bound (algebraMap R H ∘ algebraMap K R ∘ b) (algebraMap R H ∘ perturb e f z) k := by
  intro W hw hp
  rw [← reduceSpace_dim r.toRingHom]
  apply plus_line h _ _ he
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := reduce_lift r W hy
    have hv' : ∑ j, algebraMap K R (b j) * perturb e f z j * v j = 0 := by
      apply IsFractionRing.injective R H
      rw [map_sum,map_zero]
      simp only [map_mul]
      exact hp _ hv
    simpa [B,perturb,hr] using congrArg r hv'
  · have hh := integral_perp r.toRingHom (a := algebraMap K R ∘ b) hw
    rwa [show r.toRingHom ∘ algebraMap K R ∘ b = b from funext fun i => r.commutes _] at hh
  · intro hh
    obtain ⟨v,hv,hv'⟩ := reduce_lift r W hh
    exact first_order r hz hr hs he hf v hv' (hw _ hv _ hv) (hp _ hv)

lemma tangent_exists (he : B b e e = 0) (hf : B b e f ≠ 0) (h : WittBound b (k+1)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (t : L), Transcendental K t ∧
      Bound (algebraMap K L ∘ b) (perturb e f t) k := by
  obtain ⟨S,_,_,_,_,r,z,hr,ht,hs⟩ := simple_param K
  let L := FractionRing S
  let t := algebraMap S L z
  have hh := tangent_bound (H := L) r (show z ≠ 0 by rintro rfl; exact ht isAlgebraic_zero) hr hs he hf h
  have hi : Transcendental K t :=
    (transcendental_algebraMap_iff (IsFractionRing.injective S L)).mpr ht
  refine ⟨L,inferInstance,inferInstance,t,hi,?_⟩
  rw [show algebraMap S L ∘ algebraMap K S ∘ b = algebraMap K L ∘ b from
    funext fun i => (IsScalarTower.algebraMap_apply K S L _).symm] at hh
  rw [show algebraMap S L ∘ perturb e f z = perturb e f t from by
    ext i
    simp only [Function.comp_apply,perturb,map_add,map_mul,← IsScalarTower.algebraMap_apply,t]] at hh
  exact hh

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Cardinal

variable {K L H : Type} [Field K] [Field L] [Field H]
  [Algebra K L] [Algebra L H] [Algebra K H] [IsScalarTower K L H] {n m : ℕ} {t : H}

lemma perturb_free {w : Fin n → L} (hw : AlgebraicIndependent K w)
    (e : Fin n → K) (ht : Transcendental L t) :
    AlgebraicIndependent K (perturb (algebraMap K L ∘ e) w t) := by
  let z := fun _ : Unit => t
  let y := perturb (algebraMap K L ∘ e) w t
  let T := coords K (Sum.elim z y)
  have hz : AlgebraicIndependent L z := algebraicIndependent_unique_type_iff.mpr ht
  have hu := independent_dim (hw.sumElim_comp hz)
  have hl : dim K (Sum.elim z (algebraMap L H ∘ w)) ≤ dim K (Sum.elim z y) := by
    apply dim_le (T := T)
    have h1 : t ∈ T := (coord K (Sum.elim z y) (.inl ())).property
    have ht0 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
    rintro (_|i)
    · exact h1
    · have he : y i ∈ T := (coord K (Sum.elim z y) (.inr i)).property
      have hh := T.div_mem (T.sub_mem he (T.algebraMap_mem (e i))) h1
      simp only [y,perturb,Function.comp_apply,← IsScalarTower.algebraMap_apply,
        add_sub_cancel_left,mul_div_cancel_left₀ _ ht0] at hh
      exact hh
  have hy : AlgebraicIndependent K (Sum.elim z y) := independent_of_trdeg _ (hu.ge.trans hl)
  exact hy.comp Sum.inr Sum.inr_injective

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]
  {m n k : ℕ} {b e : Fin m → K} {v : Fin m → L} {π : Fin n → Fin m}

lemma slide (hb : ∀ i, b i ≠ 0) (h : WittBound b (k+1))
    (he : B b e e = 0) (hf : B (algebraMap K L ∘ b) (algebraMap K L ∘ e) v ≠ 0)
    (hi : AlgebraicIndependent K (v ∘ π)) (hg : coords K (v ∘ π) = ⊤)
    (ht : ∀ (H : Type) [Field H] [Algebra L H] [Algebra K H] [IsScalarTower K L H]
      (t : H) (g : L →ₐ[K] H), g ∘ (v ∘ π) = perturb (algebraMap K L ∘ (e ∘ π)) (v ∘ π) t →
      g ∘ v = perturb (algebraMap K L ∘ e) v t) :
    Bound (algebraMap K L ∘ b) v k := by
  have _ := charZero_of_injective_ringHom (algebraMap K L).injective
  have he' : B (algebraMap K L ∘ b) (algebraMap K L ∘ e) (algebraMap K L ∘ e) = 0 := by
    rw [map_B,he,map_zero]
  obtain ⟨H,_,_,t,ht',hc⟩ := tangent_exists he' hf (witt_pure hi hg hb h)
  let _ : Algebra K H := Algebra.compHom H (algebraMap K L)
  have _ : IsScalarTower K L H := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨g,hg'⟩ := generated_embed (independent_same hi (perturb_free hi (e ∘ π) ht')) hg
  apply Bound.down g.toRingHom
  change Bound (g ∘ algebraMap K L ∘ b) (g ∘ v) k
  rw [ht H t g hg',show g ∘ algebraMap K L ∘ b = algebraMap K H ∘ b from
    funext fun i => g.commutes (b i)]
  exact hc

omit [CharZero K] in
lemma independent_pair (hb : ∀ i, b i ≠ 0) (hi : AlgebraicIndependent K v)
    (he : e ≠ 0) : B (algebraMap K L ∘ b) (algebraMap K L ∘ e) v ≠ 0 := by
  obtain ⟨i,hne⟩ := Function.ne_iff.mp he
  let P : MvPolynomial (Fin m) K := ∑ j, MvPolynomial.C (b j * e j) * MvPolynomial.X j
  intro hz
  have hp : MvPolynomial.aeval v P = 0 := by
    simp only [P,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
    exact hz
  have hh := congrArg (MvPolynomial.aeval (Pi.single i 1 : Fin m → K))
    (algebraicIndependent_iff.mp hi P hp)
  simp [P,Pi.single_apply] at hh
  exact hne (hh.resolve_left (hb i))

theorem free_bound (hb : ∀ i, b i ≠ 0) (h : WittBound b (k+1))
    (hi : AlgebraicIndependent K v) (hg : coords K v = ⊤) :
    Bound (algebraMap K L ∘ b) v k := by
  by_cases hz : NoZero b
  · exact bound_mono (bound_of_witt (pure_noZero hi hg hz).witt v) (Nat.zero_le _)
  unfold NoZero at hz
  push Not at hz
  obtain ⟨e,he,hn⟩ := hz
  exact slide (π := id) hb h ((Five.self _ _).trans he) (independent_pair hb hi hn) hi hg
    (fun _ _ _ _ _ _ _ heq => heq)

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K : Type} [Field K] {m k : ℕ} {b x : Fin m → K}

lemma extra_point (h : ¬ WittBound b 1) (x : Fin m → K) :
    ∃ e, e ∉ K ∙ x ∧ B b e e = 0 ∧ B b x e = 0 := by
  rw [witt_iff] at h
  push Not at h
  obtain ⟨n,hn,hl⟩ := h
  obtain ⟨W⟩ := space_iff.mp hn
  let p := OGr.pair b x
  let T := W.carrier ⊓ p.ker
  have ht : 0 < finrank K T := by
    have he := finrank_sup_add_finrank_inf_eq W.carrier p.ker
    have hf := LinearMap.finrank_range_add_finrank_ker p
    have hr := Submodule.finrank_le p.range
    rw [Module.finrank_self] at hr
    have hs := Submodule.finrank_le (W.carrier ⊔ p.ker : Submodule K _)
    rw [W.dim] at he
    unfold T
    omega
  by_contra! hh
  have hi : T ≤ K ∙ x := by
    intro e he
    by_contra hn'
    exact hh e hn' (W.perp e he.1 e he.1) (LinearMap.mem_ker.mp he.2)
  have hu : finrank K (K ∙ x) ≤ 1 := by
    by_cases h0 : x = 0
    · rw [h0,span_zero_singleton,finrank_bot]; exact Nat.zero_le _
    · exact (finrank_span_singleton h0).le
  have he : T = K ∙ x := eq_of_le_of_finrank_le hi (by omega)
  have hx : x ∈ W.carrier := (show T ≤ W.carrier from inf_le_left)
    (he.symm ▸ mem_span_singleton_self x)
  have hw : W.carrier ≤ T :=
    fun y hy => ⟨hy,LinearMap.mem_ker.mpr (W.perp x hx y hy)⟩
  exact hl.not_ge (W.dim.ge.trans ((finrank_mono (hw.trans hi)).trans hu))

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}
  {b x e : Fin (m+1) → K} {v w : Fin (m+1) → L}

lemma through_pair (hb : ∀ i, b i ≠ 0) (hx : x (Fin.last m) = 1)
    (hv : B (algebraMap K L ∘ b) (algebraMap K L ∘ x) v = 0)
    (hi : AlgebraicIndependent K (v ∘ Fin.castSucc))
    (he : e ∉ K ∙ x) :
    B (algebraMap K L ∘ b) (algebraMap K L ∘ e) v ≠ 0 := by
  let c := e (Fin.last m)
  let u := e - c • x
  have hu : u (Fin.last m) = 0 := by simp [u,hx,c]
  have hn : u ∘ Fin.castSucc ≠ 0 := by
    intro hh
    apply he
    refine mem_span_singleton.mpr ⟨c,?_⟩
    apply Eq.symm
    apply sub_eq_zero.mp
    funext i
    cases i using Fin.lastCases with
    | last => exact hu
    | cast i => exact congrFun hh i
  intro hz
  apply independent_pair (b := b ∘ Fin.castSucc) (fun _ => hb _) hi hn
  have hh : B (algebraMap K L ∘ b) (algebraMap K L ∘ u) v = 0 := by
    rw [show algebraMap K L ∘ u = algebraMap K L ∘ e -
        algebraMap K L c • (algebraMap K L ∘ x) from by ext i; simp only [u,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul],
      Five.symm,B_sub_right,B_smul_right,Five.symm _ v,Five.symm _ v,hv,hz]
    ring
  rw [B,Fin.sum_univ_castSucc] at hh
  simp only [Function.comp_apply,hu,map_zero,mul_zero,zero_mul,add_zero] at hh
  exact hh

lemma normal_unique (hb : ∀ i, b i ≠ 0) (hx : x (Fin.last m) = 1)
    (hv : B (algebraMap K L ∘ b) (algebraMap K L ∘ x) v = 0)
    (hw : B (algebraMap K L ∘ b) (algebraMap K L ∘ x) w = 0)
    (he : v ∘ Fin.castSucc = w ∘ Fin.castSucc) : v = w := by
  have he' (i : Fin m) : v i.castSucc = w i.castSucc := congrFun he i
  funext i
  cases i using Fin.lastCases with
  | cast j => exact he' j
  | last =>
    rw [B,Fin.sum_univ_castSucc] at hv hw
    simp only [Function.comp_apply,hx,map_one,mul_one,he'] at hv hw
    exact mul_left_cancel₀ (show algebraMap K L (b (Fin.last m)) ≠ 0 from
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hb _)) (add_left_cancel (hv.trans hw.symm))

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m k : ℕ}
  {b x : Fin (m+1) → K} {v : Fin (m+1) → L} [CharZero K]

theorem fixed_bound (hb : ∀ i, b i ≠ 0) (hx : x (Fin.last m) = 1)
    (h : WittBound b (k+1)) (hk : 1 ≤ k)
    (hv : B (algebraMap K L ∘ b) (algebraMap K L ∘ x) v = 0)
    (hi : AlgebraicIndependent K (v ∘ Fin.castSucc))
    (hg : coords K (v ∘ Fin.castSucc) = ⊤) : Bound (algebraMap K L ∘ b) v k := by
  by_cases hz : WittBound b 1
  · exact bound_of_witt (witt_pure hi hg hb (witt_mono hz hk)) v
  obtain ⟨e,he,he',he''⟩ := extra_point hz x
  apply slide hb h he' (through_pair hb hx hv hi he) hi hg
  intro H _ _ _ _ t g heq
  apply normal_unique hb hx _ _ heq
  · have hh := map_B g.toRingHom (algebraMap K L ∘ b) (algebraMap K L ∘ x) v
    have hc (w : Fin (m+1) → K) : g.toRingHom ∘ algebraMap K L ∘ w = algebraMap K H ∘ w :=
      funext fun i => g.commutes _
    rw [hv,map_zero,hc,hc] at hh
    exact hh
  · let f := algebraMap L H
    have hc (w : Fin (m+1) → K) : algebraMap K H ∘ w = f ∘ algebraMap K L ∘ w :=
      funext fun i => IsScalarTower.algebraMap_apply K L H _
    rw [hc,hc,show perturb (algebraMap K L ∘ e) v t =
      (f ∘ algebraMap K L ∘ e) + t • (f ∘ v) from rfl,right_add,B_smul_right,
      map_B,map_B,map_B,hv,he'']
    simp

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Cardinal IntermediateField

variable {J M L : Type} [Field J] [Field M] [Field L] [Algebra J M] [Algebra M L]
  [Algebra J L] [IsScalarTower J M L] {m : ℕ} {t : Fin m → L}

lemma shift_var (ht : AlgebraicIndependent M t) (hg : coords M t = ⊤) (i : Fin m) :
    ∃ f : L →ₐ[M] L, ∀ j, f (t j) = t j + if j = i then 1 else 0 := by
  let s := fun j => t j + if j = i then 1 else 0
  have hs : AlgebraicIndependent M s := by
    apply independent_of_trdeg
    rw [← independent_dim ht]
    apply dim_le (T := coords M s)
    intro j
    have hu : s j ∈ coords M s := (coord M s j).property
    have hv : (if j = i then (1 : L) else 0) ∈ coords M s := by
      split
      · exact one_mem _
      · exact zero_mem _
    simpa only [s,add_sub_cancel_right] using sub_mem hu hv
  obtain ⟨f,hf⟩ := generated_embed (independent_same ht hs) hg
  exact ⟨f,fun j => congrFun hf j⟩

lemma character_over (ht : AlgebraicIndependent M t) {x : M} (hx : Transcendental J x) :
    Transcendental (coords J t) (algebraMap M L x) := by
  have hi : AlgebraicIndependent J (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  exact outside_coords (hi.sumElim_comp ht) (f := Sum.inl) (i := .inr ()) (by simp)

lemma algebraic_at {w : Fin (m+1) → L} (ht : AlgebraicIndependent J t)
    (hw : dim J w ≤ ↑m) (he : ∀ i, t i ∈ coords J w) (i : Fin (m+1)) :
    IsAlgebraic (coords J t) (w i) := by
  have hl : dim J (Sum.elim t w) ≤ dim J t := by
    rw [independent_dim ht,Cardinal.mk_fintype,Fintype.card_fin]
    apply le_trans _ hw
    apply dim_le (T := coords J w)
    rintro (j|j)
    · exact he j
    · exact (coord J w j).property
  have _ := pair_finite hl
  let T := coords J t
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ↥T) (coord T w i)).algHom (coords T w).val

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Cardinal IntermediateField

variable {J M L : Type} [Field J] [Field M] [Field L] [Algebra J M] [Algebra M L]
  [Algebra J L] [IsScalarTower J M L] {m : ℕ} {t : Fin m → L} {c : Fin m → M}

def graph (c : Fin m → M) (t : Fin m → L) : Fin (m+1) → L :=
  Fin.snoc t (∑ i, algebraMap M L (c i) * t i)

lemma graph_init (c : Fin m → M) (t : Fin m → L) : graph c t ∘ Fin.castSucc = t :=
  funext fun i => by simp [graph]

lemma free_linear (ht : AlgebraicIndependent M t) (hg : coords M t = ⊤)
    {i : Fin m} (hi : Transcendental J (c i)) :
    AlgebraicIndependent J (graph c t) := by
  by_contra hn
  have hl : dim J (graph c t) ≤ ↑m := trdeg_of_relation (Fintype.card_fin _) _ hn
  obtain ⟨f,hf⟩ := shift_var ht hg i
  let g := f.restrictScalars J
  let v := graph c t
  have hh : AlgebraicIndependent J t := ht.restrictScalars (algebraMap J M).injective
  have hw : dim J (g ∘ v) ≤ ↑m := by rw [dim_map]; exact hl
  have hu (j : Fin m) : t j ∈ coords J v := by
    rw [← show v j.castSucc = t j from congrFun (graph_init c t) j]
    exact (coord J v _).property
  have hp (j : Fin m) : t j ∈ coords J (g ∘ v) := by
    let T := coords J (g ∘ v)
    have hs : f (t j) ∈ T := by
      rw [← show v j.castSucc = t j from congrFun (graph_init c t) j]
      exact (coord J (g ∘ v) _).property
    have he : (if j = i then (1 : L) else 0) ∈ T := by
      split
      · exact one_mem _
      · exact zero_mem _
    rw [hf] at hs
    simpa only [add_sub_cancel_right] using sub_mem hs he
  have hc := (algebraic_at hh hw hp (Fin.last m)).sub (algebraic_at hh hl hu (Fin.last m))
  have he : (g ∘ v) (Fin.last m) - v (Fin.last m) = algebraMap M L (c i) := by
    change f (v (Fin.last m)) - v (Fin.last m) = _
    simp [v,graph,map_sum,map_mul,hf,mul_add,Finset.sum_add_distrib,mul_ite]
  rw [he] at hc
  exact character_over ht hi hc

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Cardinal IntermediateField

variable {J M L : Type} [Field J] [Field M] [Field L] [Algebra J M] [Algebra M L]
  [Algebra J L] [IsScalarTower J M L] {m : ℕ}
  {x : Fin (m+1) → M} {b : Fin (m+1) → J} {t : Fin m → L}

def slopes (b x : Fin (m+1) → M) (i : Fin m) : M :=
  -(b i.castSucc / b (Fin.last m)) * x i.castSucc

lemma slope_trans (hb : ∀ i, b i ≠ 0) (hx : x (Fin.last m) = 1)
    (hd : 0 < dim J x) : ∃ i, Transcendental J (slopes (algebraMap J M ∘ b) x i) := by
  by_contra! hh
  have _ : FiniteDimensional J (coords J x) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | last => rw [hx]; exact isIntegral_one
    | cast i =>
      let c := -(b i.castSucc / b (Fin.last m))
      have hc : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero (hb _) (hb _))
      have he : IsAlgebraic J (slopes (algebraMap J M ∘ b) x i) := not_not.mp (hh i)
      have he' : slopes (algebraMap J M ∘ b) x i = algebraMap J M c * x i.castSucc := by
        simp [slopes,c]
      rw [he'] at he
      have hs := (isAlgebraic_algebraMap (A := M) (R := J) c⁻¹).mul he
      rw [map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap J M).injective).mpr hc)] at hs
      exact hs.isIntegral
  exact hd.ne' trdeg_eq_zero

lemma graph_through {a : Fin (m+1) → M} (ha : ∀ i, a i ≠ 0) (hx : x (Fin.last m) = 1)
    (t : Fin m → L) :
    B (algebraMap M L ∘ a) (algebraMap M L ∘ x) (graph (slopes a x) t) = 0 := by
  let f := algebraMap M L
  have hn : algebraMap M L (a (Fin.last m)) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (ha _)
  rw [B,Fin.sum_univ_castSucc]
  simp only [graph,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply,hx,map_one,
    mul_one,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp only [slopes,map_mul,map_div₀,map_neg]
  field_simp
  ring

lemma normal_free (ht : AlgebraicIndependent M t) (hg : coords M t = ⊤)
    (hb : ∀ i, b i ≠ 0) (hx : x (Fin.last m) = 1) (hd : 0 < dim J x) :
    AlgebraicIndependent J (graph (slopes (algebraMap J M ∘ b) x) t) := by
  obtain ⟨_,hi⟩ := slope_trans hb hx hd
  exact free_linear ht hg hi

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Cardinal IntermediateField

variable {K T L ι : Type} [Field K] [Field L] [Field T] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {n m : ℕ} {t : Fin n → T} {y : ι → L}

lemma free_from_size (hi : AlgebraicIndependent K t)
    (hd : dim K y ≤ ↑m) (hl : (m : Cardinal) ≤ dim T y) :
    AlgebraicIndependent (coords K y) (algebraMap T L ∘ t) := by
  have h := independent_plus_dim hi y
  rw [dim_swap,dim_pair,Cardinal.mk_fintype,Fintype.card_fin] at h
  apply independent_of_trdeg
  change #(Fin n) ≤ dim (coords K y) (algebraMap T L ∘ t)
  rw [Cardinal.mk_fintype,Fintype.card_fin]
  have hu := dim_card (coords K y) (algebraMap T L ∘ t)
  rw [Cardinal.mk_fintype,Fintype.card_fin] at hu
  obtain ⟨c,hc⟩ := nat_card_of_bound hu
  have hh := (add_le_add le_rfl hl).trans (h.trans (add_le_add hd le_rfl))
  rw [hc] at hh ⊢
  norm_cast at hh ⊢
  omega

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Cardinal IntermediateField

variable {K L M F ι τ : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K M] [Algebra K F] [Algebra F L] [Algebra F M]
  [IsScalarTower K F L] [IsScalarTower K F M] {m : ℕ} {x : Fin m → F}

lemma same_after_pure (hx : AlgebraicIndependent K x)
    (hgen : coords K x = ⊤) {y : ι → L} {w : ι → M} (h : Same K y w)
    {n : ℕ} (hd : dim K y ≤ n) (hl : (n : Cardinal) ≤ dim F y) (hm : (n : Cardinal) ≤ dim F w) :
    Same F y w := by
  let T := coords K y
  obtain ⟨f,hf⟩ := coords_embed h
  have hi := free_from_size hx hd hl
  have he : w = f ∘ coord K y := funext fun i => (hf i).symm
  have hs := free_from_size hx (h.dim_eq.ge.trans hd) hm
  rw [he,coords_image] at hs
  let _ : Algebra T M := f.toAlgebra
  have _ : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hi' : AlgebraicIndependent T (algebraMap F M ∘ x) := by
    let g := f.equivFieldRange.toAlgHom
    let _ := g.toAlgebra
    have _ : IsScalarTower T f.fieldRange M := IsScalarTower.of_algebraMap_eq' rfl
    exact hs.restrictScalars (algebraMap T f.fieldRange).injective
  have ht := independent_same hi hi'
  have h' := (ht.include_base K (coord K y)).swap
  rw [he]
  exact Same.over_generators hgen h'

lemma degree_after_pure [CharZero K] (hx : AlgebraicIndependent K x)
    (hgen : coords K x = ⊤) [Finite ι] [Finite τ] {z : ι → L} {y : τ → L} {n : ℕ}
    (hz : (n : Cardinal) ≤ dim F z) (hd : dim K (Sum.elim z y) ≤ n) :
    pairDeg F z y = pairDeg K z y := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have _ : FiniteDimensional (coords K z) (coords (coords K z) y) :=
    pair_finite (hd.trans (hz.trans (dim_base _)))
  have _ : FiniteDimensional (coords F z) (coords (coords F z) y) :=
    pair_finite ((dim_base _).trans (hd.trans hz))
  let M := AlgebraicClosure L
  let f := IsScalarTower.toAlgHom F L M
  let p := f ∘ z
  have hs : Same F z p := (Same.embed f z).symm
  have ht : Same K z p := (Same.embed (IsScalarTower.toAlgHom K L M) z).symm
  have he : overPoint F z y p = overPoint K z y p := by
    apply congrArg Subtype
    ext w
    constructor
    · intro h
      have hh := Same.include_base K x (show Same F (Sum.elim z y) (Sum.elim p w) from h)
      exact hh.comp Sum.inr
    · intro h
      exact same_after_pure hx hgen h hd (hz.trans (first_le F z y))
        ((hz.trans hs.dim_eq.le).trans (first_le F p w))
  rw [← overPoint_card y hs, ← overPoint_card y ht, he]

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Cardinal IntermediateField

variable {K M L ι : Type} [Field K] [Field M] [Field L] [Algebra K M]
  [Algebra K L] [Algebra M L] [IsScalarTower K M L] {n : ℕ} {t : Fin n → L}

lemma dim_after_free (K : Type) [Field K] [Algebra K M] [Algebra K L]
    [IsScalarTower K M L] (hi : AlgebraicIndependent M t) [Finite ι] (y : ι → M) :
    dim (coords K t) (algebraMap M L ∘ y) = dim K y := by
  let g := IsScalarTower.toAlgHom K M L
  have h := add_variables (K := K) (x := y) (y := Sum.elim t (g ∘ y)) hi
    (fun i => (coord K (Sum.elim t (g ∘ y)) (.inr i)).property)
    (fun i => (coord K (Sum.elim t (g ∘ y)) (.inl i)).property)
  have hu : dim (coords K t) (g ∘ y) ≤ dim K y :=
    (dim_base _).trans (dim_map g y).le
  rw [dim_pair,independent_dim (hi.restrictScalars (algebraMap K M).injective),
    Cardinal.mk_fintype,Fintype.card_fin] at h
  let _ := Fintype.ofFinite ι
  obtain ⟨l,hl⟩ := nat_card_of_bound ((dim_card K y).trans (Cardinal.mk_fintype ι).le)
  obtain ⟨j,hj⟩ := nat_card_of_bound
    ((dim_card (coords K t) (g ∘ y)).trans (Cardinal.mk_fintype ι).le)
  change dim (coords K t) (g ∘ y) = _
  rw [hl,hj] at h hu ⊢
  norm_cast at h hu ⊢
  omega

lemma exchange_new {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {y : ι → E} (hy : coords K y = ⊤) (t : Fin n → L) :
    (coords (coords K t) (algebraMap E L ∘ y)).restrictScalars K =
    (coords E t).restrictScalars K := by
  rw [coords_of_generators (coords_top K t),coords_of_generators hy,coords_sup,coords_sup,sup_comm]
  rfl

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {F M L : Type} [Field F] [Field M] [Field L] [Algebra F M] [Algebra M L]
  [Algebra F L] [IsScalarTower F M L] [CharZero F] {n : ℕ} {t : Fin n → L}
  {a : Fin 9 → F} {u v : Fin 3 → Fin 9 → M}

theorem sharp_after (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) (ht : AlgebraicIndependent M t) :
    Sharp (algebraMap F (coords F t) ∘ a)
      (extend (algebraMap M L) u) (extend (algebraMap M L) v) := by
  let T := coords F t
  let U := extend (algebraMap M L) u
  let V := extend (algebraMap M L) v
  have hu : IsoRows (algebraMap T L ∘ algebraMap F T ∘ a) U := by
    rw [show algebraMap T L ∘ algebraMap F T ∘ a = algebraMap F L ∘ a from
      funext fun i => (IsScalarTower.algebraMap_apply F T L _).symm]
    exact (h.first.map _).down
  have hv : IsoRows (algebraMap T L ∘ algebraMap F T ∘ a) V := by
    rw [show algebraMap T L ∘ algebraMap F T ∘ a = algebraMap F L ∘ a from
      funext fun i => (IsScalarTower.algebraMap_apply F T L _).symm]
    exact (h.second.map _).down
  have hg := generic_of_size (map_ne_diag _ ha) hu
    ((h.generic.lower ha).trans (dim_after_free F ht (flat u)).ge)
  have hm : finrank L (rowSpace U ⊓ rowSpace V : Submodule L _) = 2 := by
    have he := scalar_intersection (algebraMap M L) (rowSpace u) (rowSpace v)
    rw [rowSpace_map,rowSpace_map,h.meeting] at he
    exact he
  obtain ⟨p,hp⟩ := h.normalized
  have hp' : UnitRows p V := hp.map _
  have hs : SmallSpace T hv.space :=
    ⟨frameField T V,(dim_after_free F ht (flat v)).le.trans h.base.le,
      (hp'.defined _).mpr fun i j => (coord T (flat V) (i,j)).property⟩
  obtain ⟨hb,hf,_⟩ := small_chart (map_ne_diag _ ha) hu hg hs hm.ge hp' rfl
  exact ⟨hu,hg,hv,⟨p,hp'⟩,hm,hb,hf⟩

theorem sharp_degree (ha : ∀ i, a i ≠ 0) (h : Sharp a u v) (ht : AlgebraicIndependent M t) :
    pairDeg (coords F t) (flat (extend (algebraMap M L) u))
      (flat (extend (algebraMap M L) v)) = pairDeg F (flat u) (flat v) := by
  let f := IsScalarTower.toAlgHom F M L
  have hi : AlgebraicIndependent F (coord F t) :=
    AlgebraicIndependent.of_comp (coords F t).val (ht.restrictScalars (algebraMap F M).injective)
  have hl : 21 ≤ dim (coords F t) (f ∘ flat u) :=
    (h.generic.lower ha).trans (dim_after_free F ht (flat u)).ge
  have hd : dim F (Sum.elim (f ∘ flat u) (f ∘ flat v)) ≤ 21 := by
    rw [show Sum.elim (f ∘ flat u) (f ∘ flat v) = f ∘ Sum.elim (flat u) (flat v) from
      funext fun i => by cases i <;> rfl,dim_map,h.pair_dim]
  change pairDeg (coords F t) (f ∘ flat u) (f ∘ flat v) = _
  rw [degree_after_pure (n := 21) hi (coords_top F t) (by norm_num; exact hl)
    (by norm_num; exact hd),pairDeg_map]

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField

variable {K E L ι : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L]
  [Algebra K L] [IsScalarTower K E L] [CharZero K] {m k : ℕ} {y : ι → E}
  {t : Fin m → L}

theorem free_after (hy : coords K y = ⊤) {b : Fin m → K} (hb : ∀ i, b i ≠ 0)
    (h : WittBound (algebraMap K E ∘ b) (k+1)) (ht : AlgebraicIndependent E t) :
    let T := coords K t
    let D := coords T (algebraMap E L ∘ y)
    Bound (algebraMap T D ∘ algebraMap K T ∘ b) (algebraMap T D ∘ coord K t) k := by
  intro T D
  let J := coords E t
  have _ := charZero_of_injective_ringHom (algebraMap K E).injective
  have hi : AlgebraicIndependent E (coord E t) := AlgebraicIndependent.of_comp J.val ht
  have hh := free_bound (map_ne_diag _ hb) h hi (coords_top E t)
  let e : D →+* J := (inclusion (exchange_new hy t).le).toRingHom
  have he (c : K) : e (algebraMap T D (algebraMap K T c)) =
      algebraMap E J (algebraMap K E c) := by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply K E L _
  apply Bound.down e
  rw [show e ∘ algebraMap T D ∘ algebraMap K T ∘ b =
    algebraMap E J ∘ algebraMap K E ∘ b from funext fun i => he _]
  exact hh

theorem fixed_after (hy : coords K y = ⊤) {b x : Fin (m+1) → K}
    (hb : ∀ i, b i ≠ 0) (hx : x (Fin.last m) = 1)
    (h : WittBound (algebraMap K E ∘ b) (k+1)) (hk : 1 ≤ k)
    (ht : AlgebraicIndependent E t) (z : Fin (m+1) → coords K t)
    (hz : z ∘ Fin.castSucc = coord K t)
    (hp : B (algebraMap K (coords K t) ∘ b) (algebraMap K (coords K t) ∘ x) z = 0) :
    let T := coords K t
    let D := coords T (algebraMap E L ∘ y)
    Bound (algebraMap T D ∘ algebraMap K T ∘ b) (algebraMap T D ∘ z) k := by
  intro T D
  let J := coords E t
  have _ := charZero_of_injective_ringHom (algebraMap K E).injective
  let e : D →+* J := (inclusion (exchange_new hy t).le).toRingHom
  let g := e.comp (algebraMap T D)
  have he (w : Fin (m+1) → K) : g ∘ algebraMap K T ∘ w =
      algebraMap E J ∘ algebraMap K E ∘ w := by
    funext i
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply K E L _
  have hq := map_B g (algebraMap K T ∘ b) (algebraMap K T ∘ x) z
  rw [hp,map_zero,he,he] at hq
  apply Bound.down e
  change Bound (g ∘ algebraMap K T ∘ b) (g ∘ z) k
  rw [he]
  apply fixed_bound (map_ne_diag _ hb) (by simp [hx]) h hk hq
  · rw [Function.comp_assoc,hz]
    exact AlgebraicIndependent.of_comp J.val ht
  · rw [Function.comp_assoc,hz]
    exact coords_top E t

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module Submodule

variable {K L : Type} [Field K] [Field L] {m k : ℕ}
  {b z : Fin (m+1) → K} {d : Fin m → K} {u : Fin m → Fin (m+1) → K}

structure Cut (b z : Fin (m+1) → K) (d : Fin m → K) (u : Fin m → Fin (m+1) → K) : Prop where
  regular : B b z z ≠ 0
  diag : ∀ i, d i ≠ 0
  gram : Gram b d u
  perp : ∀ i, B b z (u i) = 0

lemma cut_exists [NeZero (2 : K)] (hb : ∀ i, b i ≠ 0) (hz : B b z z ≠ 0) :
    ∃ (d : Fin m → K) (u : Fin m → Fin (m+1) → K), Cut b z d u := by
  have hg : Gram b (fun _ : Fin 1 => B b z z) (fun _ => z) := by
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
  obtain ⟨d,u,hd,hu,hp⟩ := extend_regular hb (fun _ => hz) hg m (by omega)
  exact ⟨d,u,hz,hd,hu,hp 0⟩

lemma Cut.map (h : Cut b z d u) (f : K →+* L) :
    Cut (f ∘ b) (f ∘ z) (f ∘ d) (extend f u) := by
  refine ⟨?_,map_ne_diag f h.diag,h.gram.map f,?_⟩
  · rw [map_B]
    exact (map_ne_zero_iff _ f.injective).mpr h.regular
  · intro i
    rw [extend,map_B,h.perp,map_zero]

lemma Cut.reorder (h : Cut b z d u) (e : Equiv.Perm (Fin m)) :
    Cut b z (d ∘ e) (u ∘ e) := by
  refine ⟨h.regular,fun _ => h.diag _,?_,fun _ => h.perp _⟩
  intro i j
  simp only [Function.comp_apply,h.gram (e i) (e j),e.injective.eq_iff]

lemma combine_injective {l : ℕ} {a : Fin l → K} {v : Fin m → Fin l → K}
    (h : Gram a d v) (hd : ∀ i, d i ≠ 0) : Function.Injective (combine v) := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro x hx
  exact comb_zero h hd x (LinearMap.mem_ker.mp hx)

lemma Cut.witt (h : Cut b z d u) (hw : Bound b z k) : WittBound d k := by
  intro V _ _ _ f hi hf
  let g := (combine u).comp f
  have hj : Function.Injective g := (combine_injective h.gram h.diag).comp hi
  rw [← LinearMap.finrank_range_of_inj hj]
  apply hw
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (comb_pair h.gram (f x) (f y)).trans (hf x y)
  · rintro _ ⟨x,rfl⟩
    change B b z (comb u (f x)) = 0
    simp [comb_right,h.perp]

lemma Cut.expand (h : Cut b z d u) {x : Fin (m+1) → K} (hx : B b z x = 0) :
    ∃ y, comb u y = x := by
  let D : Fin (m+1) → K := Fin.cons (B b z z) d
  let U : Fin (m+1) → Fin (m+1) → K := Fin.cons z u
  have hg : Gram b D U := Five.cons h.gram rfl fun i => (Five.symm _ _ _).trans (h.perp i)
  have hd : ∀ i, D i ≠ 0 := Spin.head_ne h.regular h.diag
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (combine_injective hg hd) x
  change comb U y = x at hy
  have h0 : y 0 = 0 := by
    have he := row hg y 0
    rw [hy,show U 0 = z from Fin.cons_zero _ _] at he
    exact (mul_eq_zero.mp (he.symm.trans hx)).resolve_right (hd 0)
  refine ⟨fun i => y i.succ,?_⟩
  rw [← hy]
  funext j
  exact Eq.symm (by simp [comb,Fin.sum_univ_succ,U,h0])

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F] {m : ℕ}

structure Chart (b : Fin (m+1) → K) (x : Fin (m+1) → F) : Prop where
  diag : ∀ i, b i ≠ 0
  last : x (Fin.last m) = 1
  zero : B (algebraMap K F ∘ b) x x = 0
  generates : coords K x = ⊤

variable {b z : Fin (m+2) → K} {x : Fin (m+2) → F}
  {d : Fin (m+1) → K} {u : Fin (m+1) → Fin (m+2) → K}

lemma normalized_chart (h : Chart b x) (hc : Cut b z d u)
    {y : Fin (m+1) → F} (hy : comb (extend (algebraMap K F) u) y = x)
    (hn : y (Fin.last m) ≠ 0) : Chart d ((y (Fin.last m))⁻¹ • y) := by
  let t := (y (Fin.last m))⁻¹
  let Y := t • y
  let U := extend (algebraMap K F) u
  have ht : t ≠ 0 := inv_ne_zero hn
  have he : comb U Y = t • x := (map_smul (combine U) t y).trans (congrArg (t • ·) hy)
  refine ⟨hc.diag,inv_mul_cancel₀ hn,?_,?_⟩
  · change B _ Y Y = 0
    rw [← comb_pair (hc.map (algebraMap K F)).gram]
    change B _ (comb U Y) (comb U Y) = 0
    rw [he,B_smul_right,Five.symm,B_smul_right,h.zero,mul_zero,mul_zero]
  · let T := coords K Y
    have hm (j) : t * x j ∈ T := by
      change (t • x) j ∈ T
      rw [← he]
      exact comb_mem_field T (fun _ _ => T.algebraMap_mem _)
        (fun i => (coord K Y i).property) j
    have hmem : t ∈ T := by simpa only [h.last,mul_one] using hm (Fin.last (m+1))
    change T = ⊤
    apply eq_top_iff.mpr
    rw [← h.generates,coords,adjoin_le_iff,Set.range_subset_iff]
    exact fun i => (mul_div_cancel_left₀ (x i) ht) ▸ T.div_mem (hm i) hmem

theorem cut_chart [NeZero (2 : K)] (h : Chart b x) (hz : B b z z ≠ 0)
    (hp : B (algebraMap K F ∘ b) (algebraMap K F ∘ z) x = 0) :
    ∃ (d : Fin (m+1) → K) (u : Fin (m+1) → Fin (m+2) → K) (y : Fin (m+1) → F),
      Cut b z d u ∧ Chart d y := by
  obtain ⟨d,u,hc⟩ := cut_exists h.diag hz
  obtain ⟨y,hy⟩ := (hc.map (algebraMap K F)).expand hp
  have hn : y ≠ 0 := by
    intro he
    have hh := congrFun hy (Fin.last (m+1))
    simp [comb,he,h.last] at hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let e := Equiv.swap (Fin.last m) i
  have ht : (y ∘ e) (Fin.last m) ≠ 0 := by simpa [e] using hi
  refine ⟨d ∘ e,u ∘ e,_,hc.reorder e,normalized_chart h (hc.reorder e) ?_ ht⟩
  rw [← hy]
  funext j
  exact Equiv.sum_comp e (fun k => y k * algebraMap K F (u k j))

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField Cardinal

variable {K F T H ι : Type} [Field K] [Field F] [Field T] [Field H]
  [Algebra K F] [Algebra K T] [Algebra F H] [Algebra T H] [Algebra K H]
  [IsScalarTower K F H] [IsScalarTower K T H] {m n : ℕ}
  {b : Fin (m+1) → K} {x : Fin (m+1) → F} {z : Fin (m+1) → T}

lemma normal_regular (hb : ∀ i, b i ≠ 0) (hz : AlgebraicIndependent K z) :
    B (algebraMap K T ∘ b) z z ≠ 0 := by
  let P : MvPolynomial (Fin (m+1)) K :=
    ∑ j, MvPolynomial.C (b j) * MvPolynomial.X j * MvPolynomial.X j
  intro h
  have hp : MvPolynomial.aeval z P = 0 := by
    simp only [P,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
    exact h
  have hh := congrArg (MvPolynomial.aeval (Pi.single (Fin.last m) 1 : Fin (m+1) → K))
    (algebraicIndependent_iff.mp hz P hp)
  simp [P,Pi.single_apply] at hh
  exact hb _ hh

lemma chart_after (hx : Chart b x) {w : ι → T} (hg : coords F (algebraMap T H ∘ w) = ⊤) :
    Chart (algebraMap K T ∘ b) (algebraMap F H ∘ x) := by
  refine ⟨map_ne_diag _ hx.diag,by simp [hx.last],?_,?_⟩
  · rw [show algebraMap T H ∘ algebraMap K T ∘ b =
        algebraMap F H ∘ algebraMap K F ∘ b from funext fun i => by
      simp only [Function.comp_apply,← IsScalarTower.algebraMap_apply],map_B,hx.zero,map_zero]
  · have he := coords_of_generators hx.generates (algebraMap T H ∘ w)
    rw [hg] at he
    apply restrictScalars_injective K
    apply top_unique
    change (⊤ : IntermediateField K H) ≤ _
    rw [show (⊤ : IntermediateField K H) = _ from he,coords,adjoin_le_iff,Set.range_subset_iff]
    rintro (i | j)
    · exact (coord T (algebraMap F H ∘ x) i).property
    · exact (coords T (algebraMap F H ∘ x)).algebraMap_mem (w j)

lemma slice_dimension (hd : Algebra.trdeg K F = ↑(n+1))
    (ht : Algebra.trdeg K T = ↑(n+3)) (hh : Algebra.trdeg F H = ↑(n+2)) :
    Algebra.trdeg T H = ↑n := by
  have he := (trdeg_add_eq K T (A := H)).trans (trdeg_add_eq K F (A := H)).symm
  rw [hd,ht,hh,← Nat.cast_add] at he
  obtain ⟨l,hl⟩ := nat_card_of_bound (c := Algebra.trdeg T H) (le_add_self.trans he.le)
  rw [hl] at he ⊢
  norm_cast at he ⊢
  omega

lemma free_degree {t : Fin m → T} (ht : AlgebraicIndependent K t) (hg : coords K t = ⊤) :
    Algebra.trdeg K T = ↑m := by
  have he := independent_dim ht
  rw [dim,hg,topEquiv.trdeg_eq,Cardinal.mk_fintype,Fintype.card_fin] at he
  exact he

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField Cardinal

variable {K F M L ι : Type} [Field K] [Field F] [Field M] [Field L]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  [Algebra M L] [Algebra F L] [Algebra K L] [IsScalarTower K M L] [IsScalarTower F M L]
  [IsScalarTower K F L] {m : ℕ} {t : Fin m → L} {b : Fin (m+1) → K}
  {x : Fin (m+1) → F}

lemma graph_base (c : Fin m → F) :
    graph c t = graph (algebraMap F M ∘ c) t := by
  funext i
  cases i using Fin.lastCases <;> simp [graph,← IsScalarTower.algebraMap_apply]

lemma graph_inside (c : Fin m → F) :
    algebraMap (coords F t) L ∘ graph c (coord F t) = graph c t := by
  funext i
  cases i using Fin.lastCases <;> simp [graph,coord]

omit [Algebra K L] [IsScalarTower K M L] [IsScalarTower K F L] in
lemma normal_over (hx : Chart b x) {J : Type} [Field J] [Algebra K J] [Algebra J M]
    [IsScalarTower K J M] [Algebra J L] [IsScalarTower J M L]
    (ht : AlgebraicIndependent M t) (hg : coords M t = ⊤)
    (hd : 0 < dim J (algebraMap F M ∘ x)) :
    AlgebraicIndependent J (graph (slopes (algebraMap K F ∘ b) x) t) := by
  have hh := normal_free ht hg (map_ne_diag (algebraMap K J) hx.diag)
    (x := algebraMap F M ∘ x) (by simp [hx.last]) hd
  rw [graph_base (M := M)]
  have he : algebraMap F M ∘ slopes (algebraMap K F ∘ b) x =
      slopes (algebraMap J M ∘ algebraMap K J ∘ b) (algebraMap F M ∘ x) := by
    funext i
    simp only [Function.comp_apply,slopes,map_mul,map_neg,map_div₀,← IsScalarTower.algebraMap_apply]
  rw [he]
  exact hh

lemma graph_le (c : Fin m → F) :
    coords K (graph c t) ≤ (coords F t).restrictScalars K := by
  rw [coords,adjoin_le_iff,Set.range_subset_iff]
  intro i
  rw [← graph_inside (t := t) c]
  exact (graph c (coord F t) i).property

lemma fresh_variables (M : Type) [Field M] (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra M L) (t : Fin n → L),
      AlgebraicIndependent M t ∧ coords M t = ⊤ := by
  obtain ⟨H,_,_,t,ht⟩ := variables_over M (Fin n)
  exact ⟨coords M t,inferInstance,inferInstance,coord M t,
    AlgebraicIndependent.of_comp (coords M t).val ht,coords_top M t⟩

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField Cardinal

variable {K F M L ι : Type} [Field K] [Field F] [Field M] [Field L]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  [Algebra M L] [Algebra F L] [Algebra K L] [IsScalarTower K M L] [IsScalarTower F M L]
  [IsScalarTower K F L] {m k : ℕ} {t : Fin m → L} {b : Fin (m+1) → K}
  {x : Fin (m+1) → F} {y : ι → M}

omit [IsScalarTower K F L] in
theorem second_bound [Finite ι] [CharZero K] (hx : Chart b x)
    (hd : 0 < dim (coords K y) (algebraMap F M ∘ x))
    (ht : AlgebraicIndependent M t) (hg : coords M t = ⊤)
    (h : WittBound (algebraMap K (coords K y) ∘ b) (k+1)) :
    let z := graph (slopes (algebraMap K F ∘ b) x) t
    let T := coords K z
    let D := coords T (algebraMap M L ∘ y)
    AlgebraicIndependent K z ∧ dim T (algebraMap M L ∘ y) = dim K y ∧
      Bound (algebraMap T D ∘ algebraMap K T ∘ b) (algebraMap T D ∘ coord K z) k := by
  intro z T D
  let J := coords K y
  have _ : IsScalarTower J M L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K J L := IsScalarTower.of_algebraMap_eq fun c =>
    IsScalarTower.algebraMap_apply K M L c
  have hi : AlgebraicIndependent J z := normal_over hx ht hg hd
  refine ⟨hi.restrictScalars (algebraMap K J).injective,?_,?_⟩
  · exact (dim_after_free K hi (coord K y)).trans (dim_map J.val (coord K y)).symm
  · exact free_after (coords_top K y) hx.diag h hi

theorem first_bound [CharZero F] {b : Fin (m+1) → F} (hb : ∀ i, b i ≠ 0)
    (hx : x (Fin.last m) = 1) (ht : AlgebraicIndependent M t)
    (h : WittBound (algebraMap F (coords F y) ∘ b) (k+1)) (hk : 1 ≤ k) :
    let T := coords F t
    let D := coords T (algebraMap M L ∘ y)
    Bound (algebraMap T D ∘ algebraMap F T ∘ b)
      (algebraMap T D ∘ graph (slopes b x) (coord F t)) k := by
  intro T D
  let J := coords F y
  have _ : IsScalarTower J M L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower F J L := IsScalarTower.of_algebraMap_eq fun c =>
    IsScalarTower.algebraMap_apply F M L c
  have hi : AlgebraicIndependent J t := ht.restrictScalars (algebraMap J M).injective
  exact fixed_after (coords_top F y) hb hx h hk hi _ (graph_init _ _) (graph_through hb hx _)

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField Cardinal

def SectionParity (n d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
    (∀ i, a i ≠ 0) → IncidenceObstruction a →
    ∀ (F : Type) [Field F] [Algebra K F] (b : Fin (n+2) → K) (x : Fin (n+2) → F),
      Chart b x → Algebra.trdeg K F = ↑n →
    ∀ (M : Type) [Field M] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
      (u v : Fin 3 → Fin 9 → M), Sharp (algebraMap K F ∘ a) u v →
      dim K (flat v) = ↑(7+d) →
      WittBound (algebraMap K (frameField K v) ∘ b) (n-d) →
      WittBound (algebraMap F (frameField F u) ∘ algebraMap K F ∘ b) (n-d+1) →
      Even (pairDeg F (flat u) (flat v))

variable {K F M ι : Type} [Field K] [Field F] [Field M]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  {n d : ℕ} {x : ι → F} {a : Fin 9 → K} {u v : Fin 3 → Fin 9 → M}

lemma moving (hg : coords K x = ⊤) (ht : Algebra.trdeg K F = ↑n)
    (h : Sharp (algebraMap K F ∘ a) u v) (hv : dim K (flat v) = ↑(7+d)) (hd : d < n) :
    0 < dim (frameField K v) (algebraMap F M ∘ x) := by
  have he := dim_with_generators hg (flat v)
  rw [dim_swap,dim_pair,hv,ht,h.base] at he
  by_contra! hn
  rw [show dim (coords K (flat v)) (algebraMap F M ∘ x) = 0 from le_zero_iff.mp hn,add_zero] at he
  norm_cast at he
  omega

lemma smaller_image (h : Sharp (algebraMap K F ∘ a) u v)
    (hv : dim K (flat v) ≤ ↑(6+n)) : ∃ d : ℕ, d < n ∧ dim K (flat v) = ↑(7+d) := by
  obtain ⟨l,hl⟩ := nat_card_of_bound hv
  have hh := dim_base (K := K) (L := F) (flat v)
  rw [h.base,hl] at hh
  rw [hl] at hv ⊢
  norm_cast at hh hv
  exact ⟨l-7,by omega,by norm_cast; omega⟩

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField Cardinal

variable {n d : ℕ}

set_option maxHeartbeats 1300000 in
theorem section_step (hd : d < n+1) (ih : SectionParity n d) :
    SectionParity (n+1) d := by
  intro K _ _ a ha hp F _ _ b x hx ht M _ _ _ _ u v h hv hJ hE
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have hm := moving hx.generates ht h hv hd
  rw [show n+1-d = n-d+1 by omega] at hJ hE
  obtain ⟨L,_,_,t,hi,hg⟩ := fresh_variables M (n+2)
  let _ : Algebra F L := Algebra.compHom L (algebraMap F M)
  have _ : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra K L := Algebra.compHom L (algebraMap K M)
  have _ : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply K M L,IsScalarTower.algebraMap_apply K F M,
      ← IsScalarTower.algebraMap_apply]
  let c := slopes (algebraMap K F ∘ b) x
  let z := graph c t
  let T := coords K z
  let H := coords F t
  let w := graph c (coord F t)
  have _ := charZero_of_injective_ringHom (algebraMap K T).injective
  obtain ⟨hiz,hdv,hj⟩ := second_bound hx hm hi hg hJ
  have he := first_bound (map_ne_diag _ hx.diag) hx.last hi hE (Nat.le_add_left 1 _)
  have hl : T ≤ H.restrictScalars K := graph_le c
  let _ : Algebra T H := (inclusion hl).toAlgebra
  have _ : IsScalarTower T H L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K T H := IsScalarTower.of_algebraMap_eq' rfl
  have hw : algebraMap T H ∘ coord K z = w := by
    funext i
    apply Subtype.ext
    exact congrFun (graph_inside (t := t) c).symm i
  have hw' : coords F (algebraMap T H ∘ (coord K z ∘ Fin.castSucc)) = ⊤ := by
    rw [← Function.comp_assoc,hw,show w ∘ Fin.castSucc = _ from graph_init c (coord F t)]
    exact coords_top F t
  have hiT : AlgebraicIndependent K (coord K z) := AlgebraicIndependent.of_comp T.val hiz
  have hiH : AlgebraicIndependent F (coord F t) :=
    AlgebraicIndependent.of_comp H.val (hi.restrictScalars (algebraMap F M).injective)
  have hdim : Algebra.trdeg T H = ↑n :=
    slice_dimension ht (free_degree hiT (coords_top K z)) (free_degree hiH (coords_top F t))
  have hc : ∀ {l : ℕ} (r : Fin l → K), algebraMap T H ∘ algebraMap K T ∘ r =
      algebraMap F H ∘ algebraMap K F ∘ r := fun r => funext fun i => by
    simp only [Function.comp_apply,← IsScalarTower.algebraMap_apply]
  have hperp : B (algebraMap T H ∘ algebraMap K T ∘ b) (algebraMap T H ∘ coord K z)
      (algebraMap F H ∘ x) = 0 := by
    rw [hc,hw,Five.symm]
    exact graph_through (map_ne_diag _ hx.diag) hx.last _
  obtain ⟨r,p,q,hr,hq⟩ := cut_chart (chart_after hx hw') (normal_regular hx.diag hiT) hperp
  let U := extend (algebraMap M L) u
  let V := extend (algebraMap M L) v
  have hs : Sharp (algebraMap T H ∘ algebraMap K T ∘ a) U V := by
    rw [hc]
    exact sharp_after (map_ne_diag _ ha) h hi
  have hr' := hr.map (algebraMap T H)
  rw [hc,hw] at hr'
  rw [← sharp_degree (map_ne_diag _ ha) h hi]
  exact ih T _ (map_ne_diag _ ha) (pure_coords hp hiz) H r q hq hdim L U V hs
    (hdv.trans hv) ((hr.map (algebraMap T (frameField T V))).witt hj)
    ((hr'.map (algebraMap H (frameField H U))).witt he)

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField

variable {K F M N : Type} [Field K] [Field F] [Field M] [Field N]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  [Algebra F N] {n k : ℕ} {a : Fin 9 → F} {b : Fin n → K}
  {u v : Fin 3 → Fin 9 → M} {p q : Fin 3 → Fin 9 → N}

lemma across_frames (h : Sharp a u v) (h' : Sharp a p q) {c : Fin n → F}
    (hw : WittBound (algebraMap F (frameField F u) ∘ c) k) :
    WittBound (algebraMap F (frameField F p) ∘ c) k := by
  obtain ⟨f,_⟩ := Geo.generic_embed h'.first h'.generic h.first.own h.generic.own
  apply witt_down f.toRingHom
  rw [show f.toRingHom ∘ algebraMap F (frameField F p) ∘ c =
    algebraMap F (frameField F u) ∘ c from funext fun i => f.commutes (c i)]
  exact hw

lemma odd_bound [CharZero K] (hb : ∀ i, b i ≠ 0)
    (ho : Odd (pairDeg F (flat u) (flat v)))
    (hw : WittBound (algebraMap F (frameField F u) ∘ algebraMap K F ∘ b) k) :
    WittBound (algebraMap K (frameField K v) ∘ b) k := by
  let B := frameField F u
  let D := frameField B v
  have _ := charZero_of_injective_ringHom (algebraMap K B).injective
  rw [pairDeg_eq] at ho
  have he := witt_odd ho (map_ne_diag _ (map_ne_diag _ hb)) hw
  have _ : IsScalarTower K B M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K F B,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have _ : IsScalarTower K D M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K B D,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hl : frameField K v ≤ D.restrictScalars K := by
    rw [frameField,coords,adjoin_le_iff,Set.range_subset_iff]
    exact fun i => (coord B (flat v) i).property
  apply witt_down (inclusion hl).toRingHom
  change WittBound (algebraMap K D ∘ b) k
  rw [show algebraMap K D ∘ b = algebraMap B D ∘ algebraMap F B ∘ algebraMap K F ∘ b from
    funext fun i => by
      simp only [Function.comp_apply,← IsScalarTower.algebraMap_apply]]
  exact he

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {n : ℕ} {b : Fin (n+2) → K} {x : Fin (n+2) → F}

lemma Chart.affine (hx : Chart b x) :
    On (b ∘ Fin.castSucc) (-(b (Fin.last (n+1)))) (x ∘ Fin.castSucc) ∧
    coords K (x ∘ Fin.castSucc) = ⊤ := by
  constructor
  · have he := hx.zero
    rw [Five.self,Fin.sum_univ_castSucc,hx.last,one_pow,mul_one] at he
    rw [On,map_neg]
    exact eq_neg_of_add_eq_zero_left he
  · apply top_unique
    rw [← hx.generates,coords,adjoin_le_iff,Set.range_subset_iff]
    intro i
    cases i using Fin.lastCases with
    | last => rw [hx.last]; exact one_mem _
    | cast j => exact (coord K (x ∘ Fin.castSucc) j).property

lemma affine_empty (hw : WittBound (algebraMap K F ∘ b) 0) :
    NoPoint (algebraMap K F ∘ b ∘ Fin.castSucc) (algebraMap K F (-(b (Fin.last (n+1))))) := by
  intro y hy
  rw [On,map_neg] at hy
  let w : Fin (n+2) → F := Fin.snoc y 1
  have hh : w = 0 := by
    apply noZero_of_bound hw
    rw [Fin.sum_univ_castSucc]
    simp only [w,Fin.snoc_castSucc,Fin.snoc_last,one_pow,mul_one]
    exact add_eq_zero_iff_eq_neg.mpr hy
  have he := congrFun hh (Fin.last (n+1))
  simp [w] at he

theorem section_top (hn : 1 ≤ n) (ih : ∀ d, d < n → SectionParity n d) :
    SectionParity n n := by
  intro K _ _ a ha hp F _ _ b x hx ht M _ _ _ _ u v h hv hJ hE
  have _ : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [Nat.sub_self] at hJ hE
  obtain ⟨hon,hg⟩ := hx.affine
  apply projection_step (Fintype.card_fin _) ha (fun i => hx.diag i.castSucc)
    (neg_ne_zero.mpr (hx.diag _)) hon hg ht h hv (affine_empty hJ)
  intro N _ _ _ _ p q h' hq
  obtain ⟨j,hj,hq'⟩ := smaller_image h' hq
  by_contra he
  have hw := across_frames h h' hE
  have hs := odd_bound hx.diag (Nat.not_even_iff_odd.mp he) hw
  exact he (ih j hj K a ha hp F b x hx ht N p q h' hq'
    (witt_mono hs (by omega)) (witt_mono hw (by omega)))

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField

theorem section_base : SectionParity 1 0 := by
  intro K _ _ a ha hp F _ _ b x hx ht M _ _ _ _ u v h hv _ _
  obtain ⟨hon,hg⟩ := hx.affine
  have hi := on_free (n := 1) (hx.diag _) hon hg ht
  let q : Fin 2 → F := ![x 1,x 0]
  have hq : ConicPoint (-(b 1 / b 0)) (-(b 2 / b 0)) q := by
    refine ⟨hi.transcendental 0,?_⟩
    have hn : algebraMap K F (b 0) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).mpr (hx.diag _)
    change x 0 ^ 2 = algebraMap K F (-(b 2 / b 0)) + algebraMap K F (-(b 1 / b 0)) * x 1 ^ 2
    rw [On,Fin.sum_univ_two,map_neg] at hon
    change algebraMap K F (b 0) * x 0 ^ 2 + algebraMap K F (b 1) * x 1 ^ 2 =
      -(algebraMap K F (b 2)) at hon
    rw [map_neg,map_div₀,map_neg,map_div₀]
    field_simp
    linear_combination hon
  have hgen : coords K q = ⊤ := by
    apply top_unique
    rw [← hg,coords,adjoin_le_iff,Set.range_subset_iff]
    intro i
    fin_cases i
    · exact (coord K q 1).property
    · exact (coord K q 0).property
  exact conic_stable ha hp (neg_ne_zero.mpr (div_ne_zero (hx.diag _) (hx.diag _)))
    (neg_ne_zero.mpr (div_ne_zero (hx.diag _) (hx.diag _))) hq hgen h (by simpa using hv.le)

theorem section_parity (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ n) : SectionParity n d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    have hl (j : ℕ) (hj : j < n+1) : SectionParity (n+1) j := by
      by_cases h : n = 0
      · subst n
        obtain rfl : j = 0 := by omega
        exact section_base
      · exact section_step hj (ih j (by omega) (by omega))
    rcases hd.eq_or_lt with h | h
    · subst d
      exact section_top hn hl
    · exact hl d h

end Nine.Hyperplane

namespace Nine.Hyperplane

open Geo Curve Descent Five Module IntermediateField
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K F M : Type} [Field K] [Field F] [Field M]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  {a : Fin 9 → K} {b : Fin 10 → K} {x : Fin 10 → F} {u v : Fin 3 → Fin 9 → M}
  {d : ℕ}

lemma spread_height (h : Spread a b x u v d) : Algebra.trdeg K F = ↑(8 : ℕ) := by
  have hd := h.total
  rw [dim_with_generators h.generates,h.family.base] at hd
  obtain ⟨l,hl⟩ := nat_card_of_bound (c := Algebra.trdeg K F) (n := 15)
    (le_self_add.trans (by norm_num; exact hd.le))
  rw [hl] at hd ⊢
  norm_cast at hd ⊢
  omega

variable [CharZero K]

theorem bounded_spread (ha : ∀ i, a i ≠ 0) (hp : IncidenceObstruction a)
    (hb : ∀ i, b i ≠ 0) (h : Spread a b x u v d) (hd : d ≤ 8)
    (hj : WittBound (algebraMap K (frameField K v) ∘ b) (8-d))
    (he : WittBound (algebraMap F (frameField F u) ∘ algebraMap K F ∘ b) (8-d+1)) :
    False := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have hx : Chart b x := ⟨hb,h.point.one,(Five.self _ _).trans h.point.zero,h.generates⟩
  have ho := h.degree
  rw [h.family.number (map_ne_diag _ ha)] at ho
  exact Nat.not_even_iff_odd.mpr ho (section_parity 8 d (by decide) hd K a ha hp F b x hx
    (spread_height h) M u v h.family h.image hj he)

end Nine.Hyperplane

namespace Nine.Transfer

open Geo Curve Descent Five Hyperplane Module IntermediateField MvPolynomial

variable {K L M : Type} [Field K] [Field L] [Field M] {k m : ℕ} {b : Fin m → K}

lemma rational_witt (n : ℕ) [CharZero K] (hb : ∀ i, b i ≠ 0) (hw : WittBound b k) :
    WittBound (algebraMap K (FractionRing (MvPolynomial (Fin n) K)) ∘ b) k :=
  witt_extension _ (fun d h => anisotropic_pure (m := n) d h) hb hw

lemma space_map {l : ℕ} (f : K →+* L) (h : IsotropicSpace b l) :
    IsotropicSpace (f ∘ b) l := by
  obtain ⟨A⟩ := space_iff.mp h
  obtain ⟨v,hv,_⟩ := space_rows A
  exact space_iff.mpr ⟨(hv.map f).space⟩

variable [Algebra K M] [CharZero K] {a : Fin 9 → K} {u : Fin 3 → Fin 9 → M}

theorem frame_bound (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hu : IsoRows (algebraMap K M ∘ a) u) (hg : GenericRows a u)
    (f : K →+* L) (hs : IsotropicSpace (f ∘ a) 3) (hw : WittBound (f ∘ b) k) :
    WittBound (algebraMap K (frameField K u) ∘ b) k := by
  let _ := f.toAlgebra
  have _ := charZero_of_injective_ringHom f.injective
  obtain ⟨A⟩ := space_iff.mp hs
  obtain ⟨v,hv,_⟩ := space_rows A
  let r : Fin 9 → L := Pi.single 0 1
  have ha' := map_ne_diag f ha
  have hr : B (f ∘ a) r r ≠ 0 := by simpa [B,r,Pi.single_apply,mul_ite] using ha' 0
  let e := Fintype.equivFin Motion
  obtain ⟨H,_,_,t,ht,htg⟩ := fresh_variables L (Fintype.card Motion)
  let _ : Algebra K H := Algebra.compHom H f
  have _ : IsScalarTower K L H := IsScalarTower.of_algebraMap_eq' rfl
  have hi := ht.comp e e.injective
  have h1 := motion_rows hr hv hi
  have h2 : GenericRows (algebraMap K L ∘ a) _ := motion_generic ha' hv r hi
  obtain ⟨j,_⟩ := Geo.generic_embed hu hg h1.down h2.descent
  apply witt_down j.toRingHom
  rw [show j.toRingHom ∘ algebraMap K (frameField K u) ∘ b =
    algebraMap L H ∘ f ∘ b from funext fun i => j.commutes _]
  exact witt_pure ht htg (map_ne_diag _ hb) hw

end Nine.Transfer

namespace Nine.Transfer

open Geo Curve Descent Five Hyperplane Module IntermediateField MvPolynomial

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra F M] [CharZero K] {k : ℕ} {a : Fin 9 → K} {b : Fin 10 → K}
  {x : Fin 10 → F} {u v : Fin 3 → Fin 9 → M}

lemma point_embed (hb : ∀ i, b i ≠ 0) (hx : QuadPoint b x) (hg : coords K x = ⊤)
    (f : K →+* L) (hs : ¬ NoZero (f ∘ b)) :
    let H := FractionRing (MvPolynomial (Fin 10) L)
    ∃ g : F →+* H, ∀ i : K, g (algebraMap K F i) = algebraMap L H (f i) := by
  intro H
  let _ := f.toAlgebra
  have _ := charZero_of_injective_ringHom f.injective
  unfold NoZero at hs
  push Not at hs
  obtain ⟨p,hp,hn⟩ := hs
  have hb' := map_ne_diag f hb
  obtain ⟨E,_,_,z,hz,hz',hi,hz''⟩ := Nine.generic_point _ hb' p hn
  obtain ⟨y,hy,hy',hi'⟩ := rational_point _ hb' p hn hp E z hz hz' hi hz''
  have ht : QuadPoint b y := by
    refine ⟨hy',?_,hi'.restrictScalars f.injective⟩
    exact hy
  obtain ⟨g,_⟩ := generated_embed (hx.same hb ht) hg
  exact ⟨g.toRingHom,fun i => g.commutes i⟩

def Joint (a : Fin 9 → K) (b : Fin 10 → K) (k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (f : K →+* L),
    IsotropicSpace (f ∘ a) 3 ∧ ¬ NoZero (f ∘ b) ∧ WittBound (f ∘ b) k

theorem joint_bound (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hx : QuadPoint b x) (hg : coords K x = ⊤) (h : Sharp (algebraMap K F ∘ a) u v)
    (hj : Joint a b k) :
    WittBound (algebraMap F (frameField F u) ∘ algebraMap K F ∘ b) k := by
  obtain ⟨L,_,f,hs,hn,hw⟩ := hj
  have _ := charZero_of_injective_ringHom f.injective
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  let H := FractionRing (MvPolynomial (Fin 10) L)
  obtain ⟨g,hg'⟩ := point_embed hb hx hg f hn
  have he {n : ℕ} (r : Fin n → K) : g ∘ algebraMap K F ∘ r = algebraMap L H ∘ f ∘ r :=
    funext fun i => hg' (r i)
  apply frame_bound (map_ne_diag _ ha) (map_ne_diag _ hb) h.first h.generic g
  · rw [he]
    exact space_map _ hs
  · rw [he]
    exact rational_witt 10 (map_ne_diag _ hb) hw

end Nine.Transfer

namespace Nine.Transfer

open Geo Curve Descent Five Hyperplane Module IntermediateField
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

variable {K F M : Type} [Field K] [Field F] [Field M]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M] [CharZero K]
  {a : Fin 9 → K} {b : Fin 10 → K} {x : Fin 10 → F} {u v : Fin 3 → Fin 9 → M}
  {d k : ℕ}

theorem no_spread (ha : ∀ i, a i ≠ 0) (hp : IncidenceObstruction a)
    (hb : ∀ i, b i ≠ 0) (h : Spread a b x u v d) (hk : k + d ≤ 8)
    (hj : Joint a b k) : False := by
  have _ := charZero_of_injective_ringHom (algebraMap K F).injective
  have ho := h.degree
  rw [h.family.number (map_ne_diag _ ha)] at ho
  have he := joint_bound ha hb h.point h.generates h.family hj
  exact bounded_spread ha hp hb h (by omega) (witt_mono (odd_bound hb ho he) (by omega))
    (witt_mono he (by omega))

end Nine.Transfer

namespace Nine.Geo

open Module Five
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

/-- The Witt bound of three gives all five dimension cases at once. -/
theorem transport {A : Type} [Field A] [CharZero A] {a : Fin 9 → A} {b : Fin 10 → A}
    (hp : IncidenceObstruction a) (ha : ∀ i, a i ≠ 0) (hb : NoZero b)
    (hj : Transfer.Joint a b 3) [Fact (∀ r, r ^ 2 ≠ radicand b + 0*r)] :
    IncidenceObstruction (algebraMap A (QField b) ∘ a) := by
  have hn := anisotropic_ten_coeff_ne_zero b hb
  let B := QField b
  have _ : CharZero B := quadric_charZero (radicand b)
  have ha' := map_ne_diag (algebraMap A B) ha
  apply (odd_criterion ha').mpr
  rintro ⟨E,_,_,u,v,hg,ho⟩
  let _ : Algebra A E := Algebra.compHom E (algebraMap A B)
  have _ : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  have he : Odd (incidenceNumber (algebraMap A B ∘ a) v) := by
    rw [hg.number ha',pairDeg_eq]
    rw [← finrank_mul_finrank (frameField B u) (frameField (frameField B u) v) E] at ho
    exact Nat.not_even_iff_odd.mp fun hx => Nat.not_even_iff_odd.mpr ho (hx.mul_right _)
  have hq := generic_point hn
  obtain ⟨hd,d,_,hu,hd',hf,hf'⟩ :=
    spread_dimensions ha hn hq qpoint_generates (quadric_dim b) hp hg he
  have spread : Spread a b (qpoint b) u v d :=
    ⟨hq,qpoint_generates,hg,he,hd,hd',hf,hf'⟩
  exact Transfer.no_spread ha hp hn spread (by omega) hj

end Nine.Geo

open Nine

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4.H3 := by
  refine ⟨fun _ _ a => IncidenceObstruction a, generic_obstruction, ?_, ?_⟩
  · intro K _ _ a hp ha
    exact IncidenceObstruction.aniso hp ha
  · intro K _ _ a hp ha b hb hj R T d hs
    exact @Geo.transport K _ _ a b hp ha hb hj hs
