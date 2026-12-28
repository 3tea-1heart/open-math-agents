import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1
import Mathlib

/-!
# Cancelling stable coordinates over a polynomial algebra

Separate the stable class of a projective module from completion of a
unimodular row. Only rows of length at least three that specialize to a
coordinate vector at the origin enter the completion hypothesis.

A change of variables in the free module lifts a pivot over the local base.
After completion, restricting the isomorphism to the zero first coordinate
cancels one free summand. Iterating gives an actual basis of the original module.
-/

namespace OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1_H3_R1

open MvPolynomial

section Coordinates

variable {A : Type} [CommRing A]

private def splitCoord (A : Type) [CommRing A] (m : ℕ) :
    (Fin (m+1) → A) ≃ₗ[A] A × (Fin m → A) where
  toFun v := (v 0, fun i => v i.succ)
  invFun v := Fin.cons v.1 v.2
  left_inv v := Fin.cons_self_tail v
  right_inv v := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cancelCoord {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : (A × M) ≃ₗ[A] (A × N))
    (he : ∀ x, (e x).1 = x.1) : Nonempty (M ≃ₗ[A] N) := by
  let f := (LinearMap.snd A A N).comp (e.toLinearMap.comp (LinearMap.inr A A M))
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y hxy
    have h : e (0, x) = e (0, y) := Prod.ext (by rw [he, he]) hxy
    exact congrArg Prod.snd (e.injective h)
  · intro y
    obtain ⟨⟨a, x⟩, hx⟩ := e.surjective (0, y)
    have ha : a = 0 := (he (a, x)).symm.trans (congrArg Prod.fst hx)
    subst a
    exact ⟨x, congrArg Prod.snd hx⟩

private theorem row_formula {k : ℕ} (l : (Fin k → A) →ₗ[A] A) (v : Fin k → A) :
    ∑ j, l (Pi.single j 1) * v j = l v := by
  have h := congrArg l ((Pi.basisFun A (Fin k)).sum_repr v)
  simpa only [map_sum, Pi.basisFun_repr, Pi.basisFun_apply, map_smul, smul_eq_mul,
    mul_comm] using h

end Coordinates

/-- Replace coordinate i by the value of a linear form with unit pivot. -/
private theorem pivot {A : Type} [CommRing A] {k : ℕ}
    (c : (Fin k → A) →ₗ[A] A) (i : Fin k) (u : A)
    (hu : u * c (Pi.single i 1) = 1) :
    ∃ T : (Fin k → A) ≃ₗ[A] (Fin k → A), ∀ v, c (T v) = v i := by
  let b : Fin k → A := Pi.single i 1
  have hb : b i = 1 := Pi.single_eq_same _ _
  let p : (Fin k → A) →ₗ[A] A := LinearMap.proj i
  let f : Module.End A (Fin k → A) := LinearMap.id + (c - p).smulRight b
  have h (v : Fin k → A) : f v = v + (c v - v i) • b := rfl
  have hi (v : Fin k → A) : f v i = c v := by
    rw [h, Pi.add_apply, Pi.smul_apply, hb, smul_eq_mul, mul_one, add_sub_cancel]
  have inv (v : Fin k → A) : f (v + (u * (v i - c v)) • b) = v := by
    rw [h, map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, hb,
      smul_eq_mul, mul_one, add_assoc, ← add_smul]
    have hmul : u * (v i - c v) * c b = v i - c v := by
      rw [mul_right_comm, show u * c b = 1 from hu, one_mul]
    rw [hmul, show u * (v i - c v) + (c v + (v i - c v) - (v i + u * (v i - c v))) = 0
      by ring, zero_smul, add_zero]
  have inj : Function.Injective f := by
    intro x y hxy
    have hc : c x = c y := by rw [← hi, ← hi y, hxy]
    have hz : (x i - y i) * c b = 0 := by
      have he := congrArg c hxy
      simp only [h, map_add, map_smul, smul_eq_mul, hc] at he
      linear_combination -he
    have heq : x i - y i = 0 := by
      calc
        _ = (x i - y i) * (u * c b) := by rw [show u * c b = 1 from hu, mul_one]
        _ = 0 := by rw [mul_left_comm, hz, mul_zero]
    rw [h, h, hc, sub_eq_zero.mp heq] at hxy
    exact add_right_cancel hxy
  let e := LinearEquiv.ofBijective f ⟨inj, fun v => ⟨_, inv v⟩⟩
  refine ⟨e.symm, fun v => ?_⟩
  rw [← hi]
  exact congrFun (e.apply_symm_apply v) i

private theorem complete (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ)
    (k : ℕ)
    (rows : let A := MvPolynomial (Fin n) R
            ∀ a b : Fin (k+1) → A, (∑ j, a j * b j) = 1 →
              (∃ i : Fin (k+1), ∀ j, constantCoeff (a j) = if i = j then 1 else 0) →
              ∃ e : (Fin (k+1) → A) ≃ₗ[A] (Fin (k+1) → A), ∀ v, e v 0 = ∑ j, a j * v j) :
    let A := MvPolynomial (Fin n) R
    ∀ l : (Fin (k+1) → A) →ₗ[A] A, ∀ w, l w = 1 →
      ∃ e : (Fin (k+1) → A) ≃ₗ[A] (Fin (k+1) → A), ∀ v, e v 0 = l v := by
  intro A l w hw
  let a (j : Fin (k+1)) := l (Pi.single j 1)
  have happ (v : Fin (k+1) → A) : (∑ j, a j * v j) = l v := row_formula l v
  have hex : ∃ i, IsUnit (constantCoeff (a i)) := by
    by_contra! h
    apply (IsLocalRing.maximalIdeal R).one_notMem
    have he : (∑ j, constantCoeff (a j) * constantCoeff (w j)) = 1 := by
      simpa only [map_sum, map_mul, map_one] using
        congrArg (constantCoeff : A →+* R) ((happ w).trans hw)
    rw [← he]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _
      ((IsLocalRing.mem_maximalIdeal _).mpr (h j))
  obtain ⟨i, u, hu⟩ := hex
  let c : (Fin (k+1) → A) →ₗ[A] A :=
    ∑ j, (C (constantCoeff (a j)) : A) • (LinearMap.proj j : (Fin (k+1) → A) →ₗ[A] A)
  have hc (v : Fin (k+1) → A) :
      c v = ∑ j, (C (constantCoeff (a j)) : A) * v j := by
    simp only [c, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hspec (v : Fin (k+1) → A) : constantCoeff (l v) = constantCoeff (c v) := by
    rw [← happ, hc]
    simp only [map_sum, map_mul, constantCoeff_C]
  have hp : (C (↑(u⁻¹) : R) : A) * c (Pi.single i 1) = 1 := by
    rw [hc]
    simp [Pi.single_apply, ← hu, ← map_mul]
  obtain ⟨T, hT⟩ := pivot c i _ hp
  let f := l.comp T.toLinearMap
  have normal (j : Fin (k+1)) :
      constantCoeff (f (Pi.single j 1)) = if i = j then 1 else 0 := by
    change constantCoeff (l (T (Pi.single j 1))) = _
    rw [hspec, hT]
    simp [Pi.single_apply, apply_ite constantCoeff]
  have hfw : f (T.symm w) = 1 := by
    change l (T (T.symm w)) = 1
    rw [T.apply_symm_apply, hw]
  obtain ⟨E, hE⟩ := rows (fun j => f (Pi.single j 1)) (T.symm w)
    ((row_formula f _).trans hfw) ⟨i, normal⟩
  refine ⟨T.symm.trans E, fun v => ?_⟩
  rw [LinearEquiv.trans_apply, hE, row_formula]
  change l (T (T.symm v)) = l v
  rw [T.apply_symm_apply]

private theorem removeStable {A P : Type} [CommRing A] [AddCommGroup P] [Module A P]
    (rows : ∀ k : ℕ, 2 ≤ k → ∀ l : (Fin (k+1) → A) →ₗ[A] A, ∀ w, l w = 1 →
      ∃ e : (Fin (k+1) → A) ≃ₗ[A] (Fin (k+1) → A), ∀ v, e v 0 = l v)
    (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (E : ((Fin m → A) × P) ≃ₗ[A] (Fin (d+m) → A)) :
    Nonempty (P ≃ₗ[A] (Fin d → A)) := by
  induction m with
  | zero =>
    let z : ((Fin 0 → A) × P) ≃ₗ[A] P :=
      (LinearEquiv.prodComm A _ _).trans LinearEquiv.prodUnique
    exact ⟨z.symm.trans E⟩
  | succ m ih =>
    let M := (Fin m → A) × P
    let e : (A × M) ≃ₗ[A] (Fin (d+m+1) → A) :=
      (LinearEquiv.prodAssoc A A (Fin m → A) P).symm.trans
        (((splitCoord A m).symm.prodCongr (LinearEquiv.refl A P)).trans E)
    let l := (LinearMap.fst A A M).comp e.symm.toLinearMap
    have hl (x : A × M) : l (e x) = x.1 := congrArg Prod.fst (e.symm_apply_apply x)
    obtain ⟨g, hg⟩ := rows (d+m) (by omega) l (e (1, 0)) (hl (1, 0))
    obtain ⟨e'⟩ := cancelCoord ((e.trans g).trans (splitCoord A (d+m)))
      (fun x => (hg (e x)).trans (hl x))
    exact ih e'

/-- Stable freeness, with the free rank exceeding the stabilization by at least two. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R],
    ¬ IsField R → 1 ≤ ringKrullDim R →
    ∀ (n : ℕ) (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P]
      [Module.Finite (MvPolynomial (Fin n) R) P]
      [Module.Projective (MvPolynomial (Fin n) R) P], 0 < n →
      2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal (MvPolynomial (Fin n) R)), inferInstance⟩ →
      ∃ m d : ℕ, 2 ≤ d ∧ Nonempty
        (((Fin m → MvPolynomial (Fin n) R) × P) ≃ₗ[MvPolynomial (Fin n) R]
          (Fin (d+m) → MvPolynomial (Fin n) R))

/-- Complete a unimodular polynomial row that is a coordinate row at the origin. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R],
    ¬ IsField R → 1 ≤ ringKrullDim R → ∀ n : ℕ, 0 < n →
    let A := MvPolynomial (Fin n) R
    ∀ k : ℕ, 2 ≤ k → ∀ a b : Fin (k+1) → A, (∑ j, a j * b j) = 1 →
      (∃ i : Fin (k+1), ∀ j, constantCoeff (a j) = if i = j then 1 else 0) →
      ∃ e : (Fin (k+1) → A) ≃ₗ[A] (Fin (k+1) → A), ∀ v, e v 0 = ∑ j, a j * v j

theorem main : H1 → H2 → OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1.H3 := by
  intro stable rows R _ _ _ hF hd n P _ _ _ _ hn hr
  obtain ⟨m, d, hd', ⟨E⟩⟩ := stable R hF hd n P hn hr
  obtain ⟨e⟩ := removeStable (fun k hk =>
    complete R n k (rows R hF hd n hn k hk)) d hd' m E
  exact Module.Free.of_equiv e.symm

end OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1_H3_R1

