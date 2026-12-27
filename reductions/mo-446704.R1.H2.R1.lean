import OMAReductions.R_mo_446704_R1
import Mathlib

-- Reduction mo-446704.R1.H2.R1 of step mo-446704.R1.H2
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/446704

/-!
For complex coordinates on the unit circle, the square of a normalized
Vandermonde product is -16 times the area squared. Specialize the finite
coordinate algebra to algebraic numbers. Inverting the coordinates and
their differences before specialization keeps all points distinct and
nonzero, while specialization can only decrease the number of values.
-/

namespace OMA.R_mo_446704_R1_H2_R1

open OMA.S_mo_446704 (area areas)
open Complex (I)

private lemma product_identity (x y z X Y Z : ℂ)
    (hx : x * X = 1) (hy : y * Y = 1) (hz : z * Z = 1) :
    (x - y) * (y - z) * (z - x) =
      (x * Y - y * X + (y * Z - z * Y) + (z * X - x * Z)) * (x * y * z) := by
  linear_combination (y^2*z-z^2*y)*hx + (z^2*x-x^2*z)*hy + (x^2*y-y^2*x)*hz

private lemma on_circle (x : ℝ × ℝ) (hx : x.1 ^ 2 + x.2 ^ 2 = 1) :
    ((x.1 : ℂ) + x.2 * I) * ((x.1 : ℂ) - x.2 * I) = 1 := by
  rw [← sq_sub_sq, mul_pow, Complex.I_sq]
  have h := congrArg Complex.ofReal hx
  push_cast at h
  linear_combination h

private lemma area_identity (x y z : ℝ × ℝ) (hx : x.1 ^ 2 + x.2 ^ 2 = 1)
    (hy : y.1 ^ 2 + y.2 ^ 2 = 1) (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    let u := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I
    ((u x - u y) * (u y - u z) * (u z - u x)) ^ 2 =
      (-16 * (area x y z : ℂ) ^ 2) * (u x * u y * u z) ^ 2 := by
  dsimp only
  rw [product_identity _ _ _ _ _ _ (on_circle x hx) (on_circle y hy) (on_circle z hz), mul_pow]
  congr 1
  let D := (y.1 - x.1) * (z.2 - x.2) - (z.1 - x.1) * (y.2 - x.2)
  have aux : (area x y z : ℂ)^2 = (D : ℂ)^2 / 4 := by
    rw [← Complex.ofReal_pow, show area x y z = |D| / 2 from rfl, div_pow, sq_abs]
    push_cast
    ring
  rw [aux]
  calc
    _ = (-2 * (D : ℂ) * I) ^ 2 := by
      congr 1
      dsimp [D]
      push_cast
      ring
    _ = _ := by rw [mul_pow, Complex.I_sq]; ring

private lemma area_set_finite (P : Finset (ℝ × ℝ)) : (areas P).Finite := by
  apply (Set.finite_range (fun t : P × P × P =>
    area t.1.val t.2.1.val t.2.2.val)).subset
  rintro a ⟨x, hx, y, hy, z, hz, _, _, _, rfl⟩
  exact ⟨(⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩), rfl⟩

private lemma preserved_nonzero {K : Subalgebra ℚ ℂ} (φ : K →ₐ[ℚ] ℂ) (x : K)
    (hx : (x : ℂ) ≠ 0) (hi : (x : ℂ)⁻¹ ∈ K) : φ x ≠ 0 := by
  have he : x * (⟨(x : ℂ)⁻¹, hi⟩ : K) = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ hx
  have hm := congrArg φ he
  rw [map_mul, map_one] at hm
  exact left_ne_zero_of_mul_eq_one hm

/-- The weak Nullstellensatz for a finitely generated subalgebra of ℂ. -/
def H1 : Prop :=
  ∀ S : Finset ℂ, ∃ φ : Algebra.adjoin ℚ (S : Set ℂ) →ₐ[ℚ] ℂ,
    ∀ z, IsAlgebraic ℚ (φ z)

/-- Expansion on nonzero algebraic numbers. There is no unit circle
condition here, and the variables are distinct. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 3 ≤ A.card →
    (∀ a ∈ A, a ≠ 0 ∧ IsAlgebraic ℚ a) →
    c * (A.card : ℝ) ^ 2 ≤
      ({q : ℂ | ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        q = ((a - b) * (b - d) * (d - a) / (a * b * d)) ^ 2} : Set ℂ).ncard

theorem main : H1 → H2 → OMA.R_mo_446704_R1.H2 := by
  classical
  intro hsp hb
  obtain ⟨c, hc, hbound⟩ := hb
  refine ⟨c, hc, ?_⟩
  intro P hP hcircle _
  let u : P → ℂ := fun p => (p.val.1 : ℂ) + p.val.2 * I
  have hu : Function.Injective u := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · simpa [u] using congrArg Complex.re h
    · simpa [u] using congrArg Complex.im h
  have hn (p : P) : u p ≠ 0 :=
    left_ne_zero_of_mul_eq_one (on_circle p.val (hcircle p.val p.property))
  let v : ℝ → ℂ := fun a => -16 * (a : ℂ) ^ 2
  have hfin := area_set_finite P
  let S : Finset ℂ := Finset.univ.image u ∪
    Finset.univ.image (fun p : P => (u p)⁻¹) ∪
    Finset.univ.image (fun p : P × P => (u p.1 - u p.2)⁻¹) ∪
    hfin.toFinset.image v
  let K := Algebra.adjoin ℚ (S : Set ℂ)
  have mem (x : ℂ) (hx : x ∈ S) : x ∈ K := Algebra.subset_adjoin hx
  let U : P → K := fun p => ⟨u p, mem _ (by
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))))⟩
  obtain ⟨φ, hφ⟩ := hsp S
  let w := fun p : P => φ (U p)
  have hw (p : P) : w p ≠ 0 := by
    apply preserved_nonzero φ (U p) (hn p)
    apply mem
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)))
  have hinj : Function.Injective w := by
    intro p q he
    by_contra h
    have hdiff : φ (U p - U q) ≠ 0 := by
      apply preserved_nonzero φ _ (sub_ne_zero.mpr (hu.ne h))
      apply mem
      simp only [S, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(p,q), Finset.mem_univ _, rfl⟩))
    rw [map_sub] at hdiff
    exact hdiff (sub_eq_zero.mpr he)
  let A : Finset ℂ := Finset.univ.image w
  have hcard : A.card = P.card := by
    rw [show A = Finset.univ.image w from rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe]
  have hA : ∀ a ∈ A, a ≠ 0 ∧ IsAlgebraic ℚ a := by
    intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨hw p, hφ (U p)⟩
  let V : ℝ → K := fun a => if h : v a ∈ K then ⟨v a, h⟩ else 0
  let g : ℝ → ℂ := fun a => φ (V a)
  have hlow := hbound A (hcard.symm ▸ hP) hA
  rw [hcard] at hlow
  refine hlow.trans ?_
  apply Nat.cast_le.mpr
  refine le_trans (Set.ncard_le_ncard ?_ (hfin.image g)) (Set.ncard_image_le hfin)
  rintro q ⟨a, ha, b, hb, d, hd, hab, had, hbd, rfl⟩
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hd
  let t := area x.val y.val z.val
  have ht : t ∈ areas P :=
    ⟨x.val, x.property, y.val, y.property, z.val, z.property,
      fun h => hab (congrArg w (Subtype.ext h)),
      fun h => had (congrArg w (Subtype.ext h)),
      fun h => hbd (congrArg w (Subtype.ext h)), rfl⟩
  refine ⟨t, ht, ?_⟩
  have hv : v t ∈ K := mem _ (Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨t, hfin.mem_toFinset.mpr ht, rfl⟩)))
  have hcross : ((U x - U y) * (U y - U z) * (U z - U x)) ^ 2 =
      V t * (U x * U y * U z) ^ 2 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub, V, dif_pos hv]
    exact area_identity x.val y.val z.val (hcircle _ x.property)
      (hcircle _ y.property) (hcircle _ z.property)
  have he := congrArg φ hcross
  simp only [map_pow, map_mul, map_sub] at he
  symm
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (hw x) (hw y)) (hw z)))]
  exact he

end OMA.R_mo_446704_R1_H2_R1
