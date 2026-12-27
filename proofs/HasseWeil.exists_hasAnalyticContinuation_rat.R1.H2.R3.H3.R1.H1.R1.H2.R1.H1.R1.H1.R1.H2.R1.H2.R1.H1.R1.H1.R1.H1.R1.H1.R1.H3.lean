import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The determinant of a quadratic induction

The two diagonal characters multiply to the determinant on the subgroup.
Outside the subgroup, the determinant is minus the character evaluated
at the square. The integral cube root (√(-3) - 1)/2 distinguishes the
two Frobenius actions even in residue characteristic two.
-/

namespace RayDeterminant

open scoped Classical

private lemma roots {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) (h : (3 : R) ∉ P)
    {x y : R} (hx : x^2 + x + 1 = 0) (hy : y^2 + y + 1 = 0) (hm : x - y ∈ P) :
    x = y := by
  by_contra hne
  have hprod : (x - y) * (x + y + 1) = 0 := by linear_combination hx - hy
  have hs := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  have e : -((x - y)^2) = 3 := by
    linear_combination (x + y + 1) * hs - 2 * hx - 2 * hy
  apply h
  rw [← e, pow_two]
  exact P.neg_mem (P.mul_mem_left _ hm)

set_option maxHeartbeats 700000 in
private lemma cyclotomic {L : Type} [Field L] [CharZero L] (u : L) (hu : u^2 = -3)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (σ : L ≃ₐ[ℚ] L)
    (P : Ideal (integralClosure ℤ L)) (hm : P.IsMaximal)
    (hpP : ((p : ℤ) : integralClosure ℤ L) ∈ P)
    (hf : ∀ x : integralClosure ℤ L,
      ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x^p ∈ P) :
    σ u = if p % 3 = 1 then u else -u := by
  have hcop := (Nat.coprime_primes hp Nat.prime_three).mpr hp3
  have h3 : (3 : integralClosure ℤ L) ∉ P := by
    haveI : P.IsPrime := hm.isPrime
    rw [Int.cast_natCast] at hpP
    have hc : IsCoprime (p : integralClosure ℤ L) 3 := by
      simpa using hcop.cast (R := integralClosure ℤ L)
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hc hpP
  have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hne : p % 3 ≠ 0 := fun h =>
      Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm (Nat.dvd_of_mod_eq_zero h)
    omega
  let z := (u - 1) / 2
  have hz : z^2 + z + 1 = 0 := by
    dsimp only [z]
    field_simp
    linear_combination hu
  have hz3 : z^3 = 1 := by linear_combination (z - 1) * hz
  have hzint : IsIntegral ℤ z := by
    apply IsIntegral.of_pow (by norm_num : 0 < 3)
    rw [hz3]
    exact isIntegral_one
  have hzp : (z ^ p)^2 + z ^ p + 1 = 0 := by
    rw [pow_eq_pow_mod p hz3]
    rcases hpmod with he | he
    · rw [he, pow_one]
      exact hz
    · rw [he, ← pow_mul, show (2:ℕ) * 2 = 3 + 1 by decide,
        pow_succ, hz3, one_mul, add_comm z]
      exact hz
  let ι : integralClosure ℤ L →+* L := (integralClosure ℤ L).toSubring.subtype
  have hinj : Function.Injective ι := Subtype.coe_injective
  let a : integralClosure ℤ L := ⟨z, hzint⟩
  obtain ⟨b, hb, he⟩ := hf a
  have ha : (a^p)^2 + a^p + 1 = 0 := by
    apply hinj
    rw [map_add, map_add, map_pow, map_pow, map_one, map_zero]
    exact hzp
  have hb' : b^2 + b + 1 = 0 := by
    apply hinj
    rw [map_add, map_add, map_pow, map_one, map_zero, show ι b = σ z from hb]
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg σ hz
  have hσ : σ z = z^p := by
    calc
      σ z = ι b := hb.symm
      _ = ι (a ^ p) := congrArg ι (roots P h3 hb' ha he)
      _ = z^p := map_pow ι a p
  have hu' : u = 2 * z + 1 := by dsimp only [z]; ring
  have hsu := congrArg σ hu'
  rw [map_add, map_mul, map_ofNat, map_one, hσ, pow_eq_pow_mod p hz3] at hsu
  rcases hpmod with he | he
  · rw [if_pos he, hsu, he, pow_one]
    exact hu'.symm
  · rw [if_neg (by omega : p % 3 ≠ 1), hsu, he]
    linear_combination 2 * hz + hu'

private lemma same_square {G : Type} [Group G] {H : Subgroup G} [H.Normal]
    (χ : H →* ℂ) (hi : H.index = 2) {r g : G} (hr : r ∉ H) (hg : g ∉ H) (k : g*g ∈ H) :
    χ (MulAut.conjNormal r (⟨g*g,k⟩ : H)) = χ ⟨g*g,k⟩ := by
  let u : H := ⟨r * g, (Subgroup.mul_mem_iff_of_index_two hi).mpr (iff_of_false hr hg)⟩
  let x : H := ⟨g*g,k⟩
  have he : MulAut.conjNormal r x = u * x * u⁻¹ := by
    apply Subtype.ext
    change r * (g*g) * r⁻¹ = (r*g) * (g*g) * (r*g)⁻¹
    group
  change χ (MulAut.conjNormal r x) = χ x
  rw [he, map_mul, map_mul, mul_comm (χ u), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end RayDeterminant

open RayDeterminant
open scoped Classical

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro L _ _ H _ r χ hi hr t w hdet F
  obtain ⟨e, hdet⟩ := hdet
  let u : L := ⟨w,e⟩
  have hsq : w^2 = -3 := by
    dsimp only [w]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : u^2 = -3 := by
    apply L.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    exact hsq
  have hne : w ≠ 0 := by
    intro hz
    rw [hz] at hsq
    norm_num at hsq
  have tr (h : H) : t h.val = χ h + χ (MulAut.conjNormal r h) := by
    dsimp only [t]
    rw [dif_pos h.property]
  have diagonal (h : H) (d : ℂ) (ha : ((h : L ≃ₐ[ℚ] L) u : ℂ) = d * w) :
      χ h * χ (MulAut.conjNormal r h) = d := by
    have hs : t h.val ^ 2 - t (h.val * h.val) = 2 * (χ h * χ (MulAut.conjNormal r h)) := by
      change t h.val ^ 2 - t (h*h : H).val = _
      rw [tr h, tr (h*h), map_mul χ, map_mul (MulAut.conjNormal r), map_mul χ]
      ring
    have hd := hdet h.val
    change 2 * ((h : L ≃ₐ[ℚ] L) u : ℂ) = _ at hd
    rw [ha, hs] at hd
    apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
    apply mul_right_cancel₀ hne
    simpa only [mul_assoc] using hd.symm
  constructor
  · intro h hc
    apply diagonal
    rw [hc]
    change star (Complex.I * (Real.sqrt 3 : ℂ)) = -1 * (Complex.I * (Real.sqrt 3 : ℂ))
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_one_mul]
  · intro p hp hp3 σ hf d
    obtain ⟨P, hm, hpP, hf⟩ := hf
    have hfr := cyclotomic u hu hp hp3 σ P hm hpP hf
    have ha : (σ u : ℂ) = d * w := by
      change L.subtype (σ u) = d * w
      rw [hfr]
      by_cases he : p % 3 = 1
      · simp only [d, if_pos he, one_mul] <;> rfl
      · simp only [d, if_neg he, map_neg, neg_one_mul] <;> rfl
    by_cases h : σ ∈ H
    · rw [dif_pos h]
      exact diagonal ⟨σ,h⟩ d ha
    · rw [dif_neg h]
      have k : σ * σ ∈ H := (Subgroup.mul_mem_iff_of_index_two hi).mpr Iff.rfl
      have hv : t σ = 0 := by dsimp only [t]; rw [dif_neg h]
      have hs : t (σ*σ) = χ ⟨σ*σ,k⟩ + χ ⟨σ*σ,k⟩ :=
        (tr ⟨σ*σ,k⟩).trans (congrArg (χ ⟨σ*σ,k⟩ + ·) (same_square χ hi hr h k))
      have hd := hdet σ
      change 2 * (σ u : ℂ) = _ at hd
      rw [ha, hv, hs] at hd
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
      apply mul_right_cancel₀ hne
      linear_combination hd
