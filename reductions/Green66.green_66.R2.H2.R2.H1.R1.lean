import OMAReductions.R_Green66_green_66_R2_H2_R2
import Mathlib

-- Reduction Green66.green_66.R2.H2.R2.H1.R1 of step Green66.green_66.R2.H2.R2.H1
-- Credit: @minimumnz

namespace OMA.R_Green66_green_66_R2_H2_R2_H1_R1

/-!
Remove the smooth area contribution before estimating moments. For each
column, the square root chord at the longer width is bounded by the
rescaled short chord, with no loss even at the edge of the circle.
It suffices to control the larger of the two adverse rounding errors,
with the short error expressed in long-window units.

H1 asks for a pointwise bound of order t^(15/4) in these units.
H2 is a fourth moment, allowing an arbitrary constant. Interpolation
saves half a power of t in the desired sixth moment. These are
sufficient conditions. Neither estimate is asserted here.
-/
open Finset

private lemma chord (d u w : ℝ) (hd : 0 ≤ d) (hu : 0 ≤ u) (hw : 1 ≤ w) :
    Real.sqrt (d+w*u)-Real.sqrt d ≤ w*(Real.sqrt (d+u)-Real.sqrt d) := by
  have h := Real.sqrt_le_sqrt (show d ≤ d+u by linarith)
  have hw' : 0 ≤ w := by linarith
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  refine ⟨add_nonneg (mul_nonneg hw' (sub_nonneg.mpr h)) (Real.sqrt_nonneg _), ?_⟩
  have h1 := Real.sq_sqrt hd
  have h2 := Real.sq_sqrt (add_nonneg hd hu)
  have h3 := mul_nonneg (mul_nonneg hw' (sub_nonneg.mpr hw))
    (sq_nonneg (Real.sqrt (d+u) - Real.sqrt d))
  nlinarith only [h1, h3, congrArg (fun z : ℝ => w*z) h1,
    congrArg (fun z : ℝ => w*z) h2]

private lemma compare_counts (A B w : ℕ) (X Y : ℝ)
    (h : X ≤ (w:ℝ)*Y) (R : ℝ)
    (hr : 0 ≤ R) (ha : (A:ℝ)-X ≤ R) (hb : (w:ℝ)*(Y-B) ≤ R) :
    ((2 * (A - w*B) : ℕ) : ℝ) ≤ 4*R := by
  by_cases hle : w*B ≤ A
  · rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]
    simp only [mul_zero, Nat.cast_zero]
    positivity

private lemma interpolate (S : Finset ℕ) (F : ℕ → ℕ) (R : ℕ → ℝ) (t K : ℕ)
    (ht : (4096*K+1)^2 ≤ t)
    (ha : ∀ j ∈ S, (F j : ℝ) ≤ 4*R j)
    (hb : ∀ j ∈ S, R j ^ 2 ≤ (t:ℝ)^7 * (Nat.sqrt t : ℝ))
    (hc : ∑ j ∈ S, R j ^ 4 ≤ (K:ℝ)*(t:ℝ)^16) :
    ∑ j ∈ S, (F j)^6 < (t^4)^6 := by
  have hs := Nat.le_sqrt'.mpr ht
  have hs' : 4096*(K:ℝ) < (Nat.sqrt t : ℝ) := by exact_mod_cast
    (show 4096*K < Nat.sqrt t by omega)
  have hp : 0 < (t:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) ht)
  have hroot : 0 < (Nat.sqrt t : ℝ) := lt_of_le_of_lt (by positivity) hs'
  have hsave : 4096*(K:ℝ)*Nat.sqrt t < t := by
    exact (mul_lt_mul_of_pos_right hs' hroot).trans_le (by
      exact_mod_cast Nat.sqrt_le t)
  have hreal : (∑ j ∈ S, (F j : ℝ)^6) < ((t:ℝ)^4)^6 := by
    calc
      _ ≤ ∑ j ∈ S, (4^6 * ((t:ℝ)^7 * Nat.sqrt t)) * R j ^ 4 := by
        refine sum_le_sum fun j hj => ?_
        calc
          _ ≤ (4*R j)^6 := pow_le_pow_left₀ (by positivity) (ha j hj) _
          _ = 4^6 * R j ^ 2 * R j ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb j hj) (by positivity)) (by positivity)
      _ = _ := (mul_sum S (fun j => R j ^ 4) (4^6 * ((t:ℝ)^7 * Nat.sqrt t))).symm
      _ ≤ (4^6 * ((t:ℝ)^7 * Nat.sqrt t)) * (K*t^16 : ℝ) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (4096*(K:ℝ)*Nat.sqrt t) * (t:ℝ)^23 := by ring
      _ < (t:ℝ) * (t:ℝ)^23 := mul_lt_mul_of_pos_right hsave (by positivity)
      _ = _ := by ring
  exact_mod_cast hreal

def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let C := fun j w : ℕ => ∑ x ∈ range (t^4),
      (Nat.sqrt (j*t^2 + w - x^2) - Nat.sqrt (j*t^2 - x^2))
    let M := fun j w : ℕ => ∑ x ∈ range (t^4),
      (Real.sqrt (((j*t^2-x^2 : ℕ) : ℝ) + w) - Real.sqrt ((j*t^2-x^2 : ℕ) : ℝ))
    let R := fun j : ℕ => max 0 (max
      ((C j (16384*t^4) : ℝ) - M j (16384*t^4))
      (((16384*t : ℕ) : ℝ) * (M j (t^3) - (C j (t^3) : ℝ))))
    ∀ j ∈ Icc (t^6) (80^4*t^6), R j ^ 2 ≤ (t:ℝ)^7 * (Nat.sqrt t : ℝ)

def H2 : Prop :=
  ∃ K T : ℕ, ∀ t : ℕ, T ≤ t →
    let C := fun j w : ℕ => ∑ x ∈ range (t^4),
      (Nat.sqrt (j*t^2 + w - x^2) - Nat.sqrt (j*t^2 - x^2))
    let M := fun j w : ℕ => ∑ x ∈ range (t^4),
      (Real.sqrt (((j*t^2-x^2 : ℕ) : ℝ) + w) - Real.sqrt ((j*t^2-x^2 : ℕ) : ℝ))
    let R := fun j : ℕ => max 0 (max
      ((C j (16384*t^4) : ℝ) - M j (16384*t^4))
      (((16384*t : ℕ) : ℝ) * (M j (t^3) - (C j (t^3) : ℝ))))
    (∑ j ∈ Icc (t^6) (80^4*t^6), R j ^ 4) ≤ (K:ℝ)*(t:ℝ)^16

theorem main : H1 → H2 → OMA.R_Green66_green_66_R2_H2_R2.H1 := by
  rintro ⟨T,hT⟩ ⟨K,U,hU⟩
  refine ⟨max (max T U) ((4096*K+1)^2), ?_⟩
  intro t ht
  obtain ⟨htu,hk⟩ := max_le_iff.mp ht
  obtain ⟨ht',hu⟩ := max_le_iff.mp htu
  let C := fun j w : ℕ => ∑ x ∈ range (t^4),
    (Nat.sqrt (j*t^2 + w - x^2) - Nat.sqrt (j*t^2 - x^2))
  let M := fun j w : ℕ => ∑ x ∈ range (t^4),
    (Real.sqrt (((j*t^2-x^2 : ℕ) : ℝ) + w) - Real.sqrt ((j*t^2-x^2 : ℕ) : ℝ))
  let R := fun j : ℕ => max 0 (max
    ((C j (16384*t^4) : ℝ) - M j (16384*t^4))
    (((16384*t : ℕ) : ℝ) * (M j (t^3) - (C j (t^3) : ℝ))))
  refine interpolate _ (fun j => 2 * (C j (16384*t^4) - 16384*t*C j (t^3)))
    R t K hk ?_ (hT t ht') (hU t hu)
  intro j _
  have ht1 : 1 ≤ t := le_trans (show 1 ≤ (4096*K+1)^2 by exact Nat.succ_le_of_lt (by positivity)) hk
  have smooth : M j (16384*t^4) ≤ ((16384*t : ℕ) : ℝ)*M j (t^3) := by
    unfold M
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hw : (1:ℝ) ≤ ((16384*t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 16384*t)
    rw [show ((16384*t^4 : ℕ) : ℝ) = ((16384*t : ℕ) : ℝ)*((t^3 : ℕ) : ℝ) by
      push_cast; ring]
    exact chord _ _ _ (by positivity) (by positivity) hw
  exact compare_counts _ _ _ _ _ smooth (R j) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Green66_green_66_R2_H2_R2_H1_R1
