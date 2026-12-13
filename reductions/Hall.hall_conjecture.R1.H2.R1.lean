import OMAReductions.R_Hall_hall_conjecture_R1
import Mathlib

/-!
# From small square–cube gaps to unit values of binary cubics

The monic cubic with coefficients (1,0,-3x,2y) represents one at (1,0).
Its quadratic covariant has value x there and discriminant four times
the signed gap. A primitive zero of the cubic forces an integral root,
and the resulting factorization already gives a uniform gap estimate.

H1 is binary quadratic reduction for either sign of the discriminant.
H2 asks for a uniform height bound at unit representations of cubics
without rational roots, only in the reduced coordinates. The change
of variables moves the unit vector as well as the two forms.
-/

namespace OMA.R_Hall_hall_conjecture_R1_H2_R1

private theorem root_bound {x y t : ℤ} (hx : 2 ≤ x) (hne : y^2 ≠ x^3)
    (ht : t^3 - 3*x*t + 2*y = 0) : x ≤ 4*(y^2 - x^3)^2 := by
  have fac : 4*(y^2 - x^3) = (t^2 - x)^2 * (t^2 - 4*x) := by
    linear_combination (2*y - t^3 + 3*x*t) * ht
  have hn : (t^2 - x)^2 * (t^2 - 4*x) ≠ 0 :=
    fac ▸ mul_ne_zero (by decide : (4 : ℤ) ≠ 0) (sub_ne_zero.mpr hne)
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
  have ha' : 1 ≤ (t^2 - x)^2 := by
    have := lt_of_le_of_ne (sq_nonneg (t^2 - x)) (Ne.symm ha)
    omega
  have hb' := Int.one_le_abs hb
  have h : x ≤ |4*(y^2 - x^3)| := by
    rw [fac, abs_mul, abs_of_nonneg (sq_nonneg _)]
    by_cases small : t^2 ≤ 3*x
    · have lower : x ≤ |t^2 - 4*x| := (show x ≤ -(t^2 - 4*x) by omega).trans (neg_le_abs _)
      exact lower.trans (le_mul_of_one_le_left (abs_nonneg _) ha')
    · have hsq : x ≤ (t^2 - x)^2 := by nlinarith
      exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hb')
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 4)] at h
  have hh := Int.one_le_abs (sub_ne_zero.mpr hne)
  have hle := le_mul_of_one_le_right (abs_nonneg (y^2 - x^3)) hh
  rw [← pow_two, sq_abs] at hle
  exact h.trans (mul_le_mul_of_nonneg_left hle (by decide))

private theorem zero_bound {x y u v : ℤ} (hx : 2 ≤ x) (hne : y^2 ≠ x^3)
    (hcop : IsCoprime u v) (hz : u^3 - 3*x*u*v^2 + 2*y*v^3 = 0) :
    x ≤ 4*(y^2 - x^3)^2 := by
  have hd : v ∣ u^3 := by
    refine ⟨3*x*u*v - 2*y*v^2, ?_⟩
    linear_combination hz
  rcases Int.isUnit_iff.mp ((hcop.pow_left (m := 3)).symm.isUnit_of_dvd hd) with h | h
  · subst v
    apply root_bound (t := u) hx hne
    linear_combination hz
  · subst v
    apply root_bound (t := -u) hx hne
    linear_combination -hz

private theorem primitive {p q r s i j : ℤ} (det : p*s - q*r = 1)
    (h : IsCoprime i j) : IsCoprime (p*i + q*j) (r*i + s*j) := by
  obtain ⟨m, n, hmn⟩ := h
  refine ⟨m*s - n*r, n*p - m*q, ?_⟩
  linear_combination (m*i + n*j) * det + hmn

set_option maxHeartbeats 1200000 in
private theorem transport {x y K : ℤ} {p q r s : ℤ}
    (det : p*s - q*r = 1) (hne : y^2 ≠ x^3)
    (hr : let U := x*p^2 + (-2*y)*p*r + x^2*r^2
          let V := 2*x*p*q + (-2*y)*(p*s + q*r) + 2*x^2*r*s
          let W := x*q^2 + (-2*y)*q*s + x^2*s^2
          (U = 0 ∧ 2 * |W| ≤ |V|) ∨ (U ≠ 0 ∧ |V| ≤ |U| ∧ |U| ≤ |W|))
    (irr : ∀ i j : ℤ, IsCoprime i j → i^3 - 3*x*i*j^2 + 2*y*j^3 ≠ 0)
    (bound : ∀ a b c d : ℤ,
      let A := b^2 - a*c
      let B := b*c - a*d
      let C := c^2 - b*d
      B^2 - 4*A*C ≠ 0 →
      ((A = 0 ∧ 2 * |C| ≤ |B|) ∨ (A ≠ 0 ∧ |B| ≤ |A| ∧ |A| ≤ |C|)) →
      (∀ i j : ℤ, IsCoprime i j → a*i^3 + 3*b*i^2*j + 3*c*i*j^2 + d*j^3 ≠ 0) →
      ∀ u v : ℤ, a*u^3 + 3*b*u^2*v + 3*c*u*v^2 + d*v^3 = 1 →
        A*u^2 + B*u*v + C*v^2 ≤ K * (B^2 - 4*A*C)^2) :
    x ≤ 16*K*(y^2 - x^3)^2 := by
  let a := p^3 - 3*x*p*r^2 + 2*y*r^3
  let b := p^2*q - x*(2*p*r*s + q*r^2) + 2*y*r^2*s
  let c := p*q^2 - x*(p*s^2 + 2*q*r*s) + 2*y*r*s^2
  let d := q^3 - 3*x*q*s^2 + 2*y*s^3
  let A := x*p^2 + (-2*y)*p*r + x^2*r^2
  let B := 2*x*p*q + (-2*y)*(p*s + q*r) + 2*x^2*r*s
  let C := x*q^2 + (-2*y)*q*s + x^2*s^2
  have sub (i j : ℤ) : a*i^3 + 3*b*i^2*j + 3*c*i*j^2 + d*j^3 =
      (p*i + q*j)^3 - 3*x*(p*i + q*j)*(r*i + s*j)^2 + 2*y*(r*i + s*j)^3 := by
    dsimp only [a, b, c, d]
    ring
  have hA : b^2 - a*c = A := by
    calc
      _ = (p*s - q*r)^2 * A := by dsimp only [a, b, c, A]; ring
      _ = A := by rw [det, one_pow, one_mul]
  have hB : b*c - a*d = B := by
    calc
      _ = (p*s - q*r)^2 * B := by dsimp only [a, b, c, d, B]; ring
      _ = B := by rw [det, one_pow, one_mul]
  have hC : c^2 - b*d = C := by
    calc
      _ = (p*s - q*r)^2 * C := by dsimp only [b, c, d, C]; ring
      _ = C := by rw [det, one_pow, one_mul]
  have discr : B^2 - 4*A*C = 4*(y^2 - x^3) := by
    calc
      _ = (p*s - q*r)^2 * (4*(y^2 - x^3)) := by dsimp only [A, B, C]; ring
      _ = _ := by rw [det, one_pow, one_mul]
  have unit : a*s^3 + 3*b*s^2*(-r) + 3*c*s*(-r)^2 + d*(-r)^3 = 1 := by
    rw [sub, show p*s + q*(-r) = 1 by linarith, show r*s + s*(-r) = 0 by ring]
    norm_num
  have val : A*s^2 + B*s*(-r) + C*(-r)^2 = x := by
    calc
      _ = x*(p*s - q*r)^2 := by dsimp only [A, B, C]; ring
      _ = x := by rw [det, one_pow, mul_one]
  have hb := bound a b c d
  dsimp only at hb
  rw [hA, hB, hC, discr] at hb
  have hirr (i j : ℤ) (hij : IsCoprime i j) : a*i^3 + 3*b*i^2*j + 3*c*i*j^2 + d*j^3 ≠ 0 := by
    rw [sub]
    exact irr _ _ (primitive det hij)
  have ht := hb (mul_ne_zero (by decide) (sub_ne_zero.mpr hne)) hr hirr s (-r) unit
  rw [val] at ht
  linarith only [ht]

/-- Reduce a nonsingular integral quadratic form by a determinant-one substitution.
The first alternative in the conclusion allows an isotropic first column. -/
def H1 : Prop :=
  ∀ A B C : ℤ, B^2 - 4*A*C ≠ 0 →
    ∃ p q r s : ℤ, p*s - q*r = 1 ∧
      let U := A*p^2 + B*p*r + C*r^2
      let V := 2*A*p*q + B*(p*s + q*r) + 2*C*r*s
      let W := A*q^2 + B*q*s + C*s^2
      (U = 0 ∧ 2 * |W| ≤ |V|) ∨ (U ≠ 0 ∧ |V| ≤ |U| ∧ |U| ≤ |W|)

/-- Bound the quadratic covariant at every integral unit representation,
uniformly over reduced cubics without a primitive zero. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ a b c d : ℤ,
    let A := b^2 - a*c
    let B := b*c - a*d
    let C := c^2 - b*d
    B^2 - 4*A*C ≠ 0 →
    ((A = 0 ∧ 2 * |C| ≤ |B|) ∨ (A ≠ 0 ∧ |B| ≤ |A| ∧ |A| ≤ |C|)) →
    (∀ i j : ℤ, IsCoprime i j → a*i^3 + 3*b*i^2*j + 3*c*i*j^2 + d*j^3 ≠ 0) →
    ∀ u v : ℤ, a*u^3 + 3*b*u^2*v + 3*c*u*v^2 + d*v^3 = 1 →
      A*u^2 + B*u*v + C*v^2 ≤ (K : ℤ) * (B^2 - 4*A*C)^2

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R1.H2 := by
  rintro reduce ⟨K, bound⟩
  refine ⟨4*(K+2), by omega, ?_⟩
  intro x y hx _ hne _
  have hx' : (2 : ℤ) ≤ x := by exact_mod_cast hx
  have est : (x : ℤ) ≤ 16*((K : ℤ)+1)*((y : ℤ)^2 - (x : ℤ)^3)^2 := by
    by_cases hi : ∀ i j : ℤ, IsCoprime i j → i^3 - 3*(x : ℤ)*i*j^2 + 2*y*j^3 ≠ 0
    · obtain ⟨p, q, r, s, det, hr⟩ := reduce x (-2*y) ((x : ℤ)^2) (by
        rw [show (-2*(y : ℤ))^2 - 4*x*(x : ℤ)^2 = 4*((y : ℤ)^2 - (x : ℤ)^3) by ring]
        exact mul_ne_zero (by decide) (sub_ne_zero.mpr hne))
      exact (transport det hne hr hi bound).trans
        (mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _))
    · push Not at hi
      obtain ⟨i, j, hij, hz⟩ := hi
      exact (zero_bound hx' hne hij hz).trans
        (mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _))
  push_cast
  have hsq : 0 < ((y : ℤ)^2 - (x : ℤ)^3)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  exact est.trans_lt (mul_lt_mul_of_pos_right (by nlinarith) hsq)

end OMA.R_Hall_hall_conjecture_R1_H2_R1
