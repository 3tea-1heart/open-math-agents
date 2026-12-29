import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1

-- Reduction mo-181683.R1.H2.R1.H3.R1.H2.R2 of step mo-181683.R1.H2.R1.H3.R1.H2
-- Credit: @minimumnz

/-!
For each x enumerate roots t of t² ≡ e modulo 2x² between 4x²/3 and
3x²/2. Each residue has at most one lift there. It fixes a=(t²-e)/(2x²)
and u=x²-a. Then y²=(x⁴+e)/u-x² determines at most one positive y.
Recover h as (xy-t)/a. These filters require no search over h or c.
For the positive sign these are roots of unity. For the negative sign
a prime divisor of x congruent to 3 modulo 4 already excludes a root.
The parity and cube split of @fufuminiuno-create in R1 motivates the
two signs here. Both now use the same elimination. Both remain open.
-/

namespace OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2

/-- Complete the square simultaneously in the two equations. -/
theorem paired_square {R : Type*} [CommRing R] (x c h u e : R)
    (hc : c^2 - x^2 = h^2*u) (he : u*(x^2+(c+h*x)^2) = x^4+e) :
    (c*x+h*u)^2 = 2*x^2*(x^2-u)+e ∧ x*(c+h*x)-(c*x+h*u) = h*(x^2-u) := by
  constructor
  · linear_combination (x^2-u) * hc + he
  · ring

theorem lift_unique {x t s : ℤ} (ht : 4*x^2 < 3*t) (ht' : 2*t < 3*x^2)
    (hs : 4*x^2 < 3*s) (hs' : 2*s < 3*x^2) (hd : 2*x^2 ∣ t-s) : t = s := by
  obtain ⟨k,hk⟩ := hd
  rcases lt_trichotomy k 0 with hl | hl | hl
  · linarith only [hk,ht,hs',sq_nonneg x,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
      (show k+1 ≤ 0 by omega)]
  · rw [hl, mul_zero] at hk
    omega
  · linarith only [hk,ht',hs,sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0 ≤ k-1 by omega)]

def H1 : Prop := ∀ x t : ℤ, 0 < x → 4*x^2 < 3*t → 2*t < 3*x^2 →
    2*x^2 ∣ t^2-1 →
    let a := (t^2-1) / (2*x^2)
    let u := x^2-a
    0 < u → 16*u < x^2 →
    ¬ ∃ y : ℤ, 4*x < y ∧ u*(x^2+y^2) = x^4+1 ∧
      a ∣ x*y-t ∧ x*y-t ∣ u*a ∧ 3*a ≤ x*y-t ∧
      (x*y-t)^2 < 17*u*a^2 ∧ (x*y-t)^2*u < x^2*a^2

def H2 : Prop := ∀ x t : ℤ, 0 < x → 4*x^2 < 3*t → 2*t < 3*x^2 →
    2*x^2 ∣ t^2-(-1) →
    let a := (t^2-(-1)) / (2*x^2)
    let u := x^2-a
    0 < u → 16*u < x^2 →
    ¬ ∃ y : ℤ, 4*x < y ∧ u*(x^2+y^2) = x^4+(-1) ∧
      a ∣ x*y-t ∧ x*y-t ∣ u*a ∧ 3*a ≤ x*y-t ∧
      (x*y-t)^2 < 17*u*a^2 ∧ (x*y-t)^2*u < x^2*a^2

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_mo_181683_R1_H2_R1_H3_R1.H2 := by
  intro hp hn h x c e hh hx hxc hc2 hd hsize he heq
  obtain ⟨k,hk⟩ := hd
  let u := h*k
  let y := c+h*x
  let t := c*x+h*u
  let a := x^2-u
  have hpos : 0 < h := by omega
  have hcu : c^2-x^2 = h^2*u := by unfold u; rw [hk]; ring
  have up : 0 < u := pos_of_mul_pos_right
    (show 0 < h^2*u by rw [← hcu]; nlinarith) (sq_nonneg h)
  have us : h^2 < 17*u := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg h)
    linarith only [hsize,hcu]
  have eq : u*(x^2+y^2) = x^4+e := by
    apply mul_left_cancel₀ (show h^2 ≠ 0 by positivity)
    rw [← mul_assoc, ← hcu, mul_comm (c^2-x^2)]
    exact heq
  have hy : 4*x < y := by unfold y; nlinarith
  have eu : e ≤ 1 := by omega
  have el : -1 ≤ e := by omega
  have ux : 1 ≤ u*x^2 := by
    have : 0 < u*x^2 := by positivity
    omega
  have small : 16*u < x^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
    have yb : 16*x^2 < y^2 := by nlinarith
    linarith only [eq,eu,ux,mul_lt_mul_of_pos_left yb up]
  have ap : 0 < a := by unfold a; omega
  obtain ⟨ts,td⟩ := paired_square x c h u e hcu eq
  change t^2 = 2*x^2*a+e at ts
  change x*y-t = h*a at td
  have tp : 0 < t := by
    have : 0 < c := by omega
    unfold t
    positivity
  have tlo : 4*x^2 < 3*t := by
    unfold a at ts
    by_contra! hbad
    linarith only [ts,el,ux,mul_lt_mul_of_pos_right small (show 0 < x^2 by positivity),
      pow_le_pow_left₀ (by positivity : 0 ≤ 3*t) hbad 2]
  have thi : 2*t < 3*x^2 := by
    unfold a at ts
    by_contra! hbad
    linarith only [ts,eu,ux,show 0 ≤ x^4 by positivity,
      pow_le_pow_left₀ (by positivity : 0 ≤ 3*x^2) hbad 2]
  have factor : t^2-e = 2*x^2*a := by omega
  have div : 2*x^2 ∣ t^2-e := ⟨a,factor⟩
  have recov : (t^2-e)/(2*x^2) = a := by
    rw [factor, Int.mul_ediv_cancel_left _ (by positivity : 2*x^2 ≠ 0)]
  have ua : x^2-a = u := by unfold a; ring
  have rule : ∀ x t : ℤ, 0 < x → 4*x^2 < 3*t → 2*t < 3*x^2 →
      2*x^2 ∣ t^2-e →
      let a := (t^2-e) / (2*x^2)
      let u := x^2-a
      0 < u → 16*u < x^2 →
      ¬ ∃ y : ℤ, 4*x < y ∧ u*(x^2+y^2) = x^4+e ∧
        a ∣ x*y-t ∧ x*y-t ∣ u*a ∧ 3*a ≤ x*y-t ∧
        (x*y-t)^2 < 17*u*a^2 ∧ (x*y-t)^2*u < x^2*a^2 := by
    rcases he with rfl | rfl
    · exact hp
    · exact hn
  specialize rule x t hx tlo thi div
  dsimp only at rule
  rw [recov, ua] at rule
  apply rule up small
  refine ⟨y,hy,eq,?_⟩
  rw [td]
  refine ⟨dvd_mul_left _ _,⟨k,by unfold u; ring⟩,mul_le_mul_of_nonneg_right hh ap.le,?_,?_⟩
  · rw [mul_pow]
    exact mul_lt_mul_of_pos_right us (by positivity)
  · have hu : h^2*u < x^2 := by linarith only [hc2,hcu]
    linarith only [mul_lt_mul_of_pos_right hu (show 0 < a^2 by positivity)]

end OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2

