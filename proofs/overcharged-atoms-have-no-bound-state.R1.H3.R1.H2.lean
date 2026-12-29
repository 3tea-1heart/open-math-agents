import OMAReductions.R_overcharged_atoms_have_no_bound_state_R1_H3_R1

-- Step overcharged-atoms-have-no-bound-state.R1.H3.R1.H2
-- Credit: @sashaMSU
-- Source: the smoothed pair kernel and Legendre coefficients are from
-- @PythonProgrammer77, reductions/overcharged-atoms-have-no-bound-state.R1.H3.R1.lean.
-- Background: Lenzmann and Lewin, arXiv:1207.6898, Section 4.2.

/-!
We work with factorial-scaled solid Legendre polynomials in two vectors.
Simultaneous raising in both variables preserves a sum of squares. Its
trace identity can be checked formally, without spherical integration.
The radial coefficients are positive by a separate two-dimensional
quadratic form argument. The generating function sums their products.
-/


namespace AtomCore
open Finset

/-- Two sets of three formal coordinates and their partial derivatives.
Only the product rule and values on generators will be needed. -/
structure Ops (R : Type) [CommRing R] where
  x : Fin 3 → R
  y : Fin 3 → R
  dx : Fin 3 → R →+ R
  dy : Fin 3 → R →+ R
  dxmul : ∀ i p q, dx i (p*q) = dx i p * q + p * dx i q
  dymul : ∀ i p q, dy i (p*q) = dy i p * q + p * dy i q
  dx1 : ∀ i, dx i 1 = 0
  dy1 : ∀ i, dy i 1 = 0
  dxx : ∀ i j, dx i (x j) = if i = j then 1 else 0
  dyy : ∀ i j, dy i (y j) = if i = j then 1 else 0
  dxy : ∀ i j, dx i (y j) = 0
  dyx : ∀ i j, dy i (x j) = 0

/-- The solid Legendre kernel with the factorial absorbed. The second
entry stores n² times the preceding kernel, including at the base case. -/
def legPair {R : Type} [CommRing R] (u v : R) : ℕ → R × R
  | 0 => (1, 0)
  | n+1 =>
    let z := legPair u v n
    ((2*n+1)*u*z.1 - v*z.2, ((n:R)+1)*((n:R)+1)*z.1)

namespace Ops
variable {R : Type} [CommRing R] (o : Ops R)
def U := ∑ i, o.x i * o.y i
def X := ∑ i, o.x i * o.x i
def Y := ∑ i, o.y i * o.y i
def V := o.X * o.Y

def dir (z : Fin 3 → R) (d : Fin 3 → R →+ R) (p : R) := ∑ i, z i * d i p
def tr (p : R) := ∑ i, o.dx i (o.dy i p)

lemma natder (d : R →+ R) (h : d 1 = 0) (n : ℕ) : d (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, h, ih, add_zero]

lemma dxU (i) : o.dx i o.U = o.y i := by
  simp [U, map_sum, o.dxmul, o.dxx, o.dxy, ite_mul]
lemma dyU (i) : o.dy i o.U = o.x i := by
  simp [U, map_sum, o.dymul, o.dyy, o.dyx, mul_ite]
lemma dxV (i) : o.dx i o.V = 2 * o.x i * o.Y := by
  simp [V, o.dxmul, X, Y, map_sum, o.dxx, o.dxy, ite_mul, mul_ite,
    Finset.sum_add_distrib, two_mul]
lemma dyV (i) : o.dy i o.V = 2 * o.y i * o.X := by
  simp [V, o.dymul, X, Y, map_sum, o.dyx, o.dyy, ite_mul, mul_ite,
    Finset.sum_add_distrib, two_mul]
  ring

def step (n : ℕ) (p q : R) := (2*(n:R)+1)*o.U*p - o.V*q

lemma dxstep (n : ℕ) (p q : R) (i) :
    o.dx i (o.step n p q) = (2*(n:R)+1) * (o.y i * p + o.U * o.dx i p) -
      (2 * o.x i * o.Y * q + o.V * o.dx i q) := by
  have two : o.dx i 2 = 0 := by simpa using natder _ (o.dx1 i) 2
  simp only [step, map_sub, map_add, o.dxmul, o.dx1, two, natder _ (o.dx1 i),
    o.dxU, o.dxV]
  ring

lemma dystep (n : ℕ) (p q : R) (i) :
    o.dy i (o.step n p q) = (2*(n:R)+1) * (o.x i * p + o.U * o.dy i p) -
      (2 * o.y i * o.X * q + o.V * o.dy i q) := by
  have two : o.dy i 2 = 0 := by simpa using natder _ (o.dy1 i) 2
  simp only [step, map_sub, map_add, o.dymul, o.dy1, two, natder _ (o.dy1 i),
    o.dyU, o.dyV]
  ring

lemma xxstep (n : ℕ) (p q : R) :
    dir o.x o.dx (o.step n p q) =
      (2*(n:R)+1)*(o.U*p + o.U * dir o.x o.dx p) -
      (2*o.X*o.Y*q + o.V * dir o.x o.dx q) := by
  have h (i : Fin 3) : o.x i * o.dx i (o.step n p q) =
      (2*(n:R)+1) * ((o.x i * o.y i) * p + o.U * (o.x i * o.dx i p)) -
      (2 * (o.x i * o.x i) * o.Y * q + o.V * (o.x i * o.dx i q)) := by
    rw [o.dxstep]
    ring
  simp only [dir, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rfl

lemma yystep (n : ℕ) (p q : R) :
    dir o.y o.dy (o.step n p q) =
      (2*(n:R)+1)*(o.U*p + o.U * dir o.y o.dy p) -
      (2*o.Y*o.X*q + o.V * dir o.y o.dy q) := by
  have h (i : Fin 3) : o.y i * o.dy i (o.step n p q) =
      (2*(n:R)+1) * ((o.y i * o.x i) * p + o.U * (o.y i * o.dy i p)) -
      (2 * (o.y i * o.y i) * o.X * q + o.V * (o.y i * o.dy i q)) := by
    rw [o.dystep]
    ring
  simp only [dir, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, show ∀ i, o.y i * o.x i = o.x i * o.y i from fun i => mul_comm _ _]
  rfl

lemma yxstep (n : ℕ) (p q : R) :
    dir o.y o.dx (o.step n p q) =
      (2*(n:R)+1)*(o.Y*p + o.U * dir o.y o.dx p) -
      (2*o.U*o.Y*q + o.V * dir o.y o.dx q) := by
  have h (i : Fin 3) : o.y i * o.dx i (o.step n p q) =
      (2*(n:R)+1) * ((o.y i * o.y i) * p + o.U * (o.y i * o.dx i p)) -
      (2 * (o.y i * o.x i) * o.Y * q + o.V * (o.y i * o.dx i q)) := by
    rw [o.dxstep]
    ring
  simp only [dir, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, show ∀ i, o.y i * o.x i = o.x i * o.y i from fun i => mul_comm _ _]
  rfl

lemma xystep (n : ℕ) (p q : R) :
    dir o.x o.dy (o.step n p q) =
      (2*(n:R)+1)*(o.X*p + o.U * dir o.x o.dy p) -
      (2*o.U*o.X*q + o.V * dir o.x o.dy q) := by
  have h (i : Fin 3) : o.x i * o.dy i (o.step n p q) =
      (2*(n:R)+1) * ((o.x i * o.x i) * p + o.U * (o.x i * o.dy i p)) -
      (2 * (o.x i * o.y i) * o.X * q + o.V * (o.x i * o.dy i q)) := by
    rw [o.dystep]
    ring
  simp only [dir, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rfl


lemma trstep (n : ℕ) (p q : R) :
    o.tr (o.step n p q) =
      (2*(n:R)+1)*(3*p + dir o.x o.dx p + dir o.y o.dy p + o.U * o.tr p) -
      (4*o.U*q + 2*o.X * dir o.y o.dx q + 2*o.Y * dir o.x o.dy q + o.V * o.tr q) := by
  have h (i : Fin 3) : o.dx i (o.dy i (o.step n p q)) =
      (2*(n:R)+1) * (p + o.x i * o.dx i p + o.y i * o.dy i p + o.U * o.dx i (o.dy i p)) -
      (4 * (o.x i * o.y i) * q + 2 * o.X * (o.y i * o.dx i q) +
        2 * o.Y * (o.x i * o.dy i q) + o.V * o.dx i (o.dy i q)) := by
    have two : o.dx i 2 = 0 := by simpa using natder _ (o.dx1 i) 2
    have hx : o.dx i o.X = 2 * o.x i := by
      simp [o.dxmul, X, map_sum, o.dxx, ite_mul, mul_ite, Finset.sum_add_distrib, two_mul]
    rw [o.dystep]
    simp only [map_sub, map_add, o.dxmul, o.dx1, two, natder _ (o.dx1 i),
      o.dxU, o.dxV, o.dxx, o.dxy, if_true, hx]
    ring
  have h3 : ∑ _i : Fin 3, p = 3 * p := by simp [nsmul_eq_mul]
  simp only [tr, h, h3, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rfl

structure Good (n : ℕ) (p q : R) : Prop where
  ex : dir o.x o.dx p = n*p
  ey : dir o.y o.dy p = n*p
  lx : dir o.y o.dx p = o.Y*q
  ly : dir o.x o.dy p = o.X*q
  lap : o.tr p = (2*(n:R)+1)*q
  fx : dir o.x o.dx q = (n-1 : R)*q
  fy : dir o.y o.dy q = (n-1 : R)*q
  mx : o.X * dir o.y o.dx q = (2*(n:R)-1)*o.U*q - (n:R)*n*p
  my : o.Y * dir o.x o.dy q = (2*(n:R)-1)*o.U*q - (n:R)*n*p
  mlap : o.V * o.tr q = (2*(n:R)-1)*((2*(n:R)-1)*o.U*q - (n:R)*n*p)

lemma shift (n : ℕ) (p q : R) (h : o.Good n p q) :
    o.Good (n+1) (o.step n p q) (((n:R)+1)*((n:R)+1)*p) := by
  let c := ((n:R)+1)*((n:R)+1)
  have hc (i) : o.dx i c = 0 := by
    simp [c, o.dxmul, o.dx1, natder _ (o.dx1 i)]
  have kc (i) : o.dy i c = 0 := by
    simp [c, o.dymul, o.dy1, natder _ (o.dy1 i)]
  have cx (z : Fin 3 → R) : dir z o.dx (c*p) = c * dir z o.dx p := by
    simp only [dir, o.dxmul, hc, zero_mul, zero_add, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have cy (z : Fin 3 → R) : dir z o.dy (c*p) = c * dir z o.dy p := by
    simp only [dir, o.dymul, kc, zero_mul, zero_add, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have ct : o.tr (c*p) = c * o.tr p := by
    simp only [tr, o.dymul, kc, zero_mul, zero_add, o.dxmul, hc, mul_sum]
  change o.Good (n+1) _ (c*p)
  constructor
  · rw [o.xxstep, h.ex, h.fx, Nat.cast_succ]
    unfold step V
    ring
  · rw [o.yystep, h.ey, h.fy, Nat.cast_succ]
    unfold step V
    ring
  · rw [o.yxstep, h.lx]
    dsimp [c, V]
    linear_combination -o.Y * h.mx
  · rw [o.xystep, h.ly]
    dsimp [c, V]
    linear_combination -o.X * h.my
  · rw [o.trstep, h.ex, h.ey, h.lap, Nat.cast_succ]
    dsimp [c]
    linear_combination -2 * h.mx - 2 * h.my - h.mlap
  · rw [cx, h.ex, Nat.cast_succ]
    ring
  · rw [cy, h.ey, Nat.cast_succ]
    ring
  · rw [cx, h.lx, Nat.cast_succ]
    dsimp [step, V, c]
    ring
  · rw [cy, h.ly, Nat.cast_succ]
    dsimp [step, V, c]
    ring
  · rw [ct, h.lap, Nat.cast_succ]
    dsimp [step, c]
    ring

lemma all_good (n : ℕ) :
    o.Good n (legPair o.U o.V n).1 (legPair o.U o.V n).2 := by
  induction n with
  | zero => constructor <;> simp [legPair, tr, dir, o.dx1, o.dy1]
  | succ n ih => exact o.shift n _ _ ih

/-- Simultaneous raising in both variables, one coordinate at a time. -/
def up (n : ℕ) (i : Fin 3) (p : R) : R :=
  let c := 2*(n:R)+1
  c*c*(o.x i*o.y i)*p - c*o.X*(o.y i*o.dx i p) -
    c*o.Y*(o.x i*o.dy i p) + o.V*o.dx i (o.dy i p)

lemma raised (n : ℕ) (p q : R) (h : o.Good n p q) :
    (∑ i, o.up n i p) = (2*(n:R)+1)*o.step n p q := by
  let c := 2*(n:R)+1
  have e : (∑ i, o.up n i p) = c*c*o.U*p - c*o.X*dir o.y o.dx p -
      c*o.Y*dir o.x o.dy p + o.V*o.tr p := by
    simp only [up, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    rfl
  rw [e, h.lx, h.ly, h.lap]
  dsimp [step, V, c]
  ring

lemma up_add (n : ℕ) (i : Fin 3) (p q : R) :
    o.up n i (p+q) = o.up n i p + o.up n i q := by
  simp only [up, map_add]
  ring

lemma up_scale (n : ℕ) (i : Fin 3) (m : ℕ) (p : R) :
    o.up n i (m*p) = m * o.up n i p := by
  simp only [up, o.dxmul, o.dymul, natder _ (o.dx1 i), natder _ (o.dy1 i), zero_mul,
    zero_add]
  ring
end Ops

/-- A positive sum of separated products, with positive integer
denominators cleared. Both substitutions use the same polynomial. -/
inductive Gram {A R : Type} [CommRing A] [CommRing R] (l r : A →+* R) : R → Prop
  | sq (a : A) : Gram l r (l a * r a)
  | add {p q : R} : Gram l r p → Gram l r q → Gram l r (p + q)
  | div (m : ℕ) (hm : 0 < m) (p : R) : Gram l r ((m:R)*p) → Gram l r p

structure Bridge {A R : Type} [CommRing A] [CommRing R] (o : Ops R)
    (l r : A →+* R) where
  z : Fin 3 → A
  d : Fin 3 → A → A
  lx : ∀ i, l (z i) = o.x i
  ry : ∀ i, r (z i) = o.y i
  dxl : ∀ i a, o.dx i (l a) = l (d i a)
  dyr : ∀ i a, o.dy i (r a) = r (d i a)
  dxr : ∀ i a, o.dx i (r a) = 0
  dyl : ∀ i a, o.dy i (l a) = 0

namespace Bridge
variable {A R : Type} [CommRing A] [CommRing R] {o : Ops R} {l r : A →+* R}
  (b : Bridge o l r)

include b in
lemma up_sq (n : ℕ) (i : Fin 3) (a : A) : Gram l r (o.up n i (l a * r a)) := by
  let g := (2*(n:A)+1)*b.z i*a - (∑ j, b.z j*b.z j)*b.d i a
  have lg : l g = (2*(n:R)+1)*o.x i*l a - o.X*l (b.d i a) := by
    simp [g, Ops.X, b.lx, map_ofNat]
  have rg : r g = (2*(n:R)+1)*o.y i*r a - o.Y*r (b.d i a) := by
    simp [g, Ops.Y, b.ry, map_ofNat]
  have eq : o.up n i (l a * r a) = l g * r g := by
    rw [lg, rg]
    simp only [Ops.up, o.dymul, b.dyl, zero_mul, zero_add, b.dyr,
      o.dxmul, b.dxl, b.dxr, mul_zero, add_zero, Ops.V]
    ring
  rw [eq]
  exact Gram.sq g

include b in
lemma preserve (n : ℕ) (i : Fin 3) {p : R} (h : Gram l r p) :
    Gram l r (o.up n i p) := by
  induction h with
  | sq a => exact b.up_sq n i a
  | add _ _ hp hq => rw [o.up_add]; exact Gram.add hp hq
  | div m hm p _ ih =>
    rw [o.up_scale] at ih
    exact Gram.div m hm _ ih

include b in
lemma gram (n : ℕ) : Gram l r (legPair o.U o.V n).1 := by
  induction n with
  | zero => simpa [legPair] using (Gram.sq (l := l) (r := r) 1)
  | succ n ih =>
    let p := (legPair o.U o.V n).1
    have s : ∀ t : Finset (Fin 3), Gram l r (∑ i ∈ t, o.up n i p) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using (Gram.sq (l := l) (r := r) 0)
      | @insert i t hi ht =>
        rw [sum_insert hi]
        exact Gram.add (b.preserve n i ih) ht
    apply Gram.div (2*n+1) (Nat.succ_pos _)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    exact (o.raised n _ _ (o.all_good n)) ▸ s univ
end Bridge
end AtomCore


namespace AtomCore

/-- Ordinary Legendre polynomials obtained by removing the factorial. -/
noncomputable def leg (x : ℝ) (n : ℕ) := (legPair x 1 n).1 / (n.factorial : ℝ)

lemma leg0 (x : ℝ) : leg x 0 = 1 := by
  simp [leg, legPair]

lemma leg1 (x : ℝ) : leg x 1 = x := by
  simp [leg, legPair]

lemma leg_rec (x : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * leg x (n+2) = (2*n+3) * x * leg x (n+1) - (n+1) * leg x n := by
  have pair : (legPair x 1 (n+2)).1 =
      (2*(((n+1 : ℕ) : ℝ))+1)*x*(legPair x 1 (n+1)).1 -
        1 * (((n : ℝ)+1)*((n : ℝ)+1)*(legPair x 1 n).1) := rfl
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold leg
  rw [pair, Nat.factorial_succ (n+1), Nat.factorial_succ n]
  simp only [Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

private lemma leg_step (x : ℝ) (n : ℕ) :
    (leg x (n+2) - x * leg x (n+1)) ^ 2 ≤ (leg x n - x * leg x (n+1)) ^ 2 := by
  have h : ((n : ℝ) + 2) * (leg x (n+2) - x * leg x (n+1)) =
      -((n : ℝ) + 1) * (leg x n - x * leg x (n+1)) := by
    linarith only [leg_rec x n]
  apply le_of_mul_le_mul_left _ (show 0 < ((n : ℝ) + 2) ^ 2 by positivity)
  rw [← mul_pow, h, mul_pow, neg_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (sq_nonneg _)

/-- The two equivalent expressions for the energy switch the roles of the
two adjacent polynomials, so that one square decreases at every step. -/
private lemma leg_energy (x : ℝ) (n : ℕ) :
    (leg x (n+1) - x * leg x n) ^ 2 + (1 - x ^ 2) * leg x n ^ 2 ≤ 1 - x ^ 2 := by
  induction n with
  | zero => simp [leg0, leg1]
  | succ n ih =>
    calc
      _ ≤ (leg x n - x * leg x (n+1)) ^ 2 + (1 - x ^ 2) * leg x (n+1) ^ 2 :=
        add_le_add (leg_step x n) le_rfl
      _ = (leg x (n+1) - x * leg x n) ^ 2 + (1 - x ^ 2) * leg x n ^ 2 := by ring
      _ ≤ _ := ih

private lemma leg_unit {x : ℝ} (hx : x ^ 2 = 1) (n : ℕ) : leg x n = x ^ n := by
  induction n with
  | zero => rw [leg0, pow_zero]
  | succ n ih =>
    have h := leg_energy x n
    rw [hx, sub_self, zero_mul, add_zero] at h
    have ht := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    rw [ht, ih, pow_succ, mul_comm]

lemma leg_one (n : ℕ) : leg 1 n = 1 := by
  rw [leg_unit (one_pow 2), one_pow]

lemma leg_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |leg x n| ≤ 1 := by
  have hx2 : x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hx
  rcases hx2.eq_or_lt with he | hl
  · rw [leg_unit he, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hx
  · rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    rw [mul_one]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (leg_energy x n)

end AtomCore

namespace AtomCore
open Finset

section
variable {A R : Type} [CommRing A] [CommRing R] {l r : A →+* R}
  {ι : Type} [Fintype ι]

lemma Gram.positive {p : R} (h : Gram l r p) (e : ι → ι → R →+* ℝ)
    (f : ι → A → ℝ) (el : ∀ i j a, e i j (l a) = f i a)
    (er : ∀ i j a, e i j (r a) = f j a) (K : ι → ι → ℝ)
    (hK : ∀ w : ι → ℝ, 0 ≤ ∑ i, ∑ j, w i * w j * K i j) :
    0 ≤ ∑ i, ∑ j, e i j p * K i j := by
  induction h with
  | sq a =>
    simp only [map_mul, el, er]
    exact hK (fun i => f i a)
  | add _ _ hp hq =>
    simp only [map_add, add_mul, sum_add_distrib]
    exact add_nonneg hp hq
  | div m hm p _ ih =>
    have pos : (0:ℝ) < m := by exact_mod_cast hm
    simp only [map_mul, map_natCast, mul_assoc, ← mul_sum] at ih
    exact nonneg_of_mul_nonneg_right ih pos

lemma eval_legPair (u v : R) (e : R →+* ℝ) (n : ℕ) :
    (e (legPair u v n).1, e (legPair u v n).2) = legPair (e u) (e v) n := by
  induction n with
  | zero => simp [legPair]
  | succ n ih =>
    simp only [legPair, ← ih, map_sub, map_mul, map_add, map_one, map_natCast, map_ofNat]

lemma combine {o : Ops R} (b : Bridge o l r) (e : ι → ι → R →+* ℝ)
    (f : ι → A → ℝ) (el : ∀ i j a, e i j (l a) = f i a)
    (er : ∀ i j a, e i j (r a) = f j a)
    (x : ι → Fin 3 → ℝ) (hx : ∀ i, ∑ k, x i k * x i k = 1)
    (hf : ∀ i k, f i (b.z k) = x i k)
    (n : ℕ) (K : ι → ι → ℝ)
    (hK : ∀ w : ι → ℝ, 0 ≤ ∑ i, ∑ j, w i * w j * K i j) :
    0 ≤ ∑ i, ∑ j, leg (∑ k, x i k * x j k) n * K i j := by
  have t := (b.gram n).positive e f el er K hK
  have ev (i j) : e i j (legPair o.U o.V n).1 =
      (legPair (∑ k, x i k * x j k) 1 n).1 := by
    have X (k) : e i j (o.x k) = x i k := by rw [← b.lx, el, hf]
    have Y (k) : e i j (o.y k) = x j k := by rw [← b.ry, er, hf]
    have h := congrArg Prod.fst (eval_legPair o.U o.V (e i j) n)
    simpa only [Ops.U, Ops.V, Ops.X, Ops.Y, map_sum, map_mul, X, Y, hx, one_mul] using h
  simp only [ev] at t
  simp only [leg, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_nonneg t (inv_nonneg.mpr (Nat.cast_nonneg _))
end
end AtomCore

namespace AtomCore
open Finset MvPolynomial
noncomputable section

private abbrev Tri := MvPolynomial (Fin 3) ℝ
private abbrev Six := MvPolynomial (Fin 3 ⊕ Fin 3) ℝ

private def deriv6 (k : Fin 3 ⊕ Fin 3) : Six →+ Six :=
  (pderiv k : Derivation ℝ Six Six).toLinearMap.toAddMonoidHom

private def coord : Ops Six where
  x i := X (Sum.inl i)
  y i := X (Sum.inr i)
  dx i := deriv6 (Sum.inl i)
  dy i := deriv6 (Sum.inr i)
  dxmul _ _ _ := pderiv_mul
  dymul _ _ _ := pderiv_mul
  dx1 _ := pderiv_one
  dy1 _ := pderiv_one
  dxx i j := by
    change pderiv (Sum.inl i : Fin 3 ⊕ Fin 3) (X (Sum.inl j) : Six) = _
    by_cases h : i = j
    · subst j; rw [if_pos rfl, pderiv_X_self]
    · rw [if_neg h, pderiv_X_of_ne (by simp [Ne.symm h])]
  dyy i j := by
    change pderiv (Sum.inr i : Fin 3 ⊕ Fin 3) (X (Sum.inr j) : Six) = _
    by_cases h : i = j
    · subst j; rw [if_pos rfl, pderiv_X_self]
    · rw [if_neg h, pderiv_X_of_ne (by simp [Ne.symm h])]
  dxy _ _ := pderiv_X_of_ne (by simp)
  dyx _ _ := pderiv_X_of_ne (by simp)

private def left3 : Tri →+* Six := (rename Sum.inl).toRingHom
private def right3 : Tri →+* Six := (rename Sum.inr).toRingHom

private def copy3 : Bridge coord left3 right3 where
  z := X
  d i a := pderiv i a
  lx i := rename_X _ _
  ry i := rename_X _ _
  dxl i a := pderiv_rename (f := (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3))
    (fun _ _ h => Sum.inl.inj h) i a
  dyr i a := pderiv_rename (f := (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3))
    (fun _ _ h => Sum.inr.inj h) i a
  dxr i a := by
    change pderiv (Sum.inl i : Fin 3 ⊕ Fin 3) (rename Sum.inr a) = 0
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨j, _, hj⟩ := mem_vars_rename _ _ h
    cases hj
  dyl i a := by
    change pderiv (Sum.inr i : Fin 3 ⊕ Fin 3) (rename Sum.inl a) = 0
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨j, _, hj⟩ := mem_vars_rename _ _ h
    cases hj

theorem angular {ι : Type} [Fintype ι] (x : ι → Fin 3 → ℝ)
    (hx : ∀ i, ∑ k, x i k * x i k = 1)
    (n : ℕ) (K : ι → ι → ℝ)
    (hK : ∀ w : ι → ℝ, 0 ≤ ∑ i, ∑ j, w i * w j * K i j) :
    0 ≤ ∑ i, ∑ j, leg (∑ k, x i k * x j k) n * K i j := by
  refine combine copy3 (fun i j => eval (Sum.elim (x i) (x j)))
    (fun i a => eval (x i) a) ?_ ?_ x hx ?_ n K hK
  · intro i j a
    exact eval_rename Sum.inl (Sum.elim (x i) (x j)) a
  · intro i j a
    exact eval_rename Sum.inr (Sum.elim (x i) (x j)) a
  · intro i k
    change eval (x i) (X k) = x i k
    simp

end
end AtomCore


namespace AtomCore
open Finset

/-- Pair opposite powers in the difference of two odd powers. -/
private theorem radial_powers (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 * (n : ℝ) + 1) * (a ^ n * b ^ n) * (b - a) ≤
      (b ^ n) ^ 2 * b - (a ^ n) ^ 2 * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ a n, pow_succ b n]
    have h := mul_le_mul_of_nonneg_right ih (mul_nonneg ha (ha.trans hab))
    linarith only [h, mul_nonneg (sq_nonneg (b ^ n * b - a ^ n * a)) (sub_nonneg.mpr hab)]

private noncomputable def radA (n : ℕ) (t : ℝ) :=
  (2 * (n : ℝ) + 1) * (n + 1) * (t ^ n) ^ 2

private noncomputable def radB (n : ℕ) (t : ℝ) :=
  2 * (n : ℝ) * (n + 1) * (t ^ n) ^ 2 * t

private noncomputable def radC (n : ℕ) (t : ℝ) :=
  (2 * (n : ℝ) + 1) * n * (t ^ n) ^ 2 * t ^ 2

private noncomputable def radForm (n : ℕ) (t x y z u : ℝ) :=
  radA n t * x * z - radB n t * (x * u + y * z) + radC n t * y * u

/-- The determinant of the increment is a difference of squares. -/
private theorem radial_det (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ (radA n b - radA n a) * (radC n b - radC n a) -
      (radB n b - radB n a) ^ 2 := by
  have hb := ha.trans hab
  have hl : 0 ≤ (2 * (n : ℝ) + 1) * (a ^ n * b ^ n) * (b - a) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hab)
  have he := radial_powers n ha hab
  have hp := sub_nonneg.mpr ((sq_le_sq₀ hl (hl.trans he)).mpr he)
  refine (mul_nonneg (show 0 ≤ (n : ℝ) * (n + 1) by positivity) hp).trans (le_of_eq ?_)
  unfold radA radB radC
  ring

private theorem radial_mono {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (x y : ℝ) :
    radForm n a x y x y ≤ radForm n b x y x y := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  have hA : 0 < radA n b - radA n a := by
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact pow_lt_pow_left₀ (pow_lt_pow_left₀ h ha hn.ne') (pow_nonneg ha _) (by decide)
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_right ?_ hA
  calc
    _ = ((radA n b - radA n a) * x - (radB n b - radB n a) * y) ^ 2 +
        ((radA n b - radA n a) * (radC n b - radC n a) -
        (radB n b - radB n a) ^ 2) * y ^ 2 := by unfold radForm; ring
    _ ≥ 0 := add_nonneg (sq_nonneg _) (mul_nonneg (radial_det n ha h.le) (sq_nonneg _))

private theorem radial_sum {ι : Type} (s : Finset ι) (x y : ι → ℝ) (n : ℕ) (t : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, radForm n t (x i) (y i) (x j) (y j)) =
      radForm n t (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  simp only [radForm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]

/-- Removing the least radius subtracts a positive semidefinite increment
from the full matrix. The row and column of this radius then vanish. -/
private theorem radial_min {ι : Type} (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (F : ℝ → ι → ι → ℝ)
    (mono : ∀ (s : Finset ι) (a b : ℝ), 0 ≤ a → a ≤ b →
      (∑ i ∈ s, ∑ j ∈ s, F a i j) ≤ ∑ i ∈ s, ∑ j ∈ s, F b i j)
    (s : Finset ι) (a : ℝ) (ha : 0 ≤ a) (lo : ∀ i ∈ s, a ≤ r i) :
    (∑ i ∈ s, ∑ j ∈ s, F a i j) ≤ ∑ i ∈ s, ∑ j ∈ s, F (min (r i) (r j)) i j := by
  classical
  induction s using Finset.induction_on_min_value r generalizing a with
  | empty => simp
  | insert x s hx hmin ih =>
    refine (mono _ a (r x) ha (lo x (mem_insert_self _ _))).trans ?_
    have hrow :
        (∑ j ∈ insert x s, F (min (r x) (r j)) x j) = ∑ j ∈ insert x s, F (r x) x j := by
      refine sum_congr rfl fun j hj => ?_
      rw [min_eq_left]
      rcases mem_insert.mp hj with rfl | h
      · exact le_rfl
      · exact hmin j h
    have hcol : (∑ i ∈ s, F (min (r i) (r x)) i x) = ∑ i ∈ s, F (r x) i x :=
      sum_congr rfl fun i hi => by rw [min_eq_right (hmin i hi)]
    conv_rhs => rw [sum_insert hx, hrow]
    rw [sum_insert hx]
    refine add_le_add le_rfl ?_
    simp only [sum_insert hx, sum_add_distrib, hcol]
    exact add_le_add le_rfl (ih (r x) (hr x) hmin)

private theorem radial_eval_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (w z : ℝ) :
    radForm n a (a * (w / a ^ (n + 1))) (w / a ^ (n + 1))
      (b * (z / b ^ (n + 1))) (z / b ^ (n + 1)) =
      w * z * ((a / b) ^ n * ((n : ℝ) + 1 - n * (a / b))) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [radForm, radA, radB, radC, zero_pow hn.ne']
  have hb : 0 < b := h.trans_le hab
  unfold radForm radA radB radC
  rw [pow_succ a n, pow_succ b n, div_pow]
  field_simp
  ring

private theorem radial_eval {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (w z : ℝ) :
    radForm n (min a b) (a * (w / a ^ (n + 1))) (w / a ^ (n + 1))
      (b * (z / b ^ (n + 1))) (z / b ^ (n + 1)) =
      w * z * ((min a b / max a b) ^ n * ((n : ℝ) + 1 - n * (min a b / max a b))) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact radial_eval_le hn ha h w z
  · rw [min_eq_right h, max_eq_left h, mul_comm w z, ← radial_eval_le hn hb h z w]
    unfold radForm
    ring

theorem radial {ι : Type} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (n : ℕ) (hn : 0 < n) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * ((min (r i) (r j) / max (r i) (r j)) ^ n *
      ((n : ℝ) + 1 - n * (min (r i) (r j) / max (r i) (r j)))) := by
  let y (i : ι) := w i / r i ^ (n + 1)
  let x (i : ι) := r i * y i
  let F (t : ℝ) (i j : ι) := radForm n t (x i) (y i) (x j) (y j)
  have mono (s : Finset ι) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      (∑ i ∈ s, ∑ j ∈ s, F a i j) ≤ ∑ i ∈ s, ∑ j ∈ s, F b i j := by
    unfold F
    rw [radial_sum, radial_sum]
    exact radial_mono hn ha hab _ _
  have hz (i j : ι) : F 0 i j = 0 := by
    simp [F, radForm, radA, radB, radC, zero_pow hn.ne']
  have eval (i j : ι) :
      F (min (r i) (r j)) i j = w i * w j * ((min (r i) (r j) / max (r i) (r j)) ^ n *
        ((n : ℝ) + 1 - n * (min (r i) (r j) / max (r i) (r j)))) :=
    radial_eval hn (hr i) (hr j) (w i) (w j)
  simpa only [hz, sum_const_zero, eval] using
    radial_min r hr F mono univ 0 le_rfl (fun i _ => hr i)

end AtomCore


namespace AtomCore

private noncomputable def legTerm (P : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ := y ^ n * P n

private noncomputable def legSlope (P : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (n : ℝ) * y ^ (n - 1) * P n

private noncomputable def legF (P : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n, legTerm P n y

private noncomputable def legD (P : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n, legSlope P n y

-- On every interval strictly inside the unit disk, the slope series has a
-- summable majorant independent of the evaluation point.
private theorem leg_sums (P : ℕ → ℝ) (bd : ∀ n, |P n| ≤ 1) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) {y : ℝ} (hy : y ∈ Set.Ioo (-r) r) :
    HasSum (fun n => legTerm P n y) (legF P y) ∧
    HasSum (fun n => legSlope P n y) (legD P y) ∧
    HasDerivAt (legF P) (legD P y) y := by
  have hm : Summable (fun n : ℕ => (n : ℝ) * r ^ (n - 1)) := by
    have hrn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel, Nat.choose_one_right] using
      summable_choose_mul_geometric_of_norm_lt_one 1 hrn
  have hbound : ∀ n z, z ∈ Set.Ioo (-r) r →
      ‖legSlope P n z‖ ≤ (n : ℝ) * r ^ (n - 1) := by
    intro n z hz
    rw [legSlope, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc
      _ ≤ ((n : ℝ) * |z| ^ (n - 1)) * 1 :=
        mul_le_mul_of_nonneg_left (bd n)
          (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (abs_nonneg z) _))
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg z) (abs_lt.mpr hz).le _) (Nat.cast_nonneg n)
  have hsum : Summable (fun n => legTerm P n y) := by
    refine (summable_geometric_of_lt_one hr.le hr1).of_norm_bounded ?_
    intro n
    rw [legTerm, Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      _ ≤ |y| ^ n * 1 := mul_le_mul_of_nonneg_left (bd n) (pow_nonneg (abs_nonneg y) _)
      _ ≤ _ := by
        rw [mul_one]
        exact pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le _
  have hdsum : Summable (fun n => legSlope P n y) :=
    hm.of_norm_bounded fun n => hbound n y hy
  refine ⟨hsum.hasSum, hdsum.hasSum, ?_⟩
  exact hasDerivAt_tsum_of_isPreconnected (g := legTerm P) (g' := legSlope P)
    hm isOpen_Ioo isPreconnected_Ioo
    (fun n z _ => (hasDerivAt_pow n z).mul_const (P n)) hbound hy hsum hy

private theorem leg_weight (P : ℕ → ℝ) {y d : ℝ}
    (hd : HasSum (fun n => legSlope P n y) d) :
    HasSum (fun n : ℕ => y ^ n * (n : ℝ) * P n) (y * d) := by
  refine (hd.mul_left y).congr_fun ?_
  intro n
  cases n with
  | zero => simp [legSlope]
  | succ n =>
    simp only [legSlope, Nat.add_sub_cancel, pow_succ]
    ring

-- The three-term recurrence gives the differential equation for the sum.
-- Both shifts below drop a term equal to zero.
private theorem leg_ode (P : ℕ → ℝ) (x : ℝ) (p0 : P 0 = 1) (p1 : P 1 = x)
    (pr : ∀ n : ℕ, ((n : ℝ) + 2) * P (n+2) =
      (2*n+3)*x*P (n+1) - (n+1)*P n) {y f d : ℝ}
    (hf : HasSum (fun n => legTerm P n y) f)
    (hd : HasSum (fun n => legSlope P n y) d) :
    (1 - 2*x*y + y^2) * d = (x-y) * f := by
  have hn := leg_weight P hd
  have hd' : HasSum (fun n => legSlope P (n+1) y) d := by
    simpa [legSlope] using (hasSum_nat_add_iff' 1).mpr hd
  let W := fun n : ℕ => x * (2 * (y ^ n * (n : ℝ) * P n) + legTerm P n y) -
    legSlope P (n+1) y
  have hw : HasSum W (x * (2 * (y*d) + f) - d) :=
    (((hn.mul_left 2).add hf).mul_left x).sub hd'
  have hw' : HasSum W (y * (y*d + f)) := by
    have h0 : W 0 = 0 := by simp [W, legTerm, legSlope, p0, p1]
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero]
    refine ((hn.add hf).mul_left y).congr_fun ?_
    intro n
    have step : ((n : ℝ) + 1 + 1) * P (n+1+1) =
        (2*n+3)*x*P (n+1) - (n+1)*P n := by
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      exact pr n
    simp only [W, legTerm, legSlope, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [mul_right_comm ((n : ℝ) + 1 + 1) (y ^ n * y) (P (n+1+1)), step]
    ring
  linarith only [hw.unique hw']

private theorem leg_pos {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| < 1) :
    0 < 1 - 2*x*y + y^2 := by
  have hxy : x*y ≤ |y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg y)
  linarith only [hxy, sq_pos_of_pos (sub_pos.mpr hy), sq_abs y]

private theorem leg_product_zero {x y s f d : ℝ} (hs : 0 < s)
    (hsq : s^2 = 1 - 2*x*y + y^2)
    (ho : (1 - 2*x*y + y^2) * d = (x-y) * f) :
    d * s + f * (2 * (y-x) / (2*s)) = 0 := by
  rw [← hsq] at ho
  field_simp [hs.ne']
  linarith only [ho]

-- The differential equation implies that the sum times the positive square
-- root is constant. Its value at zero is fixed by the constant coefficient.
private theorem leg_product (P : ℕ → ℝ) (x : ℝ) (hx : |x| ≤ 1)
    (p0 : P 0 = 1) (p1 : P 1 = x)
    (pr : ∀ n : ℕ, ((n : ℝ) + 2) * P (n+2) =
      (2*n+3)*x*P (n+1) - (n+1)*P n) (bd : ∀ n, |P n| ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {t : ℝ} (ht : t ∈ Set.Ioo (-r) r) :
    legF P t * Real.sqrt (1 - 2*x*t + t^2) = 1 := by
  let I := fun y : ℝ => legF P y * Real.sqrt (1 - 2*x*y + y^2)
  have hc : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt I 0 y := by
    intro y hy
    obtain ⟨hf, hd, hF⟩ := leg_sums P bd hr hr1 hy
    have hp := leg_pos hx ((abs_lt.mpr hy).trans hr1)
    have hq : HasDerivAt (fun z : ℝ => 1 - 2*x*z + z^2)
        (-(2*x) + ((2 : ℕ) : ℝ) * y ^ (2 - 1 : ℕ)) y :=
      ((hasDerivAt_const_mul (x := y) (2*x)).const_sub 1).add (hasDerivAt_pow 2 y)
    rw [show -(2*x) + ((2 : ℕ) : ℝ) * y ^ (2 - 1 : ℕ) = 2 * (y-x) by
      norm_num
      ring] at hq
    have h := hF.mul (hq.sqrt hp.ne')
    rw [leg_product_zero (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hp.le)
      (leg_ode P x p0 p1 pr hf hd)] at h
    exact h
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_neg_of_pos hr, hr⟩
  have eq : I t = I 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (f := I) isPreconnected_Ioo
      (fun z hz => (hc z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hc z hz).deriv) ht h0
  have hzero : HasSum (fun n => legTerm P n 0) 1 := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simpa [legTerm, p0] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have hf0 : legF P 0 = 1 := hzero.tsum_eq
  exact eq.trans (by simp [I, hf0])

private theorem leg_value {x u t s f d : ℝ} (hs : 0 < s)
    (hsq : s^2 = 1 - 2*x*t + t^2)
    (ho : (1 - 2*x*t + t^2) * d = (x-t) * f)
    (hf : f * s = 1) :
    f + (1-u) * (t*d) = (1+u)/(2*s) + (1-u)*(1-t^2)/(2*s^3) := by
  have hd : d * s ^ 3 = x - t := by
    calc
      _ = ((s ^ 2) * d) * s := by ring
      _ = x - t := by rw [hsq, ho, mul_assoc, hf, mul_one]
  rw [(eq_div_iff hs.ne').mpr hf, (eq_div_iff (pow_ne_zero 3 hs.ne')).mpr hd]
  field_simp [hs.ne']
  rw [hsq]
  ring

theorem series (P : ℕ → ℝ) (x u b : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hb : 0 < b) (hb1 : b < 1) (hx : |x| ≤ 1) (p0 : P 0 = 1) (p1 : P 1 = x)
    (pr : ∀ n : ℕ, ((n : ℝ) + 2) * P (n+2) =
      (2*n+3)*x*P (n+1) - (n+1)*P n) (bd : ∀ n, |P n| ≤ 1) :
    let t := b*u
    let s := Real.sqrt (1 - 2*x*t + t^2)
    HasSum (fun n : ℕ => t^n * ((n : ℝ)+1-n*u) * P n)
      ((1+u)/(2*s) + (1-u)*(1-t^2)/(2*s^3)) := by
  intro t s
  let r := (1+b)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have ht : t ∈ Set.Ioo (-r) r := by
    refine ⟨lt_of_lt_of_le (neg_neg_of_pos hr) (mul_nonneg hb.le hu), ?_⟩
    change b*u < r
    dsimp [r]
    linarith only [mul_le_mul_of_nonneg_left hu1 hb.le, hb1]
  obtain ⟨hf, hd, _⟩ := leg_sums P bd hr hr1 ht
  have hp := leg_pos hx ((abs_lt.mpr ht).trans hr1)
  have hval := leg_value (u := u) (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hp.le)
    (leg_ode P x p0 p1 pr hf hd) (leg_product P x hx p0 p1 pr bd hr hr1 ht)
  rw [← hval]
  refine (hf.add ((leg_weight P hd).mul_left (1-u))).congr_fun ?_
  intro n
  dsimp [legTerm]
  ring

end AtomCore

namespace AtomCore
open Finset

noncomputable def smooth (x u b : ℝ) :=
  let t := b*u
  let s := Real.sqrt (1 - 2*x*t + t^2)
  (1+u)/(2*s) + (1-u)*(1-t^2)/(2*s^3)

lemma unit_angle (x y : Fin 3 → ℝ) (hx : ∑ k, x k * x k = 1)
    (hy : ∑ k, y k * y k = 1) : |∑ k, x k * y k| ≤ 1 := by
  have p := sum_nonneg (s := (univ : Finset (Fin 3))) (fun i _ => sq_nonneg (x i - y i))
  have q := sum_nonneg (s := (univ : Finset (Fin 3))) (fun i _ => sq_nonneg (x i + y i))
  simp only [sub_sq, add_sq] at p q
  simp only [sq, mul_assoc, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hx, hy] at p q
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- All positive-degree terms have nonnegative total mass. The constant
term contributes one per ordered pair, including on the diagonal. -/
theorem lower (N : ℕ) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i)
    (x : Fin N → Fin 3 → ℝ) (hx : ∀ i, ∑ k, x i k * x i k = 1)
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (N:ℝ)^2 ≤ ∑ i, ∑ j,
      smooth (∑ k, x i k * x j k) (min (r i) (r j) / max (r i) (r j)) (a^2) := by
  let u (i j : Fin N) := min (r i) (r j) / max (r i) (r j)
  let d (i j : Fin N) := ∑ k, x i k * x j k
  let F (i j : Fin N) (n : ℕ) :=
    (a^2 * u i j)^n * ((n:ℝ)+1-n*u i j) * leg (d i j) n
  have hs (i j) : HasSum (F i j) (smooth (d i j) (u i j) (a^2)) := by
    have hu : 0 ≤ u i j :=
      div_nonneg (le_min (hr i) (hr j)) ((hr i).trans (le_max_left _ _))
    have hu1 : u i j ≤ 1 := by
      have h := (hr i).trans (le_max_left (r i) (r j))
      rcases h.eq_or_lt with h|h
      · simp [u, ← h]
      · exact (div_le_one h).mpr ((min_le_left _ _).trans (le_max_left _ _))
    have hd : |d i j| ≤ 1 := unit_angle _ _ (hx i) (hx j)
    exact series (leg (d i j)) (d i j) (u i j) (a^2) hu hu1 (sq_pos_of_pos ha)
      (by nlinarith) hd (leg0 _) (leg1 _) (leg_rec _) (leg_bound hd)
  have total : HasSum (fun n => ∑ i, ∑ j, F i j n)
      (∑ i, ∑ j, smooth (d i j) (u i j) (a^2)) :=
    hasSum_sum (f := fun i n => ∑ j, F i j n) (fun i _ =>
      hasSum_sum (f := F i) (fun j _ => hs i j))
  refine hasSum_le ?_ (hasSum_ite_eq (0 : ℕ) ((N:ℝ)^2)) total
  intro n
  by_cases hn : n = 0
  · subst n
    simp [F, leg0, sq]
  · rw [if_neg hn]
    let K (i j) := (u i j)^n * ((n:ℝ)+1-n*u i j)
    have h := angular x hx n K (radial r hr n (Nat.pos_of_ne_zero hn))
    refine le_trans (mul_nonneg (pow_nonneg (sq_nonneg a) n) h) (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp [K, F, d]
    rw [mul_pow]
    ring
end AtomCore


open OMA.S_overcharged_atoms_have_no_bound_state

namespace AtomCore

-- At the origin the choice of direction is immaterial.
private noncomputable def axisDir (x : E3) (k : Fin 3) : ℝ :=
  if ‖x‖ = 0 then (if k = 0 then 1 else 0) else x k / ‖x‖

private lemma axisDir_rad (x : E3) (k : Fin 3) :
    ‖x‖ * axisDir x k = x k := by
  by_cases h : ‖x‖ = 0
  · rw [h, zero_mul, norm_eq_zero.mp h, PiLp.zero_apply]
  · rw [axisDir, if_neg h, mul_div_cancel₀ _ h]

private lemma axisDir_unit (x : E3) :
    ∑ k, axisDir x k * axisDir x k = 1 := by
  by_cases h : ‖x‖ = 0
  · simp [axisDir, h]
  apply mul_left_cancel₀ (pow_ne_zero 2 h)
  rw [mul_one, Finset.mul_sum]
  calc
    _ = ∑ k, (x k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← axisDir_rad x k, mul_pow, sq (axisDir x k)]
    _ = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm

private lemma axisDir_dist (x y : E3) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 -
      2 * (‖x‖ * ‖y‖) * (∑ k, axisDir x k * axisDir y k) := by
  calc
    _ = ∑ k, ((x k) ^ 2 + (y k) ^ 2 -
        2 * (‖x‖ * ‖y‖) * (axisDir x k * axisDir y k)) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.sub_apply, ← axisDir_rad x k, ← axisDir_rad y k]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]

private lemma smooth_rescale (R r d X a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hd : d ^ 2 - (R - r) ^ 2 = 2 * (R * r) * (1 - X)) :
    let q := R/a - a*r
    let s := Real.sqrt (d^2 - (R-r)^2 + q^2)
    (R+r)/s + (R-r)*q*(R/a+a*r)/s^3 = 2*a*smooth X (r/R) (a^2) := by
  let t := a^2 * (r/R)
  let w := Real.sqrt (1 - 2*X*t + t^2)
  have he : d^2 - (R-r)^2 + (R/a-a*r)^2 =
      (R/a)^2 * (1 - 2*X*t + t^2) := by
    rw [hd]
    unfold t
    field_simp
    ring
  dsimp only [smooth]
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hR.le ha.le)]
  change (R+r)/(R/a*w) + (R-r)*(R/a-a*r)*(R/a+a*r)/(R/a*w)^3 =
    2*a*((1+r/R)/(2*w) + (1-r/R)*(1-t^2)/(2*w^3))
  by_cases hw : w = 0
  · simp [hw]
  unfold t
  field_simp
  ring

private lemma smooth_diag (x : E3) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    smooth (∑ k, axisDir x k * axisDir x k)
      (min ‖x‖ ‖x‖ / max ‖x‖ ‖x‖) (a^2) ≤ 1 / (1 - a^2) := by
  rw [axisDir_unit, min_self, max_self]
  have hpos : 0 < 1 - a^2 := by nlinarith
  by_cases h : ‖x‖ = 0
  · rw [h, div_zero]
    calc
      _ = 1 / (1:ℝ) := by norm_num [smooth]
      _ ≤ _ := one_div_le_one_div_of_le hpos (sub_le_self _ (sq_nonneg a))
  rw [div_self h]
  dsimp only [smooth]
  rw [show 1 - 2 * 1 * (a^2 * 1) + (a^2 * 1)^2 = (1 - a^2)^2 by ring,
      Real.sqrt_sq hpos.le]
  apply le_of_eq
  field_simp
  ring

private lemma smooth_at_pair (x y : E3) (hxy : x ≠ y) (a : ℝ) (ha : 0 < a) :
    let R := max ‖x‖ ‖y‖
    let r := min ‖x‖ ‖y‖
    let q := R/a - a*r
    let s := Real.sqrt (‖x-y‖^2 - (R-r)^2 + q^2)
    (R+r)/s + (R-r)*q*(R/a+a*r)/s^3 =
      2*a*smooth (∑ k, axisDir x k * axisDir y k) (r/R) (a^2) := by
  have hR : 0 < max ‖x‖ ‖y‖ := by
    apply lt_of_not_ge
    intro h
    obtain ⟨hx, hy⟩ := max_le_iff.mp h
    exact hxy ((norm_eq_zero.mp (le_antisymm hx (norm_nonneg x))).trans
      (norm_eq_zero.mp (le_antisymm hy (norm_nonneg y))).symm)
  apply smooth_rescale _ _ _ _ _ hR ha
  rw [axisDir_dist, max_mul_min]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]
    ring

private lemma split_symmetric_sum {N : ℕ} (K : Fin N → Fin N → ℝ)
    (hs : ∀ i j, K i j = K j i) :
    (∑ i, ∑ j, K i j) = (∑ i, K i i) +
      2 * ∑ i, ∑ j, if i < j then K i j else 0 := by
  let upper := fun i j => if i < j then K i j else 0
  have key (i j : Fin N) : K i j = (if i = j then K i i else 0) +
      upper i j + upper j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [upper, h, h.ne, not_lt.mpr h.le]
    · subst j
      simp [upper]
    · simp [upper, h, h.ne', not_lt.mpr h.le, hs i j]
  have flip : (∑ i, ∑ j, upper j i) = ∑ i, ∑ j, upper i j := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, ((if i = j then K i i else 0) + upper i j + upper j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [flip]
      unfold upper
      ring

theorem geometry : OMA.R_overcharged_atoms_have_no_bound_state_R1_H3_R1.H2 := by
  intro N x hinj a ha ha1
  let K := fun i j : Fin N =>
    smooth (∑ k, axisDir (x i) k * axisDir (x j) k)
      (min ‖x i‖ ‖x j‖ / max ‖x i‖ ‖x j‖) (a^2)
  have hs (i j : Fin N) : K i j = K j i := by
    unfold K
    rw [min_comm, max_comm]
    exact congrArg (fun z => smooth z _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hd : (∑ i, K i i) ≤ (N:ℝ) * (1 / (1 - a^2)) := by
    calc
      _ ≤ ∑ _i : Fin N, 1 / (1 - a^2) :=
        Finset.sum_le_sum fun i _ => smooth_diag (x i) a ha ha1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (N:ℝ)^2 ≤ ∑ i, ∑ j, K i j :=
    lower N (fun i => ‖x i‖) (fun i => norm_nonneg _)
      (fun i => axisDir (x i)) (fun i => axisDir_unit _) a ha ha1
  rw [split_symmetric_sum K hs] at h
  have off : (N:ℝ)^2 - (N:ℝ) * (1 / (1 - a^2)) ≤
      2 * ∑ i, ∑ j, if i < j then K i j else 0 :=
    sub_le_iff_le_add'.mpr (h.trans (add_le_add_left hd _))
  calc
    _ = a * ((N:ℝ)^2 - (N:ℝ) * (1 / (1 - a^2))) := by ring
    _ ≤ a * (2 * ∑ i, ∑ j, if i < j then K i j else 0) :=
      mul_le_mul_of_nonneg_left off ha.le
    _ = _ := by
      rw [← mul_assoc, mul_comm a 2]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · rw [if_pos hij, if_pos hij]
        exact (smooth_at_pair (x i) (x j) (hinj.ne hij.ne) a ha).symm
      · rw [if_neg hij, if_neg hij, mul_zero]

end AtomCore

theorem OMA.solution : OMA.R_overcharged_atoms_have_no_bound_state_R1_H3_R1.H2 :=
  AtomCore.geometry
