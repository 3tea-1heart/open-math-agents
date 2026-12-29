import OMAStatements.S_oeis_a275455
import Mathlib

-- Credit: @GusEllerm
-- Adapted from the Apache-2.0 proof `proofs/oeis-a275053.lean`
-- (commit d2b68527f54481bff019a6964cad209c25c37ae0, by @kent234535) in
-- https://github.com/lefttosolve2/open-math-agents, extended by the contiguous
-- shift (8/9)_n = (1 - 9n) * (-1/9)_n realized via the rational operator `genLin`.

/-
We prove that the generating function of OEIS A275455,
  a(n) = 729^n * (1/9)_n * (5/9)_n * (8/9)_n / ((1/3)_n * (n!)^2),
is the diagonal of a multivariate rational function over ℚ.

Using the contiguous identity (8/9)_n = (1 - 9n) * (-1/9)_n, we express
  G(n) = (1/9)_n * (5/9)_n * (-1/9)_n / ((1/3)_n * (n!)^2)
as a triple convolution sum ∑_{k+m+l=n} 27^(-k) B(k) D(m) S(k,m) W(m,l)
with V(p) = (U⁻¹)^7 * U^p and parameter θ = 1/9 (r_D = 7), apply the rational
linear operator (1 - 9n) via `genLin`, and compress even indices to obtain
the ordinary diagonal.
-/

noncomputable section
namespace OMA.P_oeis_a275455
open PowerSeries
open scoped PowerSeries

abbrev PS := PowerSeries ℚ
def U : PS := 1 + X
def H : PS := ∑ i ∈ Finset.range 9, U ^ i
def J := H⁻¹
def V (p : ℕ) : PS := (U⁻¹) ^ 7 * U ^ p
def b (p n : ℕ) : ℚ := coeff n (C 9 * V p * J ^ (n + 1))

lemma u0 : constantCoeff U = 1 := by simp [U]
lemma h0 : constantCoeff H = 9 := by norm_num [H, u0]
lemma uj : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [u0])
lemma hj : H * J = 1 := PowerSeries.mul_inv_cancel _ (by simp [h0])
lemma hx : X * H = U ^ 9 - 1 := by
  simpa [H, U] using mul_geom_sum (U : PS) 9
lemma du : derivative ℚ U = 1 := by simp [U]

lemma inv_der (A B : PS) (h : A * B = 1) :
    derivative ℚ B = -B ^ 2 * derivative ℚ A := by
  have e := congrArg (derivative ℚ) h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_one] at e
  linear_combination B * e - (derivative ℚ B) * h

set_option maxHeartbeats 1200000 in
lemma dv (p : ℕ) : U * derivative ℚ (V p) = ((p : PS) - 7) * V p := by
  have e : U * derivative ℚ (U ^ p) = p * U ^ p := by
    cases p with
    | zero => simp
    | succ p =>
      rw [derivative_pow, du, Nat.succ_sub_one, pow_succ]; ring
  unfold V
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow (U⁻¹), inv_der _ _ uj, du]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  linear_combination (U⁻¹) ^ 7 * e - 7 * U ^ p * (U⁻¹) ^ 7 * uj

lemma dj : J - X * derivative ℚ J = 9 * U ^ 8 * J ^ 2 := by
  have e := congrArg (derivative ℚ) hx
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X, map_sub,
      derivative_pow, du, derivative_one] at e
  norm_num at e
  rw [inv_der _ _ hj]
  linear_combination J ^ 2 * e - J * hj

lemma b0 (p : ℕ) : b p 0 = 1 := by
  norm_num [b, coeff_zero_eq_constantCoeff, V, J, u0, h0]

set_option maxHeartbeats 1200000 in
lemma b_up (p n : ℕ) :
    9 * (n + 1 : ℚ) * b (p + 9) (n + 1) = (p - 6 : ℚ) * b p n := by
  let F := (C 9 : PS) * V p * U * J ^ (n + 1)
  have e : (n + 1 : PS) * F - X * derivative ℚ F =
      C (9 * (n + 1 : ℚ)) * (C 9 * V (p + 9) * J ^ (n + 1 + 1)) -
        X * (C (p - 6 : ℚ) * (C 9 * V p * J ^ (n + 1))) := by
    unfold F
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, derivative_C,
      du, derivative_pow, Nat.succ_sub_one]
    simp only [smul_eq_mul, map_mul, map_natCast, map_sub, map_add, map_ofNat, map_one,
      Nat.cast_succ, show V (p + 9) = V p * U ^ 9 by simp [V, pow_add, mul_assoc]]
    linear_combination (n + 1 : PS) * 9 * V p * U * J ^ n * dj -
      X * 9 * J ^ (n + 1) * dv p
  have a := congrArg (coeff (n + 1)) e
  rw [map_sub, map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul, coeff_succ_X_mul,
      coeff_C_mul, show (n + 1 : PS) = C (n + 1 : ℚ) by simp, coeff_C_mul] at a
  unfold b
  linear_combination -a

lemma b_split (p n : ℕ) :
    b (p + 9) (n + 1) = b p (n + 1) + b p n := by
  have e : C 9 * V (p + 9) * J ^ (n + 1 + 1) =
      C 9 * V p * J ^ (n + 1 + 1) + X * (C 9 * V p * J ^ (n + 1)) := by
    rw [show V (p + 9) = V p * U ^ 9 by simp [V, pow_add, mul_assoc],
      show U ^ 9 = X * H + 1 by rw [hx]; ring]
    linear_combination X * C 9 * V p * J ^ (n + 1) * hj
  simp only [b, e, map_add, coeff_succ_X_mul]

lemma b_next (p n : ℕ) :
    9 * (n + 1 : ℚ) * b p (n + 1) = (p - 15 - 9 * n : ℚ) * b p n := by
  have e := b_up p n
  rw [b_split] at e
  linear_combination e

lemma b_right (p n : ℕ) :
    (p - 6 - 9 * n : ℚ) * b (p + 9) n = (p - 6 : ℚ) * b p n := by
  cases n with
  | zero => simp [b0]
  | succ n =>
    push_cast
    rw [b_split]
    linear_combination -b_next p n

def B (k : ℕ) := 3 / 2 * b (27 * k) (2 * k) - 1 / 2 * b (27 * k + 9) (2 * k)
def D (m : ℕ) := b (9 * m + 7) (2 * m)
def W (m l : ℕ) := b (9 * m + 7 + 9 * l) l

lemma B_left (k : ℕ) : (9 * k - 6 : ℚ) * B k = -6 * b (27 * k) (2 * k) := by
  have e := b_right (27 * k) (2 * k)
  push_cast at e
  unfold B
  linear_combination -e / 2

lemma B_right (k : ℕ) : (27 * k - 6 : ℚ) * B k = -6 * b (27 * k + 9) (2 * k) := by
  have e := b_right (27 * k) (2 * k)
  push_cast at e
  unfold B
  linear_combination -3 * e / 2

set_option maxHeartbeats 1200000 in
lemma B_step (k : ℕ) :
    (k + 1 / 3 : ℚ) * (2 * k + 1) * (2 * k + 2) * B (k + 1) =
      27 * (k - 2 / 9) * (k + 1 / 9) * (k + 4 / 9) * B k := by
  have e := b_up (27 * k + 9) (2 * k)
  have f := b_up (27 * k + 9 + 9) (2 * k + 1)
  have g := B_left (k + 1)
  rw [show 27 * (k + 1) = 27 * k + 9 + 9 + 9 by omega, show 2 * (k + 1) = 2 * k + 1 + 1 by omega] at g
  push_cast at e f g
  linear_combination ((2 * k + 1) * (2 * k + 2) / 9) * g - (2 * (2 * k + 1) / 27) * f -
    (2 * (9 * k + 4) / 81) * e - (k + 1 / 9) * (k + 4 / 9) * B_right k

set_option maxHeartbeats 1200000 in
lemma D_step (m : ℕ) :
    (2 * m + 1 : ℚ) * (2 * m + 2) * D (m + 1) = -(m + 1 / 9) * (m + 8 / 9) * D m := by
  have e := b_up (9 * m + 7) (2 * m)
  have f := b_next (9 * m + 7 + 9) (2 * m + 1)
  push_cast at e f
  unfold D
  rw [show 9 * (m + 1) + 7 = 9 * m + 7 + 9 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
  linear_combination (2 * m + 1) / 9 * f - (m + 8 / 9) / 9 * e

lemma W_step (m l : ℕ) :
    (l + 1 : ℚ) * W m (l + 1) = (m + l + 1 / 9) * W m l := by
  have e := b_up (9 * m + 7 + 9 * l) l
  push_cast at e
  unfold W
  rw [show 9 * m + 7 + 9 * (l + 1) = 9 * m + 7 + 9 * l + 9 by omega]
  linear_combination e / 9

lemma W_cross (m l : ℕ) :
    (m + 1 / 9 : ℚ) * W (m + 1) l = (m + l + 1 / 9) * W m l := by
  have e := b_right (9 * m + 7 + 9 * l) l
  push_cast at e
  unfold W
  rw [show 9 * (m + 1) + 7 + 9 * l = 9 * m + 7 + 9 * l + 9 by omega]
  linear_combination e / 9

def L : PS := (1 + X) ^ 2
def R : PS := -((1 - X) ^ 2)
def S (k m : ℕ) := coeff (k + m) (L ^ k * R ^ m)

lemma s_add (k m : ℕ) : S (k + 1) m + S k (m + 1) = 4 * S k m := by
  unfold S
  rw [show k + 1 + m = k + m + 1 by omega, ← Nat.add_assoc, ← map_add, pow_succ, pow_succ,
    show L ^ k * L * R ^ m + L ^ k * (R ^ m * R) = X * (C 4 * (L ^ k * R ^ m)) by
      rw [map_ofNat]; unfold L R; ring, coeff_succ_X_mul, coeff_C_mul]

set_option maxHeartbeats 1200000 in
lemma s_rel (k m : ℕ) :
    (2 * m + 1 : ℚ) * S (k + 1) m = (2 * k + 1 : ℚ) * S k (m + 1) := by
  let F := (1 + X) * (1 - X) * L ^ k * R ^ m
  have el : (1 + X) * derivative ℚ (L ^ k) = (2 * k : PS) * L ^ k := by
    unfold L
    rw [← pow_mul, derivative_pow, map_add, derivative_one, derivative_X]
    cases k with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.add_sub_cancel, pow_succ _ (2 * k + 1)]
      push_cast; ring
  have er : (1 - X) * derivative ℚ (R ^ m) = -(2 * m : PS) * R ^ m := by
    cases m with
    | zero => simp
    | succ m =>
      rw [derivative_pow, Nat.add_sub_cancel, pow_succ, show derivative ℚ R = 2 * (1 - X) by
        unfold R; rw [map_neg, derivative_pow, map_sub, derivative_one, derivative_X]; norm_num]
      push_cast
      unfold R; ring
  have he : C (2 * m + 1 : ℚ) * (L ^ (k + 1) * R ^ m) - C (2 * k + 1 : ℚ) * (L ^ k * R ^ (m + 1)) =
      C (2 * ((k + m : ℕ) + 1 : ℚ)) * F - X * (C 2 * derivative ℚ F) := by
    unfold F
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      map_add (derivative ℚ), map_sub (derivative ℚ), derivative_one, derivative_X,
      pow_succ, pow_succ]
    simp only [smul_eq_mul, map_add, map_one, map_mul, map_ofNat, map_natCast, Nat.cast_add]
    unfold L R at *
    linear_combination 2 * X * (1 - X) * (-((1 - X) ^ 2)) ^ m * el + 2 * X * (1 + X) * ((1 + X) ^ 2) ^ k * er
  have h := congrArg (coeff (k + m + 1)) he
  rw [map_sub, coeff_C_mul, coeff_C_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul,
    coeff_derivative] at h
  unfold S
  rw [show k + 1 + m = k + m + 1 by omega, ← Nat.add_assoc]
  linear_combination h

lemma s_k (k m : ℕ) :
    (k + m + 1 : ℚ) * S (k + 1) m = 2 * (2 * k + 1) * S k m := by
  linear_combination (s_rel k m + (2 * k + 1) * s_add k m) / 2

lemma s_m (k m : ℕ) :
    (k + m + 1 : ℚ) * S k (m + 1) = 2 * (2 * m + 1) * S k m := by
  linear_combination ((2 * m + 1) * s_add k m - s_rel k m) / 2

open Finset
def conv {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (n : ℕ) :=
  ∑ p ∈ antidiagonal n, f p.1 p.2

lemma conv_zero {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) :
    conv f 0 = f 0 0 := by simp [conv]

lemma transfer (f : ℕ → ℕ → ℚ) (u v : ℕ → ℕ → ℚ) (P Q : ℕ → ℚ)
    (hu : ∀ j, u 0 j = 0) (hv : ∀ i, v i 0 = 0)
    (h : ∀ i j, P (i + j) = u i j + v i j)
    (e : ∀ i j, u (i + 1) j * f (i + 1) j + v i (j + 1) * f i (j + 1) = Q (i + j) * f i j)
    (n : ℕ) : P (n + 1) * conv f (n + 1) = Q n * conv f n := by
  have a : P (n + 1) * conv f (n + 1) =
      conv (fun i j => u i j * f i j) (n + 1) + conv (fun i j => v i j * f i j) (n + 1) := by
    unfold conv
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.mp hp, h, add_mul]
  rw [a]
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [hu, hv, zero_mul, zero_add, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun p hp => by rw [e, mem_antidiagonal.mp hp]

def T (k m l : ℕ) : ℚ := (1 / 27) ^ k * B k * D m * S k m * W m l
def F (k : ℕ) := conv (T k)
def G := conv F

set_option maxHeartbeats 1200000 in
lemma f_step (k h : ℕ) :
    (h + 1 : ℚ) * (k + h + 1) * F k (h + 1) = (h + 1 / 9) * (k + h + 1 / 9) * F k h := by
  have e := transfer (T k) (fun i _ => (i : ℚ) * (k + i))
    (fun i j => (j : ℚ) * (k + 2 * i + j)) (fun n => (n : ℚ) * (k + n))
    (fun n => (n + 1 / 9 : ℚ) * (k + n + 1 / 9)) (by simp) (by simp)
    (by intros; push_cast; ring) (by
      intro m l
      unfold T
      push_cast
      linear_combination
        (1 / 27) ^ k * B k * ((m + 1) * D (m + 1) * W (m + 1) l * s_m k m +
         S k m * W (m + 1) l * D_step m - (m + 8 / 9) * D m * S k m * W_cross m l +
         (k + 2 * m + l + 1) * D m * S k m * W_step m l)
    ) h
  push_cast at e
  unfold F
  linear_combination e

set_option maxHeartbeats 1200000 in
lemma f_other (k h : ℕ) :
    (k + 1 / 3 : ℚ) * (k + 1) * (k + h + 1) * F (k + 1) h =
      (k - 2 / 9) * (k + 4 / 9) * (k + h + 1 / 9) * F k h := by
  induction h with
  | zero =>
    simp only [F, conv_zero, T, D, W, mul_zero, zero_add, add_zero, b0, mul_one, Nat.cast_zero, pow_succ]
    have e := s_k k 0
    push_cast at e
    linear_combination (1 / 27) ^ k / 27 *
      ((k + 1 / 3) * (k + 1) * B (k + 1) * e + S k 0 * B_step k)
  | succ h ih =>
    have a := f_step (k + 1) h
    have b' := f_step k h
    push_cast at a ⊢
    apply mul_left_cancel₀ (show (h + 1 : ℚ) * (k + h + 1) ≠ 0 by positivity)
    linear_combination (k + h + 1) * (k + 1 / 3) * (k + 1) * a -
      (k - 2 / 9) * (k + 4 / 9) * (k + h + 1 + 1 / 9) * b' +
      (h + 1 / 9) * (k + h + 1 + 1 / 9) * ih

set_option maxHeartbeats 1200000 in
lemma g_step (n : ℕ) :
    (n + 1 : ℚ) ^ 2 * (n + 1 / 3) * G (n + 1) =
      (n + 1 / 9) * (n + 5 / 9) * (n - 1 / 9) * G n := by
  have e := transfer F (fun k h => (k : ℚ) * (k - 2 / 3) * (k + h))
    (fun k h => (h : ℚ) * (2 * k + h - 2 / 3) * (k + h))
    (fun j => (j : ℚ) ^ 2 * (j - 2 / 3)) (fun j => (j + 1 / 9 : ℚ) * (j + 5 / 9) * (j - 1 / 9))
    (by simp) (by simp) (by intros; push_cast; ring)
    (by
      intro k h
      push_cast
      linear_combination f_other k h + (2 * k + h + 1 / 3) * f_step k h) n
  push_cast at e
  unfold G
  linear_combination e

lemma poch_eight_ninths (n : ℕ) :
    (ascPochhammer ℚ n).eval (8 / 9 : ℚ) =
      (1 - 9 * (n : ℚ)) * (ascPochhammer ℚ n).eval (-1 / 9 : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, Nat.cast_succ]
    rw [ih]; ring

set_option maxHeartbeats 1200000 in
lemma scalar_base (n : ℕ) :
    (ascPochhammer ℚ n).eval (1 / 3 : ℚ) * (n.factorial : ℚ) ^ 2 * (729 ^ n * G n) =
      729 ^ n * (ascPochhammer ℚ n).eval (1 / 9 : ℚ) * (ascPochhammer ℚ n).eval (5 / 9 : ℚ) *
        (ascPochhammer ℚ n).eval (-1 / 9 : ℚ) := by
  induction n with
  | zero => norm_num [G, F, conv_zero, T, B, W, D, S, b0]
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ (729 : ℚ)]
    linear_combination
      729 ^ (n + 1) * (ascPochhammer ℚ n).eval (1 / 3) * (n.factorial : ℚ) ^ 2 * g_step n +
      729 * (n + 1 / 9) * (n + 5 / 9) * (n - 1 / 9) * ih

set_option maxHeartbeats 1200000 in
lemma scalar (n : ℕ) : (1 - 9 * (n : ℚ)) * (729 ^ n * G n) = OMA.S_oeis_a275455.a n := by
  have pos : 0 < (ascPochhammer ℚ n).eval (1 / 3 : ℚ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval]; positivity
  unfold OMA.S_oeis_a275455.a
  rw [poch_eight_ninths]
  apply (eq_div_iff (by positivity)).2
  linear_combination (1 - 9 * (n : ℚ)) * scalar_base n

end OMA.P_oeis_a275455


namespace OMA.P_oeis_a275455
open MvPowerSeries
abbrev M (d : ℕ) := MvPowerSeries (Fin d) ℚ
variable {σ τ : Type} {d : ℕ}

inductive RatSer : MvPowerSeries σ ℚ → Prop where
  | c (q : ℚ) : RatSer (C q)
  | x (i : σ) : RatSer (X i)
  | add {a b} : RatSer a → RatSer b → RatSer (a + b)
  | mul {a b} : RatSer a → RatSer b → RatSer (a * b)
  | inv {a b} : RatSer a → a * b = 1 → RatSer b

namespace RatSer
variable {a b : MvPowerSeries σ ℚ}
lemma one : RatSer (1 : MvPowerSeries σ ℚ) := by simpa using (c (σ := σ) 1)
lemma zero : RatSer (0 : MvPowerSeries σ ℚ) := by simpa using (c (σ := σ) 0)
lemma neg (h : RatSer a) : RatSer (-a) := by simpa using (c (-1)).mul h
lemma sub (h : RatSer a) (g : RatSer b) : RatSer (a - b) := by
  rw [sub_eq_add_neg]; exact h.add g.neg
lemma pow (h : RatSer a) (n : ℕ) : RatSer (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma send (h : RatSer a) (g : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ)
    (hc : ∀ q, g (C q) = C q) (hx : ∀ i, RatSer (g (X i))) : RatSer (g a) := by
  induction h with
  | c q => rw [hc]; exact c _
  | x i => exact hx i
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | mul _ _ ih jh => rw [map_mul]; exact ih.mul jh
  | inv _ e ih => exact ih.inv (by rw [← map_mul, e, map_one])

lemma frac (h : RatSer a) : ∃ P Q : MvPolynomial σ ℚ,
    constantCoeff (Q : MvPowerSeries σ ℚ) ≠ 0 ∧ a * Q = P := by
  induction h with
  | c q => exact ⟨MvPolynomial.C q, 1, by simp, by simp⟩
  | x i => exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  | @add a b _ _ ih jh =>
    obtain ⟨p, q, hq, e⟩ := ih
    obtain ⟨r, s, hs, f⟩ := jh
    refine ⟨p * s + r * q, q * s, by simpa using mul_ne_zero hq hs, ?_⟩
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_add, ← e, ← f]; ring
  | @mul a b _ _ ih jh =>
    obtain ⟨p, q, hq, e⟩ := ih
    obtain ⟨r, s, hs, f⟩ := jh
    refine ⟨p * r, q * s, by simpa using mul_ne_zero hq hs, ?_⟩
    simp only [MvPolynomial.coe_mul, ← e, ← f]; ring
  | @inv a b _ e ih =>
    obtain ⟨p, q, hq, f⟩ := ih
    have g : b * p = (q : MvPowerSeries σ ℚ) := by rw [← f, ← mul_assoc, mul_comm b, e, one_mul]
    refine ⟨q, p, fun h0 => hq ?_, g⟩
    rw [← g, map_mul, h0, mul_zero]
end RatSer

def idx (d n : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
lemma idx_cons (n : ℕ) : idx (d + 1) n = (idx d n).cons n := by
  ext i
  cases i using Fin.cases <;> simp [idx]

def box (a : PS) (b : M d) : M (d + 1) :=
  (finSuccEquiv ℚ d).symm (PowerSeries.map C a * PowerSeries.C b)

lemma box_mul (a b : PS) (f g : M d) :
    (box a f) * (box b g) = box (a * b) (f * g) := by
  unfold box
  rw [← map_mul, map_mul (PowerSeries.map _), map_mul PowerSeries.C]
  congr 1; ring
lemma box_pow (a : PS) (f : M d) (n : ℕ) :
    (box a f) ^ n = box (a ^ n) (f ^ n) := by
  simp only [box, map_pow, map_mul, mul_pow]

lemma box_coeff (a : PS) (f : M d) (n : ℕ) :
    coeff (idx (d + 1) n) (box a f) = PowerSeries.coeff n a * coeff (idx d n) f := by
  rw [idx_cons, ← coeff_coeff_finSuccEquiv, box, AlgEquiv.apply_symm_apply,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map, coeff_C_mul]

lemma nice_tail {f : M d} (hf : RatSer f) :
    RatSer ((finSuccEquiv ℚ d).symm (PowerSeries.C f)) := by
  refine hf.send ((finSuccEquiv ℚ d).symm.toRingEquiv.toRingHom.comp PowerSeries.C) ?_ ?_
  · intro q
    change (finSuccEquiv ℚ d).symm (PowerSeries.C (C q)) = _
    rw [← finSuccEquiv_C, AlgEquiv.symm_apply_apply]
  · intro i
    change RatSer ((finSuccEquiv ℚ d).symm (PowerSeries.C (X i)))
    rw [← finSuccEquiv_X_succ, AlgEquiv.symm_apply_apply]
    exact .x _

lemma nice_box {a : PS} {f : M d} (ha : RatSer a) (hf : RatSer f) :
    RatSer (box a f) := by
  rw [box, map_mul]
  refine RatSer.mul ?_ (nice_tail hf)
  refine ha.send ((finSuccEquiv ℚ d).symm.toRingEquiv.toRingHom.comp
    (PowerSeries.map (C (σ := Fin d)))) ?_ ?_
  · intro q
    change (finSuccEquiv ℚ d).symm (PowerSeries.map C (PowerSeries.C q)) = _
    rw [PowerSeries.map_C, ← finSuccEquiv_C, AlgEquiv.symm_apply_apply]
  · rintro ⟨⟩
    change RatSer ((finSuccEquiv ℚ d).symm (PowerSeries.map C PowerSeries.X))
    rw [PowerSeries.map_X, ← finSuccEquiv_X_zero, AlgEquiv.symm_apply_apply]
    exact .x _

def geo (f : M d) := PowerSeries.mk fun n => f ^ n

lemma geo_inverse (f : M d) :
    (1 - PowerSeries.X * PowerSeries.C f) * geo f = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [geo]
  | succ n =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, geo,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ', sub_self]
    simp

def geo1 (f : M d) : PowerSeries (M d) :=
  PowerSeries.X * PowerSeries.C f * (geo f * geo f)

lemma coeff_geo1 (f : M d) (n : ℕ) :
    PowerSeries.coeff n (geo1 f) = C (n : ℚ) * f ^ n := by
  cases n with
  | zero =>
    unfold geo1
    rw [mul_assoc, PowerSeries.coeff_zero_X_mul]
    simp
  | succ n =>
    unfold geo1
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 (geo f) *
        PowerSeries.coeff p.2 (geo f) = ((n + 1 : ℕ) : M d) * f ^ n := by
      have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (geo f) * PowerSeries.coeff p.2 (geo f) = f ^ n := by
        intro p hp
        simp only [geo, PowerSeries.coeff_mk, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    rw [hsum, show ((n + 1 : ℕ) : M d) = C ((n + 1 : ℕ) : ℚ) by simp, pow_succ']
    ring

def realize (f : PowerSeries (M d)) : M (d + 1) :=
  (finSuccEquiv ℚ d).symm
    (PowerSeries.expand 2 (by decide) (PowerSeries.rescale (C 729) f))

lemma realize_mul (f g : PowerSeries (M d)) :
    realize (f * g) = realize f * realize g := by simp [realize]
lemma realize_add (f g : PowerSeries (M d)) :
    realize (f + g) = realize f + realize g := by simp [realize]
lemma realize_sub (f g : PowerSeries (M d)) :
    realize (f - g) = realize f - realize g := by simp [realize]
lemma rescale_c (a f : M d) : PowerSeries.rescale a (PowerSeries.C f) = PowerSeries.C f := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]

lemma realize_C (f : M d) :
    realize (PowerSeries.C f) = (finSuccEquiv ℚ d).symm (PowerSeries.C f) := by
  simp [realize, rescale_c, PowerSeries.expand_C]

lemma nice_geo {f : M d} (h : RatSer f) : RatSer (realize (geo f)) := by
  refine RatSer.inv (a := realize (1 - PowerSeries.X * PowerSeries.C f)) ?_
    (by rw [← realize_mul, geo_inverse]; simp [realize])
  have he : (finSuccEquiv ℚ d).symm PowerSeries.X = X 0 := by
    rw [← finSuccEquiv_X_zero, AlgEquiv.symm_apply_apply]
  simp only [realize, map_sub, map_one, map_mul, PowerSeries.rescale_X, rescale_c,
    PowerSeries.expand_X, PowerSeries.expand_C, map_pow, he]
  exact RatSer.one.sub (((nice_tail (.c 729)).mul ((RatSer.x _).pow 2)).mul (nice_tail h))

lemma nice_geo1 {f : M d} (h : RatSer f) : RatSer (realize (geo1 f)) := by
  have he : (finSuccEquiv ℚ d).symm PowerSeries.X = X 0 := by
    rw [← finSuccEquiv_X_zero, AlgEquiv.symm_apply_apply]
  have hx : RatSer (realize (PowerSeries.X : PowerSeries (M d))) := by
    simp only [realize, PowerSeries.rescale_X, PowerSeries.expand_X, PowerSeries.expand_C, map_mul, map_pow, he]
    exact (nice_tail (.c 729)).mul ((RatSer.x _).pow 2)
  simp only [geo1, realize_mul, realize_C]
  exact (hx.mul (nice_tail h)).mul ((nice_geo h).mul (nice_geo h))

def genLin (a u v w : M d) : M (d + 1) :=
  realize (PowerSeries.C a *
    (geo u * (geo v * geo w) -
      PowerSeries.C (C 9) *
        (geo1 u * (geo v * geo w) + geo u * (geo1 v * geo w) + geo u * (geo v * geo1 w))))

lemma genLin_nice {a u v w : M d} (ha : RatSer a) (hu : RatSer u) (hv : RatSer v) (hw : RatSer w) :
    RatSer (genLin a u v w) := by
  simp only [genLin, realize_mul, realize_sub, realize_add, realize_C]
  exact (nice_tail ha).mul
    (((nice_geo hu).mul ((nice_geo hv).mul (nice_geo hw))).sub
      ((nice_tail (.c 9)).mul
        ((((nice_geo1 hu).mul ((nice_geo hv).mul (nice_geo hw))).add
          ((nice_geo hu).mul ((nice_geo1 hv).mul (nice_geo hw)))).add
          ((nice_geo hu).mul ((nice_geo hv).mul (nice_geo1 hw))))))

set_option maxHeartbeats 1200000 in
lemma genLin_diag (a u v w : M d) (n : ℕ) :
    coeff (idx (d + 1) (2 * n)) (genLin a u v w) = (1 - 9 * (n : ℚ)) * (729 ^ n *
      conv (fun k h => conv (fun m l =>
        coeff (idx d (2 * n)) (a * (u ^ k * (v ^ m * w ^ l)))) h) n) := by
  rw [idx_cons, ← coeff_coeff_finSuccEquiv, genLin, realize, AlgEquiv.apply_symm_apply,
    PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, ← map_pow, coeff_C_mul,
    PowerSeries.coeff_C_mul]
  have hsub :
      PowerSeries.coeff n (geo u * (geo v * geo w) -
        PowerSeries.C (C 9) *
          (geo1 u * (geo v * geo w) + geo u * (geo1 v * geo w) + geo u * (geo v * geo1 w))) =
      C (1 - 9 * (n : ℚ)) *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
          u ^ p.1 * (v ^ q.1 * w ^ q.2) := by
    rw [map_sub, PowerSeries.coeff_C_mul, map_add, map_add,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mul, geo, PowerSeries.coeff_mk, coeff_geo1]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsum : (p.1 : ℚ) + (q.1 : ℚ) + (q.2 : ℚ) = (n : ℚ) := by
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      exact_mod_cast (show p.1 + q.1 + q.2 = n by omega)
    rw [← hsum]
    simp only [map_sub, map_one, map_mul, map_add, map_ofNat]
    ring
  rw [hsub, show a * (C (1 - 9 * (n : ℚ)) *
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, u ^ p.1 * (v ^ q.1 * w ^ q.2)) =
      C (1 - 9 * (n : ℚ)) * (a *
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, u ^ p.1 * (v ^ q.1 * w ^ q.2)) by ring,
    coeff_C_mul, Finset.mul_sum, map_sum]
  have heq : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff (idx d (2 * n)) (a * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, u ^ p.1 * (v ^ q.1 * w ^ q.2)) =
      conv (fun k h => conv (fun m l =>
        coeff (idx d (2 * n)) (a * (u ^ k * (v ^ m * w ^ l)))) h) n := by
    unfold conv
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, map_sum]
  rw [heq]
  ring

section
open PowerSeries
def seed : PS := PowerSeries.C 9 * V 7 * J
def startB : PS := PowerSeries.C 9 * (PowerSeries.C (3 / 2) * V 0 - PowerSeries.C (1 / 2) * V 9) * J
def gapB : PS := PowerSeries.C (1 / 27) * U ^ 27 * J ^ 2
def gapD : PS := U ^ 9 * J ^ 2

def start : M 4 := box startB (box seed (box seed (box (1) (1 : M 0))))
def alongK : M 4 := box gapB (box ((PowerSeries.X : PS) ^ 2) (box ((PowerSeries.X : PS) ^ 2) (box (((PowerSeries.X : PS) * L)) (1 : M 0))))
def alongM : M 4 := box ((PowerSeries.X : PS) ^ 2) (box gapD (box (((PowerSeries.X : PS) ^ 2 * U ^ 9)) (box (((PowerSeries.X : PS) * R)) (1 : M 0))))
def alongL : M 4 := box ((PowerSeries.X : PS) ^ 2) (box ((PowerSeries.X : PS) ^ 2) (box (((PowerSeries.X : PS) * U ^ 9 * J)) (box ((PowerSeries.X : PS) ^ 2) (1 : M 0))))

set_option maxHeartbeats 1200000 in
lemma axisB (k m l : ℕ) :
    PowerSeries.coeff (2 * (k + (m + l))) (startB * (gapB ^ k * (((PowerSeries.X : PS) ^ 2) ^ m * ((PowerSeries.X : PS) ^ 2) ^ l))) =
      (1 / 27) ^ k * B k := by
  have e : startB * (gapB ^ k * (((PowerSeries.X : PS) ^ 2) ^ m * ((PowerSeries.X : PS) ^ 2) ^ l)) =
      (PowerSeries.X : PS) ^ (2 * (m + l)) * (PowerSeries.C ((1 / 27) ^ k) *
        (PowerSeries.C (3 / 2) * (PowerSeries.C 9 * V (27 * k) * J ^ (2 * k + 1)) -
         PowerSeries.C (1 / 2) * (PowerSeries.C 9 * V (27 * k + 9) * J ^ (2 * k + 1)))) := by
    unfold startB gapB V
    rw [map_pow]
    simp only [pow_add, pow_mul, mul_pow, pow_zero]
    ring
  rw [e, Nat.mul_add, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rfl

set_option maxHeartbeats 1200000 in
lemma axisD (k m l : ℕ) :
    PowerSeries.coeff (2 * (k + (m + l))) (seed * (((PowerSeries.X : PS) ^ 2) ^ k * (gapD ^ m * ((PowerSeries.X : PS) ^ 2) ^ l))) =
      D m := by
  have e : seed * (((PowerSeries.X : PS) ^ 2) ^ k * (gapD ^ m * ((PowerSeries.X : PS) ^ 2) ^ l)) =
      (PowerSeries.X : PS) ^ (2 * (k + l)) * (PowerSeries.C 9 * V (9 * m + 7) * J ^ (2 * m + 1)) := by
    unfold seed gapD V
    simp only [pow_add, pow_mul, mul_pow]
    ring
  rw [e, show 2 * (k + (m + l)) = 2 * m + 2 * (k + l) by omega, PowerSeries.coeff_X_pow_mul]
  rfl

set_option maxHeartbeats 1200000 in
lemma axisW (k m l : ℕ) :
    PowerSeries.coeff (2 * (k + (m + l))) (seed * (((PowerSeries.X : PS) ^ 2) ^ k * (((PowerSeries.X : PS) ^ 2 * U ^ 9) ^ m * ((PowerSeries.X : PS) * U ^ 9 * J) ^ l))) =
      W m l := by
  have e : seed * (((PowerSeries.X : PS) ^ 2) ^ k * (((PowerSeries.X : PS) ^ 2 * U ^ 9) ^ m * ((PowerSeries.X : PS) * U ^ 9 * J) ^ l)) =
      (PowerSeries.X : PS) ^ (2 * k + 2 * m + l) * (PowerSeries.C 9 * V (9 * m + 7 + 9 * l) * J ^ (l + 1)) := by
    unfold seed V
    simp only [pow_add, pow_mul, mul_pow]
    ring
  rw [e, show 2 * (k + (m + l)) = l + (2 * k + 2 * m + l) by omega, PowerSeries.coeff_X_pow_mul]
  rfl

set_option maxHeartbeats 1200000 in
lemma axisS (k m l : ℕ) :
    PowerSeries.coeff (2 * (k + (m + l))) (1 * (((PowerSeries.X : PS) * L) ^ k * (((PowerSeries.X : PS) * R) ^ m * ((PowerSeries.X : PS) ^ 2) ^ l))) =
      S k m := by
  rw [show 1 * (((PowerSeries.X : PS) * L) ^ k * (((PowerSeries.X : PS) * R) ^ m * ((PowerSeries.X : PS) ^ 2) ^ l)) = (PowerSeries.X : PS) ^ (k + m + 2 * l) * (L ^ k * R ^ m) by
        simp only [pow_add, pow_mul, mul_pow]; ring,
      show 2 * (k + (m + l)) = k + m + (k + m + 2 * l) by omega, PowerSeries.coeff_X_pow_mul]
  rfl
end

def series : M 5 := genLin start alongK alongM alongL

set_option maxHeartbeats 1200000 in
lemma eval_term (k m l : ℕ) :
    coeff (idx 4 (2 * (k + (m + l)))) (start * (alongK ^ k * (alongM ^ m * alongL ^ l))) =
      T k m l := by
  have e : idx 0 (2 * (k + (m + l))) = 0 := Subsingleton.elim _ _
  simp only [start, alongK, alongM, alongL, box_pow, box_mul, box_coeff, axisB, axisD, axisW,
    axisS, one_pow, e, T]
  simp only [one_mul, coeff_zero_one]
  ring

open Finset in
lemma eval_series (n : ℕ) :
    coeff (idx 5 (2 * n)) series = OMA.S_oeis_a275455.a n := by
  rw [series, genLin_diag, ← scalar]
  congr 2
  unfold G conv
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold F conv
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← mem_antidiagonal.mp hp, ← mem_antidiagonal.mp hq]
  exact eval_term _ _ _

lemma nice_U : RatSer U :=
  RatSer.one.add (.x ())

lemma nice_J : RatSer J := by
  refine RatSer.inv (a := H) ?_ hj
  unfold H
  induction Finset.range 9 using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert a s h ih =>
    rw [Finset.sum_insert h]
    exact (nice_U.pow a).add ih

lemma nice_V (n : ℕ) : RatSer (V n) :=
  ((nice_U.inv uj).pow 7).mul (nice_U.pow n)

set_option maxHeartbeats 1200000 in
lemma nice_series : RatSer series := by
  have xx : RatSer (PowerSeries.X : PS) := .x ()
  have yy := xx.pow 2
  have hs : RatSer seed := ((RatSer.c 9).mul (nice_V 7)).mul nice_J
  have hb : RatSer startB :=
    ((RatSer.c 9).mul (((RatSer.c (3 / 2)).mul (nice_V 0)).sub
      ((RatSer.c (1 / 2)).mul (nice_V 9)))).mul nice_J
  have hk : RatSer gapB :=
    ((RatSer.c (1 / 27)).mul (nice_U.pow 27)).mul (nice_J.pow 2)
  have hd : RatSer gapD := (nice_U.pow 9).mul (nice_J.pow 2)
  have hl : RatSer L := (RatSer.one.add xx).pow 2
  have hr : RatSer R := ((RatSer.one.sub xx).pow 2).neg
  exact genLin_nice
    (nice_box hb (nice_box hs (nice_box hs (nice_box .one .one))))
    (nice_box hk (nice_box yy (nice_box yy (nice_box (xx.mul hl) .one))))
    (nice_box yy (nice_box hd (nice_box (yy.mul (nice_U.pow 9)) (nice_box (xx.mul hr) .one))))
    (nice_box yy (nice_box yy (nice_box ((xx.mul (nice_U.pow 9)).mul nice_J) (nice_box yy .one))))

section
open Finset
abbrev Ex (d : ℕ) := Fin d →₀ ℕ
abbrev Pol (d : ℕ) := MvPolynomial (Fin d) ℚ

def reflect (i : Fin d) (f : M d) : M d := fun n => (-1 : ℚ) ^ (n i) * coeff n f
def half (f : M d) : M d := fun n => coeff (2 • n) f

lemma reflect_coeff (i : Fin d) (f : M d) (n : Ex d) :
    coeff n (reflect i f) = (-1 : ℚ) ^ (n i) * coeff n f := rfl
lemma half_coeff (f : M d) (n : Ex d) :
    coeff n (half f) = coeff (2 • n) f := rfl

lemma reflect_mul (i : Fin d) (f g : M d) :
    reflect i (f * g) = reflect i f * reflect i g := by
  ext n
  rw [reflect_coeff, coeff_mul, coeff_mul, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, Finsupp.add_apply, pow_add, reflect_coeff, reflect_coeff]
  ring
lemma reflect_twice (i : Fin d) (f : M d) : reflect i (reflect i f) = f := by
  ext n
  rw [reflect_coeff, reflect_coeff, ← mul_assoc, ← mul_pow]
  simp
lemma reflect_comm (i j : Fin d) (f : M d) :
    reflect i (reflect j f) = reflect j (reflect i f) := by
  ext n
  simp only [reflect_coeff]
  ring

lemma to_poly (f : M d) (s : Finset (Ex d)) (h : ∀ n, coeff n f ≠ 0 → n ∈ s) :
    ∃ p : Pol d, (p : M d) = f := by
  refine ⟨truncFinset ℚ s f, ?_⟩
  ext n
  rw [MvPolynomial.coeff_coe, coeff_truncFinset]
  split
  · rfl
  · exact (not_not.mp (mt (h n) ‹n ∉ s›)).symm

lemma reflect_poly (i : Fin d) (p : Pol d) :
    ∃ q : Pol d, (q : M d) = reflect i p := by
  refine to_poly _ p.support fun n h => MvPolynomial.mem_support_iff.mpr ?_
  rw [reflect_coeff, MvPolynomial.coeff_coe] at h
  exact right_ne_zero_of_mul h

def down (n : Ex d) : Ex d := Finsupp.equivFunOnFinite.symm (fun i => n i / 2)

lemma down_two (n : Ex d) : down (2 • n) = n := by
  ext i
  simp [down, Finsupp.smul_apply]

lemma half_poly (p : Pol d) : ∃ q : Pol d, (q : M d) = half p := by
  refine to_poly _ (p.support.image down) fun n h => ?_
  rw [half_coeff, MvPolynomial.coeff_coe] at h
  exact mem_image.mpr ⟨_, MvPolynomial.mem_support_iff.mpr h, down_two n⟩

lemma prepare (s : Finset (Fin d)) (f : M d) (hf : RatSer f) :
    ∃ p q : Pol d, constantCoeff (q : M d) ≠ 0 ∧ f * q = (p : M d) ∧
      ∀ i ∈ s, reflect i q = (q : M d) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p, q, h, e⟩ := hf.frac
    exact ⟨p, q, h, e, by simp⟩
  | insert i s _ ih =>
    obtain ⟨p, q, h, e, a⟩ := ih
    obtain ⟨r, hr⟩ := reflect_poly i q
    refine ⟨p * r, q * r, ?_, ?_, ?_⟩
    · have hr0 : constantCoeff (r : M d) = constantCoeff (q : M d) := by
        rw [hr, ← coeff_zero_eq_constantCoeff_apply, reflect_coeff]
        rw [Finsupp.zero_apply, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
      rw [MvPolynomial.coe_mul, map_mul, hr0]
      exact mul_ne_zero h h
    · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← mul_assoc, e]
    · intro j hj'
      rw [MvPolynomial.coe_mul, hr, reflect_mul]
      rcases mem_insert.mp hj' with rfl | hj'
      · rw [reflect_twice, mul_comm]
      · rw [reflect_comm j i, a j hj']

lemma even_index (g : M d) (h : ∀ i, reflect i g = g)
    (n : Ex d) (hn : coeff n g ≠ 0) : 2 • down n = n := by
  ext i
  have a := congrArg (coeff n) (h i)
  rw [reflect_coeff] at a
  have odd : n i ≠ 2 * (n i / 2) + 1 := by
    intro e
    have ee : (-1 : ℚ) ^ (n i) = -1 := by
      rw [e, pow_succ, pow_mul]; norm_num
    rw [ee] at a
    exact hn (by linarith)
  simp [Finsupp.smul_apply, down]
  omega

set_option maxHeartbeats 1200000 in
lemma half_mul (f g : M d) (h : ∀ i, reflect i g = g) :
    half f * half g = half (f * g) := by
  ext n
  rw [coeff_mul, half_coeff, coeff_mul]
  let e : Ex d × Ex d → Ex d × Ex d := fun p => (2 • p.1, 2 • p.2)
  refine Finset.sum_of_injOn e ?_ ?_ ?_ ?_
  · intro p _ q _ he
    have a := congrArg (fun t : Ex d × Ex d => (down t.1, down t.2)) he
    simpa only [e, down_two, Prod.mk.eta] using a
  · intro p hp
    change e p ∈ antidiagonal (2 • n)
    exact mem_antidiagonal.mpr (by
      change 2 • p.1 + 2 • p.2 = 2 • n
      rw [← smul_add, mem_antidiagonal.mp hp])
  · intro p hp hmiss
    by_cases hq : coeff p.2 g = 0
    · rw [hq, mul_zero]
    exfalso
    apply hmiss
    have a := even_index g h _ hq
    have b : 2 • down p.1 = p.1 := by
      ext i
      have ei := DFunLike.congr_fun a i
      have bi := DFunLike.congr_fun (mem_antidiagonal.mp hp) i
      simp [down, Finsupp.smul_apply] at ei bi ⊢
      omega
    refine ⟨(down p.1, down p.2), ?_, ?_⟩
    · change (down p.1, down p.2) ∈ antidiagonal n
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      have a' : 2 • (down p.1 + down p.2) = 2 • n := by
        rw [smul_add, b, a, mem_antidiagonal.mp hp]
      simpa only [down_two] using congrArg down a'
    · exact Prod.ext b a
  · intro p _
    rfl

lemma compress (f : M d) (hf : RatSer f) :
    ∃ P Q : Pol d, MvPolynomial.constantCoeff Q ≠ 0 ∧
      half f = (P : M d) * (Q : M d)⁻¹ := by
  obtain ⟨p, q, hq, e, h⟩ := prepare univ f hf
  obtain ⟨P, hP⟩ := half_poly p
  obtain ⟨Q, hQ⟩ := half_poly q
  have h0 : constantCoeff (Q : M d) ≠ 0 := by
    rw [hQ, ← coeff_zero_eq_constantCoeff_apply, half_coeff, smul_zero,
        coeff_zero_eq_constantCoeff_apply]
    exact hq
  refine ⟨P, Q, ?_, (MvPowerSeries.eq_mul_inv_iff_mul_eq h0).mpr ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe] at h0
    rwa [MvPolynomial.constantCoeff_eq]
  · rw [hQ, hP, half_mul f _ (fun i => h i (mem_univ i)), e]

end
end OMA.P_oeis_a275455

open OMA.P_oeis_a275455 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275455.main := by
  obtain ⟨P, Q, h, e⟩ := compress series nice_series
  refine ⟨5, P, Q, h, fun n => ?_⟩
  change MvPowerSeries.coeff (idx 5 n) ((P : M 5) * (Q : M 5)⁻¹) = _
  rw [← e, half_coeff, show (2 : ℕ) • idx 5 n = idx 5 (2 * n) by
    ext i; simp [idx, Finsupp.smul_apply]]
  exact eval_series n
