import OMAStatements.S_mo_427324
import Mathlib

/-!
# 约化特殊纤维的反例

在 K = ℂ((t)) 上紧化曲面 y² − t z² = x (x³ − t) (x³ − t²)。
测试弧 t = u s²、x = s 与约化特殊纤维要求的余类条件不相容。
先在局部环及其完备化中证明这一矛盾，再构造光滑射影紧化和连接几何点的曲线。
-/

local instance OMA.Conic427324.kernelPrime {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (f : A →+* B) : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f

namespace OMA.Conic427324

/-- 在仿射图上使用的分支多项式。无穷远处还有一个单根。 -/
def branch {A : Type*} [CommRing A] (t x : A) : A := x * (x^3 - t) * (x^3 - t^2)

lemma branch_small {A : Type*} [CommRing A] (t u : A) :
    branch t (t*u) = t^4 * (u * (t^2*u^3 - 1) * (t*u^3 - 1)) := by
  unfold branch
  ring

lemma branch_large {A : Type*} [Field A] (t x : A) :
    x^8 * branch t x⁻¹ = x * (1 - t * x^3) * (1 - t^2 * x^3) := by
  unfold branch
  by_cases hx : x = 0
  · simp [hx]
  field_simp

lemma branch_double {A : Type*} [CommRing A] (s u : A) :
    branch (s^2*u) s = s^6 * (s - u) * (1 - s*u^2) := by
  unfold branch
  ring

open IsLocalRing IsDiscreteValuationRing

section DVR
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

lemma uniformizer_dvd_iff {p a : A} (hp : Irreducible p) :
    p ∣ a ↔ residue A a = 0 := by
  rw [residue_eq_zero_iff, hp.maximalIdeal_eq, Ideal.mem_span_singleton]

/-- 对范数方程逐次除去一致化元。 -/
lemma norm_leading {p a i : A} (hp : Irreducible p) (hi : i^2 = -1)
    (n : ℕ) (y z : A) (h : y^2 - p*z^2 = a*p^n) :
    IsSquare (residue A a) := by
  have hp0 : residue A p = 0 := (uniformizer_dvd_iff hp).mp dvd_rfl
  induction n generalizing y z with
  | zero =>
    rw [pow_zero, mul_one] at h
    rw [← h, map_sub, map_mul, hp0, zero_mul, sub_zero, map_pow]
    exact (isSquare_iff_exists_sq _).mpr ⟨_, rfl⟩
  | succ n ih =>
    have hy : p ∣ y := by
      rw [uniformizer_dvd_iff hp]
      have e := congrArg (residue A) h
      simp [hp0, pow_succ] at e
      exact (residue_eq_zero_iff _).mpr e
    obtain ⟨w, rfl⟩ := hy
    apply ih (i*z) (i*w)
    rw [mul_pow, mul_pow, hi]
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination h

variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]

lemma norm_leading_frac {p a i : A} (hp : Irreducible p) (hi : i^2 = -1)
    (n : ℕ) (y z : F)
    (h : y^2 - algebraMap A F p*z^2 = algebraMap A F (a*p^n)) :
    IsSquare (residue A a) := by
  obtain ⟨b,c,d,hb,hc⟩ := IsLocalization.surj₂ (nonZeroDivisors A) F y z
  have hd : (d : A) ≠ 0 := nonZeroDivisors.ne_zero d.property
  obtain ⟨m,u,hu⟩ := eq_unit_mul_pow_irreducible hd hp
  apply norm_leading hp hi (n + 2*m) (b * ↑u⁻¹) (c * ↑u⁻¹)
  apply IsFractionRing.injective A F
  simp only [map_sub, map_pow, map_mul, ← hb, ← hc]
  have hcanc : algebraMap A F ↑d * algebraMap A F ↑u⁻¹ = algebraMap A F p ^ m := by
    rw [← map_mul, hu, mul_comm (↑u : A), mul_assoc, Units.mul_inv, mul_one, map_pow]
  rw [mul_assoc y, mul_assoc z, hcanc]
  rw [map_mul, map_pow] at h
  linear_combination (algebraMap A F p) ^ (2*m) * h

lemma unit_square_cancel {k : Type*} [Field k] {a b : k} (hb : b ≠ 0)
    (h : IsSquare (a*b^2)) : IsSquare a := by
  have H := h.div ((isSquare_iff_exists_sq (b^2)).mpr ⟨b,rfl⟩)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)] at H

/-- 当 t 为一致化元时，x 的首项在剩余域中是平方。 -/
lemma unramified_at_simple {t i : A} (ht : Irreducible t) (hi : i^2 = -1)
    (n : ℕ) (u : Aˣ) (y z : F)
    (h : y^2 - algebraMap A F t*z^2 =
      branch (algebraMap A F t) (algebraMap A F (↑u*t^n))) :
    IsSquare (residue A (u : A)) := by
  have ht0 : residue A t = 0 := (uniformizer_dvd_iff ht).mp dvd_rfl
  have hb : y^2 - algebraMap A F t*z^2 = algebraMap A F (branch t (↑u*t^n)) := by
    simpa only [branch, map_mul, map_sub, map_pow] using h
  clear h
  cases n with
  | zero =>
    simp only [pow_zero,mul_one] at hb
    have H := norm_leading_frac ht hi (a := branch t ↑u) 0 y z (by simpa using hb)
    apply unit_square_cancel (b := (residue A ↑u)^3)
      (pow_ne_zero 3 ((residue_ne_zero_iff_isUnit _).mpr u.isUnit))
    simp only [branch, map_mul, map_sub, map_pow, ht0, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at H
    convert H using 1
    ring
  | succ n =>
    let v : A := ↑u*t^n
    have he : (↑u : A)*t^(n+1) = t*v := by dsimp [v]; ring
    rw [he, branch_small] at hb
    have H := norm_leading_frac ht hi (a := ↑u * (t^2*v^3-1)*(t*v^3-1)) (n+4) y z (by
      rw [hb]
      congr 1
      dsimp [v]
      ring)
    simpa [ht0] using H

lemma unramified_at_pole {t i : A} (ht : Irreducible t) (hi : i^2 = -1)
    (n : ℕ) (u : Aˣ) (y z : F)
    (h : y^2 - algebraMap A F t*z^2 =
      branch (algebraMap A F t) (algebraMap A F (↑u*t^n))⁻¹) :
    IsSquare (residue A (u : A)) := by
  let a : A := ↑u*t^n
  let b := algebraMap A F a
  have he : (b^4*y)^2 - algebraMap A F t*(b^4*z)^2 =
      algebraMap A F ((↑u * (1-t*a^3) * (1-t^2*a^3))*t^n) := by
    calc
      _ = b^8 * (y^2 - algebraMap A F t*z^2) := by ring
      _ = _ := by
        rw [h, branch_large]
        simp only [map_mul, map_pow, map_sub, map_one, b, a]
        ring
  have ht0 : residue A t = 0 := (uniformizer_dvd_iff ht).mp dvd_rfl
  simpa [ht0] using norm_leading_frac ht hi n _ _ he

omit [IsDomain A] [IsDiscreteValuationRing A] in
lemma nonsquare_uniformizer [IsIntegrallyClosed A] (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    {p : A} (hp : Irreducible p) : ¬IsSquare (algebraMap A F p) := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_sq
  have hI : IsIntegral A (y^2) := by rw [← hy]; exact isIntegral_algebraMap
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hI
  exact hp.not_isSquare ((isSquare_iff_exists_sq _).mpr ⟨z,
    IsFractionRing.injective A F (by rw [map_pow, hy])⟩)

lemma norm_odd {p t a : A} (hp : Irreducible p) (ha : IsUnit a)
    (n : ℕ) (y z : A) (h : y^2 - t*z^2 = a*p^(2*n+1)) :
    IsSquare (residue A t) := by
  by_contra ht
  have hp0 : residue A p = 0 := (uniformizer_dvd_iff hp).mp dvd_rfl
  induction n generalizing y z with
  | _ =>
    have h₁ := congrArg (residue A) h
    simp only [map_sub, map_pow, map_mul, hp0, zero_pow (Nat.succ_ne_zero _),
      mul_zero, sub_eq_zero] at h₁
    have hz : residue A z = 0 := by
      by_contra hne
      apply ht
      exact unit_square_cancel hne ((isSquare_iff_exists_sq _).mpr ⟨_, h₁.symm⟩)
    have hy : residue A y = 0 := by
      rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at h₁
      exact sq_eq_zero_iff.mp h₁
    obtain ⟨v,rfl⟩ := (uniformizer_dvd_iff hp).mpr hy
    obtain ⟨w,rfl⟩ := (uniformizer_dvd_iff hp).mpr hz
    first
    | rename_i n ih
      apply ih v w
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      linear_combination h
    | have he : a = p*(v^2 - t*w^2) := by
        apply mul_left_cancel₀ hp.ne_zero
        linear_combination -h
      exact hp.not_isUnit (isUnit_of_dvd_unit ⟨_,he⟩ ha)

lemma norm_odd_frac {p t a : A} (hp : Irreducible p) (ha : IsUnit a)
    (n : ℕ) (y z : F)
    (h : y^2 - algebraMap A F t*z^2 = algebraMap A F (a*p^(2*n+1))) :
    IsSquare (residue A t) := by
  obtain ⟨b,c,d,hb,hc⟩ := IsLocalization.surj₂ (nonZeroDivisors A) F y z
  obtain ⟨m,u,hu⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero d.property) hp
  apply norm_odd (t := t) hp (ha.mul (u.isUnit.pow 2)) (n+m) b c
  apply IsFractionRing.injective A F
  simp only [map_sub, map_pow, map_mul, ← hb, ← hc, hu]
  rw [map_mul, map_pow] at h
  linear_combination ((algebraMap A F ↑u)*(algebraMap A F p)^m)^2 * h

/-- 水平除子上，若 x 有奇数阶零点或极点，t 在剩余域中是平方。 -/
lemma unramified_horizontal {p t : A} (hp : Irreducible p) (ht : IsUnit t)
    (n : ℕ) (u : Aˣ) (y z : F) (pole : Bool)
    (h : y^2 - algebraMap A F t*z^2 =
      branch (algebraMap A F t)
        (if pole then (algebraMap A F (↑u*p^(2*n+1)))⁻¹
        else algebraMap A F (↑u*p^(2*n+1)))) :
    IsSquare (residue A t) := by
  let a := (↑u : A)*p^(2*n+1)
  have ha : residue A a = 0 := by
    rw [← uniformizer_dvd_iff hp]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hu := (residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have ht' := (residue_ne_zero_iff_isUnit _).mpr ht
  cases pole with
  | false =>
    have hb : IsUnit ((↑u : A)*(a^3-t)*(a^3-t^2)) := by
      rw [← residue_ne_zero_iff_isUnit]
      simp [ha,ht',hu]
    apply norm_odd_frac (t := t) hp hb n y z
    rw [h]
    simp only [Bool.false_eq_true, if_false, branch, map_mul, map_pow, map_sub, a]
    ring
  | true =>
    have hb : IsUnit ((↑u : A)*(1-t*a^3)*(1-t^2*a^3)) := by
      rw [← residue_ne_zero_iff_isUnit]
      simp [ha,hu]
    let b := algebraMap A F a
    apply norm_odd_frac (t := t) hp hb n (b^4*y) (b^4*z)
    calc
      _ = b^8*(y^2 - algebraMap A F t*z^2) := by ring
      _ = _ := by
        rw [h, if_pos rfl, branch_large]
        simp only [b, a, map_mul, map_pow, map_sub, map_one]
        ring

end DVR

section Ramified
open PowerSeries

variable {k : Type*} [Field k] [CharZero k]

lemma sqrt_one (f : PowerSeries k) (h : constantCoeff f = 1) : IsSquare f := by
  let I : Ideal (PowerSeries k) := Ideal.span {X}
  let P : Polynomial (PowerSeries k) := Polynomial.X^2 - Polynomial.C f
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C f (by decide)
  have he : P.eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [P,h]
  have hd : IsUnit (Ideal.Quotient.mk I (P.derivative.eval 1)) := by
    apply IsUnit.map
    rw [isUnit_iff_constantCoeff]
    norm_num [P, map_ofNat]
  obtain ⟨r, hr, _⟩ := HenselianRing.is_henselian (I := I) P hP 1 he hd
  rw [isSquare_iff_exists_sq]
  exact ⟨r, (sub_eq_zero.mp (by simpa [Polynomial.IsRoot, P] using hr : r^2 - f = 0)).symm⟩

/-- 测试弧取 x=s、t=u s²，其中 u 可以是剩余域中的任意非零元。 -/
lemma point_over_double (u : k) (hu : u ≠ 0) :
    ∃ z : PowerSeries k, 0^2 - (X^2*C u)*z^2 = branch (X^2*C u) X := by
  let a : PowerSeries k := C u
  let f : PowerSeries k := (1-X*C u⁻¹)*(1-X*a^2)
  obtain ⟨r, hr⟩ := (sqrt_one f (by simp [f])).exists_sq
  refine ⟨X^2*r, ?_⟩
  have e : C u*(1-X*C u⁻¹) = C u-X := by
    rw [mul_sub, mul_one, mul_left_comm, ← map_mul, mul_inv_cancel₀ hu, map_one, mul_one]
  rw [branch_double, mul_pow (X^2) r, ← hr]
  dsimp [f, a]
  linear_combination -(X : PowerSeries k)^6*(1-X*C u^2)*e

omit [CharZero k] in
lemma ramified_at_double (u : k) (hu : ¬ IsSquare u)
    {F : Type*} [Field F] [Algebra (PowerSeries k) F] [IsFractionRing (PowerSeries k) F]
    (y z : F) :
    y^2 - algebraMap (PowerSeries k) F (X^2*C u)*z^2 ≠ algebraMap (PowerSeries k) F X := by
  intro h
  have H : IsSquare (residue (PowerSeries k) (C u)) := by
    apply norm_odd_frac (p := X) X_irreducible (isUnit_one) 0 y
      (algebraMap (PowerSeries k) F X*z)
    rw [map_mul, map_pow] at h
    simp only [mul_pow, mul_zero, zero_add, pow_one, one_mul]
    linear_combination h
  apply hu
  have h' : IsSquare (constantCoeff (C u)) := H.map (residueFieldOfPowerSeries (k := k))
  simpa using h'

end Ramified

noncomputable section
namespace Reciprocity
open Polynomial
variable {E : Type} [Field E]

def SquareOn (a g : Polynomial E) : Prop :=
  ∀ p : Polynomial E, p.Monic → Irreducible p → p ∣ a → ∃ h, p ∣ g - h^2

lemma res_raise {a : Polynomial E} (ha : a.Monic) (g : Polynomial E)
    (n : ℕ) (hn : g.natDegree ≤ n) :
    resultant a g a.natDegree n = resultant a g := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, ha.coeff_natDegree, one_pow, one_mul]

lemma res_mul {a : Polynomial E} (ha : a.Monic) (g h : Polynomial E) :
    resultant a (g*h) = resultant a g * resultant a h := by
  rw [← res_raise ha (g*h) _ natDegree_mul_le, resultant_mul_right _ _ _ _ le_rfl]

lemma res_mod {a : Polynomial E} (ha : a.Monic) (g h : Polynomial E) (hd : a ∣ g-h) :
    resultant a g = resultant a h := by
  obtain ⟨q,hq⟩ := hd
  let n := g.natDegree + h.natDegree + (q.natDegree + a.natDegree)
  rw [← res_raise ha g n (by unfold n; omega), ← res_raise ha h n (by unfold n; omega)]
  have hh : g = h + a*q := by linear_combination hq
  rw [hh, resultant_add_mul_right _ _ _ _ _ (by unfold n; omega) le_rfl]

lemma square_resultant (a g : Polynomial E) (ha : a.Monic) (h : SquareOn a g) :
    IsSquare (resultant a g) := by
  by_cases hu : IsUnit a
  · rw [ha.eq_one_of_isUnit hu]
    simp
  obtain ⟨p,hp,hpi,q,hq⟩ := exists_monic_irreducible_factor a hu
  have hqm := hp.of_mul_monic_left (hq ▸ ha : (p*q).Monic)
  obtain ⟨r,hr⟩ := h p hp hpi ⟨q,hq⟩
  have hs : SquareOn q g := fun d hdm hdi hd ↦ h d hdm hdi (by rw [hq]; exact dvd_mul_of_dvd_right hd _)
  have hl : q.natDegree < a.natDegree := by
    rw [hq,natDegree_mul hp.ne_zero hqm.ne_zero]
    exact Nat.lt_add_of_pos_left hpi.natDegree_pos
  rw [hq, natDegree_mul hp.ne_zero hqm.ne_zero, resultant_mul_left _ _ _ _ le_rfl]
  apply IsSquare.mul _ (square_resultant q g hqm hs)
  rw [res_mod hp g _ hr, sq, res_mul hp]
  exact IsSquare.mul_self _
termination_by a.natDegree

lemma res_three {a b c : Polynomial E} (ha : a.Monic) (r : E)
    (h : SquareOn a (C r * b * c)) :
    IsSquare (r^a.natDegree * resultant a b * resultant a c) := by
  have H := square_resultant _ _ ha h
  rw [res_mul ha, res_mul ha, resultant_C_right, natDegree_C, pow_zero, one_mul] at H
  exact H

lemma res_swap (hi : IsSquare (-1:E)) {r : E} {a b : Polynomial E}
    (h : IsSquare (r * resultant a b)) :
    IsSquare (r * resultant b a) := by
  rw [resultant_comm, mul_left_comm]
  exact (hi.pow _).mul h

lemma res_swap_mid (hi : IsSquare (-1:E)) {r s : E} {a b : Polynomial E}
    (h : IsSquare (r * resultant a b * s)) :
    IsSquare (r * resultant b a * s) := by
  rw [mul_right_comm]
  exact res_swap hi (by rwa [mul_right_comm] at h)

/-- t=uAB，x=vBC，A、B、C 两两互素。各有限素点的剩余类均平凡，
而 t 为偶数次、x 为奇数次时，首项 u 只能是平方。 -/
theorem leading_square (hi : IsSquare (-1:E)) {u v : E}
    (hv : v ≠ 0) (a b c : Polynomial E) (ha : a.Monic) (hb : b.Monic) (hc : c.Monic)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (ht : Even (a.natDegree + b.natDegree)) (hx : Odd (b.natDegree + c.natDegree))
    (h₁ : SquareOn a (C v * b * c)) (h₂ : SquareOn b (C (u*v) * a * c))
    (h₃ : SquareOn c (C u * a * b)) : IsSquare u := by
  have ha' := res_three ha v h₁
  have hb' := res_swap_mid hi (res_three hb (u*v) h₂)
  have hc' := res_swap hi (res_swap_mid hi (res_three hc u h₃))
  have h := (ha'.mul hb').mul hc'
  obtain ⟨m,hm⟩ := ht
  obtain ⟨n,hn⟩ := hx
  let d := v^m * resultant a b * resultant a c * resultant b c
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv)
    (resultant_ne_zero a b hab)) (resultant_ne_zero a c hac)) (resultant_ne_zero b c hbc)
  by_cases hu : u = 0
  · rw [hu]; exact ⟨0, by simp⟩
  apply unit_square_cancel (mul_ne_zero (pow_ne_zero n hu) hd)
  convert! h using 1
  unfold d
  rw [mul_pow u v]
  have hv' : v^(a.natDegree + b.natDegree) = (v^m)^2 := by rw [hm,pow_add,sq]
  have hu' : u^(b.natDegree + c.natDegree) = (u^n)^2 * u := by rw [hn,pow_succ,mul_comm 2,pow_mul]
  rw [pow_add] at hv' hu'
  linear_combination
    -(resultant a b * resultant a c * resultant b c)^2 *
      ((v^m)^2 * hu' + (u^b.natDegree * u^c.natDegree) * hv')

lemma strip_squares (f : Polynomial E) (hf : f.Monic) :
    ∃ a r : Polynomial E, a.Monic ∧ r.Monic ∧ Squarefree a ∧ f = a*r^2 := by
  classical
  by_cases hs : Squarefree f
  · exact ⟨f,1,hf,monic_one,hs,by simp⟩
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hf.ne_zero] at hs
  push Not at hs
  obtain ⟨p,hp,hpd⟩ := hs
  let q := normalize p
  have hq : q.Monic := monic_normalize hp.ne_zero
  have hqi : Irreducible q := (normalize_associated p).irreducible_iff.mpr hp
  have hd : q^2 ∣ f := by
    rw [sq]
    exact (mul_dvd_mul (normalize_dvd_iff.mpr dvd_rfl) (normalize_dvd_iff.mpr dvd_rfl)).trans hpd
  obtain ⟨b,hb⟩ := hd
  have hm := (hq.pow 2).of_mul_monic_left (hb ▸ hf : (q^2*b).Monic)
  have hl : b.natDegree < f.natDegree := by
    rw [hb, natDegree_mul (hq.pow 2).ne_zero hm.ne_zero,natDegree_pow]
    have := hqi.natDegree_pos
    omega
  obtain ⟨a,r,ha,hr,hs',he⟩ := strip_squares b hm
  exact ⟨a,q*r,ha,hq.mul hr,hs',by rw [hb,he]; ring⟩
termination_by f.natDegree

lemma split_pair (f g : Polynomial E) (hf : f.Monic) (hg : g.Monic) :
    ∃ a b c r s : Polynomial E,
      a.Monic ∧ b.Monic ∧ c.Monic ∧ r.Monic ∧ s.Monic ∧
      IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c ∧
      Squarefree a ∧ Squarefree b ∧ Squarefree c ∧
      f = a*b*r^2 ∧ g = b*c*s^2 := by
  classical
  obtain ⟨m,r,hm,hr,hm',ef⟩ := strip_squares f hf
  obtain ⟨n,s,hn,hs,hn',eg⟩ := strip_squares g hg
  let b := GCDMonoid.gcd m n
  obtain ⟨a,ha⟩ : b ∣ m := gcd_dvd_left m n
  obtain ⟨c,hc⟩ : b ∣ n := gcd_dvd_right m n
  have hb : b ≠ 0 := fun h ↦ hm.ne_zero (by rw [ha,h,zero_mul])
  have hbm : b.Monic := (normalize_eq_self_iff_monic hb).mp (normalize_gcd _ _)
  have ham := hbm.of_mul_monic_left (ha ▸ hm : (b*a).Monic)
  have hcm := hbm.of_mul_monic_left (hc ▸ hn : (b*c).Monic)
  have hac : IsRelPrime a c := by
    intro d hd he
    have hdb : b*d ∣ b := dvd_gcd (by rw [ha]; exact mul_dvd_mul_left _ hd)
      (by rw [hc]; exact mul_dvd_mul_left _ he)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hb).mp (by rwa [mul_one]))
  rw [ha,squarefree_mul_iff] at hm'
  rw [hc,squarefree_mul_iff] at hn'
  exact ⟨a,b,c,r,s,ham,hbm,hcm,hr,hs,hm'.1.symm.isCoprime,hac.isCoprime,
    hn'.1.isCoprime,hm'.2.2,hm'.2.1,hn'.2.2,by rw [ef,ha,mul_comm a b],by rw [eg,hc]⟩

/-- 若第一个多项式的阶是奇数而第二个是偶数，则后者去掉平方因子
后的剩余类应为平方。 -/
def OddEven (f g : Polynomial E) : Prop :=
  ∀ p : Polynomial E, p.Monic → Irreducible p →
    ∀ a r b s : Polynomial E, f = p*a*r^2 → g = b*s^2 → ¬p ∣ a → ¬p ∣ b →
      ∃ h, p ∣ b-h^2

lemma OddEven.res {u : E} {a d r b s : Polynomial E} (h : OddEven (C u * (a*d*r^2)) (b*s^2))
    (hu : u ≠ 0) (hs : Squarefree a) (hd : IsCoprime a d) (hb : IsCoprime a b) :
    SquareOn a b := by
  intro p hp hpi ha
  obtain ⟨e,he⟩ := ha
  have ha : p ∣ a := ⟨_,he⟩
  refine h p hp hpi (C u*e*d) r b s (by rw [he]; ring) rfl ?_ ?_
  · intro hpd
    have hnd : ¬ p ∣ d := fun h' ↦ hpi.not_isUnit (hd.isRelPrime ha h')
    have hnu : ¬ p ∣ C u := fun h' ↦ hpi.not_isUnit (isUnit_of_dvd_unit h'
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)))
    have hpe := (hpi.prime.dvd_or_dvd ((hpi.prime.dvd_or_dvd hpd).resolve_right hnd)).resolve_left hnu
    exact hpi.not_isUnit (hs p (by rw [he]; exact mul_dvd_mul_left _ hpe))
  · exact fun h' ↦ hpi.not_isUnit (hb.isRelPrime ha h')

lemma coprime_scaled {a b c : Polynomial E} {u : E} (hu : u ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) : IsCoprime a (C u * b * c) := by
  apply IsCoprime.mul_right _ hac
  exact (isCoprime_mul_unit_left_right (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)) _ _).mpr hab

theorem odd_even_reciprocity (hi : IsSquare (-1:E)) {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {f g : Polynomial E} (hf : f.Monic) (hg : g.Monic)
    (hfe : Even f.natDegree) (hgo : Odd g.natDegree)
    (hfg : OddEven (C u*f) (C v*g)) (hgf : OddEven (C v*g) (C u*f))
    (hboth : OddEven (C u*f) ((C u*f)*(C v*g))) : IsSquare u := by
  obtain ⟨a,b,c,r,s,ha,hb,hc,hr,hs,hab,hac,hbc,hsa,hsb,hsc,hf',hg'⟩ := split_pair f g hf hg
  rw [hf', natDegree_mul (ha.mul hb).ne_zero (hr.pow 2).ne_zero,
    natDegree_mul ha.ne_zero hb.ne_zero, natDegree_pow, Nat.even_iff] at hfe
  rw [hg', natDegree_mul (hb.mul hc).ne_zero (hs.pow 2).ne_zero,
    natDegree_mul hb.ne_zero hc.ne_zero, natDegree_pow, Nat.odd_iff] at hgo
  rw [hf',hg'] at hfg hgf hboth
  apply leading_square hi hv a b c ha hb hc hab hac hbc
  · rw [Nat.even_iff]; omega
  · rw [Nat.odd_iff]; omega
  · apply OddEven.res (u := u) (r := r) (s := s) _ hu hsa hab (coprime_scaled hv hab hac)
    convert hfg using 1
    ring
  · apply OddEven.res (u := u) (r := r) (s := b*r*s) _ hu hsb hab.symm
      (coprime_scaled (mul_ne_zero hu hv) hab.symm hbc)
    convert hboth using 1 <;> try rw [map_mul]
    all_goals ring
  · apply OddEven.res (u := v) (r := s) (s := r) _ hv hsc hbc.symm
      (coprime_scaled hu hac.symm hbc.symm)
    convert hgf using 1 <;> ring

end Reciprocity

section Geometry
open Polynomial

variable {k : Type} [Field k] [CharZero k]

def cubicPair (a b : k) : Polynomial k :=
  X * (X^3 - C a) * (X^3 - C b)

lemma separable_cubicPair {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (cubicPair a b).Separable := by
  have H (c : k) (hc : c ≠ 0) : IsCoprime (X : Polynomial k) (X^3-C c) := by
    refine ⟨C c⁻¹ * X^2, - C c⁻¹, ?_⟩
    have he : C c⁻¹ * C c = (1 : Polynomial k) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    linear_combination he
  unfold cubicPair
  apply Separable.mul (Separable.mul separable_X (separable_X_pow_sub_C a (by norm_num) ha)
    (H _ ha)) (separable_X_pow_sub_C b (by norm_num) hb)
  apply IsCoprime.mul_left (H _ hb)
  refine ⟨C (b-a)⁻¹,-C (b-a)⁻¹,?_⟩
  have he : C (b-a)⁻¹ * (C b - C a) = (1 : Polynomial k) := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
  linear_combination he

variable {T : Type} [CommRing T] [Algebra k T]

lemma correct_equation {x y z t : T} {P : Polynomial k} (hp : P.Separable)
    (I : Ideal T) (hI : I^2 = ⊥) (he : y^2-t*z^2-aeval x P ∈ I) :
    ∃ a b c : T, a ∈ I ∧ b ∈ I ∧ c ∈ I ∧
      (y+b)^2-t*(z+c)^2-aeval (x+a) P = 0 := by
  obtain ⟨U,V,h⟩ := (separable_def' _).mp hp
  let e := y^2-t*z^2-aeval x P
  let u := aeval x U
  let v := aeval x V
  let f := aeval x P
  let g := aeval x (derivative P)
  let r := algebraMap k T (2⁻¹)
  have hr : 2*r = 1 := by
    simpa only [r, map_mul, map_ofNat, map_one] using congrArg (algebraMap k T)
      (mul_inv_cancel₀ (by norm_num : (2:k) ≠ 0))
  have hbez : u*f + v*g = 1 := by
    simpa only [u,v,f,g,map_add,map_mul,map_one] using congrArg (aeval x) h
  have heq : y^2-t*z^2-f = e := rfl
  have he2 : e^2 = 0 := hI.le (Ideal.pow_mem_pow he 2)
  refine ⟨v*e, (-r*u*y)*e, (-r*u*z)*e, I.mul_mem_left _ he,
    I.mul_mem_left _ he, I.mul_mem_left _ he, ?_⟩
  rw [aeval_add_of_sq_eq_zero _ _ _ (by rw [mul_pow, he2, mul_zero])]
  change (y + -r*u*y*e)^2-t*(z + -r*u*z*e)^2-(f+g*(v*e)) = 0
  have eh : u*(y^2-t*z^2)*e + v*g*e = e := by
    linear_combination u*e*heq + e*hbez + u*he2
  linear_combination heq - eh - u*(y^2-t*z^2)*e*hr + r^2*u^2*(y^2-t*z^2)*he2

end Geometry

open OMA.S_mo_427324 PowerSeries

abbrev ArcField := RatFunc ℂ
abbrev D := PowerSeries ArcField

def arcUnit : ArcField := algebraMap (Polynomial ℂ) ArcField Polynomial.X

lemma arcUnit_nonsquare : ¬ IsSquare arcUnit :=
  nonsquare_uniformizer ArcField Polynomial.irreducible_X

lemma arcUnit_ne_zero : arcUnit ≠ 0 := by
  intro h
  exact arcUnit_nonsquare (by rw [h]; exact ⟨0,by simp⟩)

abbrev L := LaurentSeries ArcField

private lemma local_field (k : Type) [Field k] : IsLocalRing k := inferInstance
local instance : IsLocalRing L := local_field L

def parameter : K := algebraMap R K X

lemma parameter_nonsquare : ¬ IsSquare parameter :=
  nonsquare_uniformizer K X_irreducible

lemma parameter_ne_zero : parameter ≠ 0 := by
  intro h
  exact parameter_nonsquare (by rw [h]; exact ⟨0,by simp⟩)

def baseArc : R →+* D :=
  (substAlgHom (R := ℂ) (HasSubst.of_constantCoeff_zero'
    (show constantCoeff ((X : D)^2*C arcUnit) = 0 by simp))).toRingHom

lemma baseArc_X : baseArc X = X^2*C arcUnit :=
  substAlgHom_X _

lemma baseArc_injective : Function.Injective baseArc := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  by_contra hn
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible hn X_irreducible
  rw [map_mul, map_pow, baseArc_X] at hr
  exact (mul_ne_zero (u.isUnit.map baseArc).ne_zero
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (by simpa using arcUnit_ne_zero)))) hr

def genericArc : K →+* L :=
  IsFractionRing.lift (K := K) (L := L) (g := (algebraMap D L).comp baseArc)
    ((IsFractionRing.injective D L).comp baseArc_injective)

@[simp] lemma genericArc_map (a : R) :
    genericArc (algebraMap R K a) = algebraMap D L (baseArc a) := by
  unfold genericArc
  rw [IsFractionRing.lift_algebraMap]; rfl

def s : L := algebraMap D L X

lemma s_ne_zero : s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D L)).mpr X_ne_zero

/-- 同一条测试弧给出范数方程的解，但 x=s 本身不是范数。 -/
theorem test_arc :
    (∃ y z : L, y^2 - genericArc parameter*z^2 = branch (genericArc parameter) s) ∧
    (∀ y z : L, y^2 - genericArc parameter*z^2 ≠ s) := by
  rw [parameter, genericArc_map, baseArc_X]
  constructor
  · obtain ⟨z,hz⟩ := point_over_double arcUnit arcUnit_ne_zero
    exact ⟨0, algebraMap D L z, by
      simpa only [s, branch, map_sub, map_pow, map_mul, map_zero] using
        congrArg (algebraMap D L) hz⟩
  · exact ramified_at_double (F := L) arcUnit arcUnit_nonsquare

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

abbrev arcSpec := Spec (CommRingCat.of D)
abbrev fieldSpec := Spec (CommRingCat.of L)

def arcToBase : arcSpec ⟶ Base := Spec.map (CommRingCat.ofHom baseArc)
def fieldToGeneric : fieldSpec ⟶ GenericPoint := Spec.map (CommRingCat.ofHom genericArc)
def fieldToArc : fieldSpec ⟶ arcSpec := Spec.map (CommRingCat.ofHom (algebraMap D L))

lemma arc_square : fieldToGeneric ≫ genericInclusion = fieldToArc ≫ arcToBase := by
  unfold fieldToGeneric genericInclusion fieldToArc arcToBase
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext genericArc_map)

/-- 模型的泛纤维同构把弧的泛点送入模型，固有性给出整条弧的延拓。 -/
lemma lift_to_model {V M : Scheme} (f : V ⟶ GenericPoint) (π : M ⟶ Base)
    (hp : IsProper π) (e : pullback π genericInclusion ≅ V)
    (he : e.hom ≫ f = pullback.snd π genericInclusion)
    (q : fieldSpec ⟶ V) (hq : q ≫ f = fieldToGeneric) :
    ∃ l : arcSpec ⟶ M, l ≫ π = arcToBase ∧
      fieldToArc ≫ l = q ≫ e.inv ≫ pullback.fst π genericInclusion := by
  have h : CommSq (q ≫ e.inv ≫ pullback.fst π genericInclusion) fieldToArc π arcToBase := by
    constructor
    rw [Category.assoc, Category.assoc, pullback.condition,
      ← he, ← Category.assoc e.inv, e.inv_hom_id_assoc, ← Category.assoc, hq, arc_square]
  rw [IsProper.eq_valuativeCriterion] at hp
  have hc : ValuativeCriterion π := hp.1.1.1
  obtain ⟨l,hl,hr⟩ := (hc.existence { R := D, K := L, commSq := h, .. }).exists_lift
  exact ⟨l,hr,hl⟩

lemma lift_stalk {B : CommRingCat} [IsLocalRing B] {M : Scheme} (x : M)
    (f : Spec B ⟶ M) (h : f (closedPoint B) = x) :
    ∃ g : Spec B ⟶ Spec (M.presheaf.stalk x), g ≫ M.fromSpecStalk x = f := by
  subst x
  exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩

lemma special_factor {A : CommRingCat} (b : CommRingCat.of R ⟶ A)
    {B : CommRingCat} (q : A ⟶ B) (hq : q (b (X : R)) = 0) :
    ∃ c : Spec B ⟶ SpecialPoint,
      Spec.map q ≫ Spec.map b = c ≫ specialInclusion := by
  refine ⟨Spec.map (CommRingCat.ofHom ((q.hom.comp b.hom).comp (C (R := ℂ)))), ?_⟩
  unfold specialInclusion
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
  change (q.hom.comp b.hom) a = (q.hom.comp b.hom) (C (constantCoeff a))
  obtain ⟨w,hw⟩ := X_dvd_iff.mpr
    (show constantCoeff (a - C (constantCoeff a)) = 0 by simp)
  rw [← sub_eq_zero, ← map_sub, hw, map_mul, RingHom.comp_apply, hq, zero_mul]

lemma special_vanish {A B : CommRingCat} (b : CommRingCat.of R ⟶ A) (q : A ⟶ B)
    (c : Spec B ⟶ SpecialPoint) (hc : Spec.map q ≫ Spec.map b = c ≫ specialInclusion) :
    q (b (X : R)) = 0 := by
  obtain ⟨d,rfl⟩ := Spec.map_surjective c
  unfold specialInclusion at hc
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at hc
  change (b ≫ q) (X : R) = 0
  rw [hc, CommRingCat.comp_apply]
  change d.hom (constantCoeff (X : R)) = 0
  rw [constantCoeff_X, map_zero]

lemma radical_in_stalk {M : Scheme} (π : M ⟶ Base) (x : M)
    (hr : AlgebraicGeometry.IsReduced (pullback π specialInclusion))
    (b : CommRingCat.of R ⟶ M.presheaf.stalk x)
    (hb : Spec.map b = M.fromSpecStalk x ≫ π) :
    (Ideal.span {b (X : R)}).IsRadical := by
  let A := M.presheaf.stalk x
  let I : Ideal A := Ideal.span {b (X : R)}
  change I.IsRadical
  by_cases hi : I = ⊤
  · rw [hi]; exact le_top
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  let B := CommRingCat.of (A ⧸ I)
  let q : A ⟶ B := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsLocalRing B := IsLocalRing.of_surjective' q.hom Ideal.Quotient.mk_surjective
  have : IsLocalHom q.hom := IsLocalHom.of_surjective q.hom Ideal.Quotient.mk_surjective
  have hq : q (b (X : R)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨c,hc⟩ := special_factor b q hq
  rw [hb, ← Category.assoc] at hc
  let j := pullback.lift _ _ hc
  let Z := pullback π specialInclusion
  let p := pullback.fst π specialInclusion
  let z := j (closedPoint B)
  have hj : j ≫ p = Spec.map q ≫ M.fromSpecStalk x := pullback.lift_fst _ _ _
  have hz : (Z.fromSpecStalk z ≫ p) (closedPoint (Z.presheaf.stalk z)) = x := by
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint]
    dsimp only [z]
    erw [← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply, Spec_closedPoint,
      Scheme.fromSpecStalk_closedPoint]
  obtain ⟨g,hg⟩ := lift_stalk x _ hz
  obtain ⟨w,rfl⟩ := Spec.map_surjective g
  have hw : w (b (X : R)) = 0 := by
    refine special_vanish b w (Z.fromSpecStalk z ≫ pullback.snd π specialInclusion) ?_
    rw [hb, ← Category.assoc, hg, Category.assoc, Category.assoc, pullback.condition]
  have hfac : w ≫ Scheme.stalkClosedPointTo j = q := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← cancel_mono (M.fromSpecStalk x), Category.assoc, hg,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc, hj]
  intro a ha
  obtain ⟨n,hn⟩ := ha
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hn
  have hz' : w a = 0 := by
    apply IsNilpotent.eq_zero
    exact ⟨n, by rw [← map_pow, hu, map_mul, hw, zero_mul]⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show q a = 0 by
    rw [← hfac, CommRingCat.comp_apply, hz', map_zero])

/-- 在弧的泛点处局部化后，局部环带有自然的 K 代数结构。 -/
lemma generic_localization {A : Type} [CommRing A] (b : R →+* A) (v : A →+* D)
    (hv : v.comp b = baseArc) :
    ∃ (j : K →+* Localization.AtPrime (RingHom.ker v))
      (w : Localization.AtPrime (RingHom.ker v) →+* L), IsLocalHom w ∧
      (∀ r : R, j (algebraMap R K r) =
        algebraMap A (Localization.AtPrime (RingHom.ker v)) (b r)) ∧
      (∀ a : A, w (algebraMap A _ a) = algebraMap D L (v a)) ∧ w.comp j = genericArc := by
  let P := RingHom.ker v
  let B := Localization.AtPrime P
  let i := algebraMap A B
  have hm : ∀ r : nonZeroDivisors R, IsUnit ((i.comp b) r) := by
    intro r
    apply (IsLocalization.AtPrime.isUnit_to_map_iff B P (b r)).mpr
    change v (b r) ≠ 0
    rw [← RingHom.comp_apply, hv]
    exact (map_ne_zero_iff _ baseArc_injective).mpr (nonZeroDivisors.ne_zero r.property)
  have hn : ∀ a : P.primeCompl, IsUnit (((algebraMap D L).comp v) a) := by
    intro a
    exact IsLocalization.map_units L (⟨v a, mem_nonZeroDivisors_of_ne_zero a.property⟩ : nonZeroDivisors D)
  let j : K →+* B := IsLocalization.lift (g := i.comp b) hm
  let w : B →+* L := IsLocalization.lift (g := (algebraMap D L).comp v) hn
  have hj (r : R) : j (algebraMap R K r) = i (b r) := IsLocalization.lift_eq hm _
  have hw (a : A) : w (i a) = algebraMap D L (v a) := IsLocalization.lift_eq hn _
  refine ⟨j,w,?_,hj,hw,?_⟩
  · constructor
    intro x hx
    obtain ⟨r,d,rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
    apply (IsLocalization.AtPrime.isUnit_mk'_iff B P r d).mpr
    change v r ≠ 0
    intro hr
    apply hx.ne_zero
    unfold w
    rw [IsLocalization.lift_mk', RingHom.comp_apply, hr, map_zero, zero_mul]
  · apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply RingHom.ext; intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, hj, hw, ← RingHom.comp_apply v b, hv,
      RingHom.comp_apply, genericArc_map]

lemma local_point {V M : Scheme} (f : V ⟶ GenericPoint) (π : M ⟶ Base)
    (e : pullback π genericInclusion ≅ V)
    (he : e.hom ≫ f = pullback.snd π genericInclusion)
    (q : fieldSpec ⟶ V) (hs : q ≫ f = fieldToGeneric)
    (l : arcSpec ⟶ M) (h₁ : l ≫ π = arcToBase)
    (h₂ : fieldToArc ≫ l = q ≫ e.inv ≫ pullback.fst π genericInclusion)
    (hr : AlgebraicGeometry.IsReduced (pullback π specialInclusion))
    (hreg : ∀ x : M, IsRegularLocalRing (M.presheaf.stalk x)) :
    ∃ (A : CommRingCat) (_ : IsRegularLocalRing A) (b : R →+* A) (v : A →+* D),
      IsLocalHom v ∧ v.comp b = baseArc ∧ (Ideal.span {b (X : R)}).IsRadical ∧
      ∃ (j : K →+* Localization.AtPrime (RingHom.ker v))
        (w : Localization.AtPrime (RingHom.ker v) →+* L),
        IsLocalHom w ∧
        (∀ r : R, j (algebraMap R K r) =
          algebraMap A (Localization.AtPrime (RingHom.ker v)) (b r)) ∧
        (∀ a : A, w (algebraMap A _ a) = algebraMap D L (v a)) ∧
        ∃ d : Spec (.of (Localization.AtPrime (RingHom.ker v))) ⟶ V,
          d ≫ f = Spec.map (CommRingCat.ofHom j) ∧ Spec.map (CommRingCat.ofHom w) ≫ d = q := by
  let x := l (closedPoint D)
  let A := M.presheaf.stalk x
  let v : A ⟶ CommRingCat.of D := Scheme.stalkClosedPointTo l
  obtain ⟨b,hb⟩ := Spec.map_surjective (M.fromSpecStalk x ≫ π)
  have hv : v.hom.comp b.hom = baseArc := by
    suffices b ≫ v = CommRingCat.ofHom baseArc from congrArg CommRingCat.Hom.hom this
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc]
    exact (congrArg (· ≫ π) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk l)).trans h₁
  obtain ⟨j,w,hw,hj,hw',hwj⟩ := generic_localization b.hom v.hom hv
  refine ⟨A,hreg x,b.hom,v.hom,?_,hv,radical_in_stalk π x hr b hb,j,w,hw,hj,hw',?_⟩
  · exact Scheme.isLocalHom_stalkClosedPointTo' l
  let B := Localization.AtPrime (RingHom.ker v.hom)
  let i : A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let g := Spec.map i ≫ M.fromSpecStalk x
  let r := Spec.map (CommRingCat.ofHom j)
  let u := Spec.map (CommRingCat.ofHom w)
  have hg : g ≫ π = r ≫ genericInclusion := by
    unfold g r genericInclusion
    rw [Category.assoc, ← hb, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (hj a).symm))
  let k := pullback.lift g r hg
  refine ⟨k ≫ e.hom, by rw [Category.assoc, he]; exact pullback.lift_snd _ _ _, ?_⟩
  have hq : u ≫ k = q ≫ e.inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ← h₂]
      have hki : k ≫ pullback.fst π genericInclusion = g := pullback.lift_fst _ _ _
      rw [hki]
      have hcomp : u ≫ Spec.map i = fieldToArc ≫ Spec.map v := by
        unfold u fieldToArc
        rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hw'))
      unfold g
      rw [← Category.assoc,
        hcomp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    · have hks : k ≫ pullback.snd π genericInclusion = r := pullback.lift_snd _ _ _
      rw [Category.assoc, hks, Category.assoc, ← he, e.inv_hom_id_assoc]
      rw [hs]
      unfold u r fieldToGeneric
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hwj)
  rw [← Category.assoc, hq, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- 对包含 √(-1) 的离散赋值环，按 t 为单位或一致化元分开写出
二次符号 (t,x) 的无分歧条件。 -/
def ResiduesVanish {B : Type} [CommRing B] (t x : B) : Prop :=
  ∀ (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
    (F : Type) [Field F] [Algebra T F] [IsFractionRing T F]
    (g : B →+* F) (p a i : T), Irreducible p → i^2 = -1 → g t = algebraMap T F a →
    (∀ (n : ℕ) (u : Tˣ), a = p →
      (g x = algebraMap T F (↑u*p^n) ∨ g x = (algebraMap T F (↑u*p^n))⁻¹) →
      IsSquare (residue T (↑u))) ∧
    (∀ (n : ℕ) (u : Tˣ), IsUnit a →
      (g x = algebraMap T F (↑u*p^(2*n+1)) ∨ g x = (algebraMap T F (↑u*p^(2*n+1)))⁻¹) →
      IsSquare (residue T a))

lemma residues_of_equation {B : Type} [CommRing B] {t x y z : B}
    (h : y^2 - t*z^2 = branch t x) : ResiduesVanish t x := by
  intro T _ _ _ F _ _ _ g p a i hp hi ht
  have e := congrArg g h
  simp only [branch, map_sub, map_mul, map_pow, ht] at e
  change (g y)^2 - algebraMap T F a*(g z)^2 = branch (algebraMap T F a) (g x) at e
  constructor
  · rintro n u rfl (hx|hx)
    · rw [hx] at e
      exact unramified_at_simple hp hi n u _ _ e
    · rw [hx] at e
      exact unramified_at_pole hp hi n u _ _ e
  · rintro n u ha (hx|hx)
    · rw [hx] at e
      exact unramified_horizontal hp ha n u _ _ false e
    · rw [hx] at e
      exact unramified_horizontal hp ha n u _ _ true e

/-- 特化到本题测试弧所需的二次符号纯性命题。 -/
def SymbolSpecialization : Prop :=
  ∀ (A : CommRingCat) [IsRegularLocalRing A] (b : R →+* A) (v : A →+* D),
    IsLocalHom v → v.comp b = baseArc → (Ideal.span {b (X : R)}).IsRadical →
    ∀ (w : Localization.AtPrime (RingHom.ker v) →+* L), IsLocalHom w →
    (∀ a : A, w (algebraMap A _ a) = algebraMap D L (v a)) →
    ∀ x : Localization.AtPrime (RingHom.ker v),
      ResiduesVanish (algebraMap A _ (b (X : R))) x →
      w x = s → ∃ y z : L, y^2 - genericArc parameter * z^2 = w x

/-- 只要求紧化在选定点附近提供仿射坐标，并与局部环取值相容。 -/
def ConicChart : Prop :=
  ∃ (V : Scheme) (f : V ⟶ GenericPoint),
    Smooth f ∧ GeometricallyIntegral f ∧ OMA.S_mo_427324.IsProjective f ∧
    IsRationallyConnected f ∧
    ∀ y z : L, y^2 - genericArc parameter*z^2 = branch (genericArc parameter) s →
      ∃ q : fieldSpec ⟶ V, q ≫ f = fieldToGeneric ∧
        ∀ (B : Type) [CommRing B] [IsLocalRing B] (j : K →+* B) (w : B →+* L),
          IsLocalHom w → ∀ d : Spec (.of B) ⟶ V, d ≫ f = Spec.map (CommRingCat.ofHom j) →
          Spec.map (CommRingCat.ofHom w) ≫ d = q →
          ∃ x' y' z' : B, y'^2 - j parameter*z'^2 = branch (j parameter) x' ∧
            w x' = s ∧ w y' = y ∧ w z' = z

theorem disproof_of_chart_and_specialization
    (chart : ConicChart) (specialize : SymbolSpecialization) :
    ¬ (type_of% @OMA.S_mo_427324.main) := by
  intro h
  obtain ⟨V,f,hsm,hint,hproj,hrc,chart⟩ := chart
  obtain ⟨M,π,hp,hreg,hr,e,he⟩ := h V f hsm hint hproj hrc
  obtain ⟨y,z,hyz⟩ := test_arc.1
  obtain ⟨q,hq,hchart⟩ := chart y z hyz
  obtain ⟨l,hl₁,hl₂⟩ := lift_to_model f π hp e he q hq
  obtain ⟨A,hA,b,v,hv,hvb,hrad,j,w,hw,hj,hw',d,hd,hd'⟩ :=
    local_point f π e he q hq l hl₁ hl₂ hr hreg
  obtain ⟨x,Y,Z,hXYZ,hx,-,-⟩ := hchart _ j w hw d hd hd'
  have hres := residues_of_equation hXYZ
  rw [parameter, hj] at hres
  obtain ⟨c,d',hc⟩ := specialize A b v hv hvb hrad w hw hw' x hres hx
  exact test_arc.2 c d' (hc.trans hx)

end
end OMA.Conic427324

namespace OMA.Conic427324.Series
noncomputable section
open IsLocalRing MvPowerSeries
variable {σ k S : Type} [Finite σ] [Field k] [CommRing S]

omit [Finite σ] in
lemma vars_max : (MvPolynomial.idealOfVars σ k).IsMaximal := by
  have he : MvPolynomial.idealOfVars σ k =
      RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := k)) := by
    ext p
    rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
    rw [← pow_one (MvPolynomial.idealOfVars σ k),
      MvPolynomial.mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff]
  rw [he]
  exact RingHom.ker_isMaximal_of_surjective _ (fun x ↦ ⟨MvPolynomial.C x, by simp⟩)

lemma series_max :
    maximalIdeal (MvPowerSeries σ k) = Ideal.span (Set.range X) := by
  have hm : (MvPolynomial.idealOfVars σ k).IsMaximal := vars_max
  let e := (toAdicCompletionAlgEquiv σ k).toRingEquiv
  have ht : Ideal.map e (Ideal.span (Set.range X)) =
      (MvPolynomial.idealOfVars σ k).map (algebraMap ..) := by
    simp_rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    ext1
    simp [e, AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X, toAdicCompletion_coe]
  symm
  apply IsLocalRing.eq_maximalIdeal
  rw [← Ideal.isMaximal_map_iff_of_bijective e e.bijective, ht]
  exact AdicCompletion.isMaximal_map_of_le _ _ le_rfl (MvPolynomial.idealOfVars_fg σ k)

variable (I : Ideal S) [IsAdicComplete I S] (φ : MvPolynomial σ k →+* S)
    (hφ : (MvPolynomial.idealOfVars σ k).map φ ≤ I)

include hφ in
lemma lift_exists : ∃ f : MvPowerSeries σ k →+* S, ∀ p : MvPolynomial σ k, f p = φ p := by
  let J := MvPolynomial.idealOfVars σ k
  have hd (n : ℕ) : J^n ≤ Ideal.comap φ (I^n) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hφ n
  let u (n : ℕ) := Ideal.Quotient.lift (J^n) ((Ideal.Quotient.mk (I^n)).comp φ)
    (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hd n h))
  let g (n : ℕ) := (u n).comp (truncTotalAlgHom σ k n).toRingHom
  have hg (n : ℕ) (p : MvPowerSeries σ k) :
      g n p = Ideal.Quotient.mk (I^n) (φ (truncTotal n p)) := rfl
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow I hmn).comp (g n) = g m := by
    intro m n hmn
    apply RingHom.ext; intro p
    rw [RingHom.comp_apply, hg, hg]
    change Ideal.Quotient.mk (I^m) _ = _
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    exact hd m (truncTotal_sub_truncTotal_mem_pow_idealOfVars hmn le_rfl p)
  refine ⟨IsAdicComplete.liftRingHom I g hcompat, ?_⟩
  intro p
  have eq : ∀ n : ℕ, Ideal.Quotient.mk (I^n)
      (IsAdicComplete.liftRingHom I g hcompat p) = Ideal.Quotient.mk (I^n) (φ p) := by
    intro n
    rw [IsAdicComplete.mk_liftRingHom]
    change u n (truncTotalAlgHom σ k n p) = _
    rw [show truncTotalAlgHom σ k n p = Ideal.Quotient.mk (J^n) p from
      (truncTotalAlgHom σ k n).commutes p]
    rfl
  exact congrFun (IsHausdorff.funext' (R := Unit) I
    (f := fun _ ↦ IsAdicComplete.liftRingHom I g hcompat p)
    (g := fun _ ↦ φ p) (fun n _ ↦ eq n)) ()

lemma series_dim :
    ringKrullDim (MvPowerSeries σ k) ≤ Nat.card σ := by
  apply (ringKrullDim_le_spanFinrank_maximalIdeal _).trans
  rw [series_max, Nat.cast_le]
  apply (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
  rw [← Set.image_univ, ← Set.ncard_univ]
  exact Set.ncard_image_le (Set.finite_univ)

variable [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S] [Algebra k S]

lemma formal_coordinates (a : σ → S)
    (hgen : Ideal.span (Set.range a) = maximalIdeal S)
    (hres : Function.Surjective ((residue S).comp (algebraMap k S)))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤ ringKrullDim S) :
    ∃ e : MvPowerSeries σ k ≃+* S, (∀ i : σ, e (X i) = a i) ∧
      ∀ c : k, e (C c) = algebraMap k S c := by
  let φ := (MvPolynomial.aeval a : MvPolynomial σ k →ₐ[k] S).toRingHom
  have hφ : (MvPolynomial.idealOfVars σ k).map φ = maximalIdeal S := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    simpa [φ, Function.comp_def] using hgen
  obtain ⟨g,hg⟩ := lift_exists _ φ hφ.le
  have hx (i : σ) : g (X i) = a i := by
    rw [← MvPolynomial.coe_X, hg]
    exact MvPolynomial.aeval_X _ _
  have hc (c : k) : g (C c) = algebraMap k S c := by
    rw [← MvPolynomial.coe_C, hg]
    exact MvPolynomial.aeval_C _ _
  have hmap : (maximalIdeal (MvPowerSeries σ k)).map g = maximalIdeal S := by
    rw [series_max, Ideal.map_span, ← Set.range_comp]
    simpa [Function.comp_def, hx] using hgen
  have hsurj : Function.Surjective g := by
    have : IsAdicComplete (maximalIdeal (MvPowerSeries σ k)) (MvPowerSeries σ k) := by
      rw [series_max]; infer_instance
    have : IsHausdorff ((maximalIdeal (MvPowerSeries σ k)).map g) S := by
      rw [hmap]; infer_instance
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal (MvPowerSeries σ k)) g
    rw [hmap]
    intro z
    obtain ⟨c,he⟩ := hres z
    exact ⟨C c, by rw [RingHom.comp_apply, hc]; exact he⟩
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro p hp
    by_contra h
    have hle := ringKrullDim_succ_le_of_surjective g hsurj (mem_nonZeroDivisors_of_ne_zero h) hp
    have hh := (add_le_add_left hdim 1).trans (hle.trans series_dim)
    exact (not_lt_of_ge hh) (ENat.WithBot.lt_add_one_iff.mpr le_rfl)
  exact ⟨RingEquiv.ofBijective g ⟨hinj,hsurj⟩,hx,hc⟩

section Completion
variable (A : Type) [CommRing A] [IsRegularLocalRing A]
abbrev Hat := AdicCompletion (maximalIdeal A) A

lemma dim_hat : ringKrullDim A ≤ ringKrullDim (Hat A) := by
  obtain ⟨l,hl,hlen⟩ := (maximalIdeal A).exists_ltSeries_length_eq_height
  have hlies : (maximalIdeal (Hat A)).LiesOver l.last.asIdeal := by
    rw [hl]; change (maximalIdeal (Hat A)).LiesOver (maximalIdeal A)
    exact ⟨(maximalIdeal_comap _).symm⟩
  obtain ⟨u,hu,-,-⟩ := Ideal.exists_ltSeries_of_hasGoingDown l (maximalIdeal (Hat A))
  rw [← maximalIdeal_height_eq_ringKrullDim, ← hlen, ← hu]
  exact Order.LTSeries.length_le_krullDim u

lemma hat_parameters :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → Hat A),
      Ideal.span (Set.range a) = maximalIdeal (Hat A) ∧
        (Nat.card ι : WithBot ℕ∞) ≤ ringKrullDim (Hat A) := by
  obtain ⟨t,ht,ht'⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal A).fg_of_isNoetherianRing
  let a : t → Hat A := fun x ↦ algebraMap A (Hat A) x.val
  have hgen : Ideal.span (Set.range a) = maximalIdeal (Hat A) := by
    rw [AdicCompletion.maximalIdeal_eq_map_of_fg (maximalIdeal A).fg_of_isNoetherianRing,
      ← congrArg (Ideal.map (algebraMap A (Hat A))) ht', Ideal.map_span]
    congr 1
    exact Set.range_comp (algebraMap A (Hat A)) (Subtype.val : t → A) |>.trans
      (by rw [Subtype.range_coe])
  have hdim : (Nat.card t : WithBot ℕ∞) ≤ ringKrullDim (Hat A) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ht,
      IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact dim_hat A
  exact ⟨t,inferInstance,a,hgen,hdim⟩
end Completion
end
end OMA.Conic427324.Series

namespace OMA.Conic427324.Series
noncomputable section
open IsLocalRing Polynomial
variable {A B k : Type} [CommRing A] [IsRegularLocalRing A] [CommRing B] [IsLocalRing B] [Field k]

lemma adjoin (v : A →+* B) [IsLocalHom v] (z : B) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (i : A →+* S) (w : S →+* B) (a : S), i.Flat ∧ IsLocalHom w ∧ w.comp i = v ∧ w a = z := by
  let f := eval₂RingHom v z
  let p := (maximalIdeal B).comap f
  have hp : p.comap C = maximalIdeal A := by
    rw [show p = _ from rfl, Ideal.comap_comap, show f.comp C = v by ext; simp [f],
      maximalIdeal_comap]
  let S := Localization.AtPrime p
  have : IsRegularLocalRing S :=
    isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal A p hp
  let j := algebraMap A[X] S
  have hi : RingHom.Flat (j.comp C) := by
    have hc : (C : A →+* A[X]).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
    exact hc.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S p.primeCompl))
  have hu (r : p.primeCompl) : IsUnit (f r) := by
    exact not_not.mp (show ¬ ¬ IsUnit (f r) from r.property)
  let w : S →+* B := IsLocalization.lift hu
  have hw (r : A[X]) : w (j r) = f r := IsLocalization.lift_eq hu _
  refine ⟨S,inferInstance,inferInstance,j.comp C,w,j X,hi,?_,?_,?_⟩
  · constructor
    intro x hx
    obtain ⟨r,d,rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    apply (IsLocalization.AtPrime.isUnit_mk'_iff S p r d).mpr
    change ¬ ¬ IsUnit (f r)
    rw [not_not]
    unfold w at hx
    rw [IsLocalization.lift_mk'] at hx
    exact isUnit_of_mul_isUnit_left hx
  · exact RingHom.ext (fun a ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, hw]; simp [f])
  · rw [hw]; simp [f]

lemma coefficient_surjective (w : B →+* PowerSeries k) [IsLocalHom w] (j : k →+* B)
    (hj : w.comp j = PowerSeries.C) : Function.Surjective ((residue B).comp j) := by
  intro r
  obtain ⟨a,rfl⟩ := residue_surjective r
  refine ⟨PowerSeries.constantCoeff (w a), ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  rw [← maximalIdeal_comap w, Ideal.mem_comap]
  change ¬ IsUnit _
  rw [map_sub, ← RingHom.comp_apply, hj, PowerSeries.isUnit_iff_constantCoeff]
  simp

lemma supply_coefficients (v : A →+* PowerSeries (RatFunc k)) [IsLocalHom v]
    (c : k →+* A) (hc : v.comp c = PowerSeries.C.comp (algebraMap k (RatFunc k))) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (i : A →+* S) (w : S →+* PowerSeries (RatFunc k)) (j : RatFunc k →+* S),
      i.Flat ∧ IsLocalHom w ∧ w.comp i = v ∧ w.comp j = PowerSeries.C := by
  let d := algebraMap k[X] (RatFunc k)
  obtain ⟨S,_,_,i,w,a,hi,hw,hwi,ha⟩ := adjoin v (PowerSeries.C (d X))
  let φ := eval₂RingHom (i.comp c) a
  have hφ : w.comp φ = PowerSeries.C.comp d := by
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, φ, coe_eval₂RingHom, eval₂_C]
      rw [← RingHom.comp_apply w i, hwi, ← RingHom.comp_apply v c, hc]
      rfl
    · simp [φ,ha]
  have hu (x : nonZeroDivisors k[X]) : IsUnit (φ x) := by
    rw [← isUnit_map_iff w, ← RingHom.comp_apply, hφ, RingHom.comp_apply]
    apply IsUnit.map
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff d
      (IsFractionRing.injective k[X] _)).mpr (nonZeroDivisors.ne_zero x.property))
  let j : RatFunc k →+* S := IsLocalization.lift hu
  refine ⟨S,inferInstance,inferInstance,i,w,j,hi,hw,hwi,?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  rw [RingHom.comp_assoc, show j.comp d = φ from RingHom.ext (IsLocalization.lift_eq hu)]
  exact hφ

end
end OMA.Conic427324.Series

namespace OMA.Conic427324.Series
noncomputable section
open IsLocalRing PowerSeries
variable {A k S : Type} [CommRing A] [IsRegularLocalRing A] [Field k] [CommRing S] [IsLocalRing S]

lemma extend_arc (v : A →+* PowerSeries k) [IsLocalHom v] :
    ∃ w : AdicCompletion (maximalIdeal A) A →+* PowerSeries k,
      IsLocalHom w ∧ w.comp (algebraMap A _) = v := by
  let I := maximalIdeal A
  let J := maximalIdeal (PowerSeries k)
  have hd (n : ℕ) : I^n ≤ Ideal.comap v (J^n) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximalIdeal_le v) n
  let u (n : ℕ) := Ideal.Quotient.lift (I^n) ((Ideal.Quotient.mk (J^n)).comp v)
    (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hd n h))
  let f (n : ℕ) := (u n).comp (AdicCompletion.evalₐ I n).toRingHom
  have hf (n : ℕ) (a : AdicCompletion.AdicCauchySequence I A) :
      f n (AdicCompletion.mk I A a) = Ideal.Quotient.mk (J^n) (v (a.val n)) := by
    change u n (AdicCompletion.evalₐ I n (AdicCompletion.mk I A a)) = _
    rw [AdicCompletion.evalₐ_mk]; rfl
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow J hmn).comp (f n) = f m := by
    intro m n hmn
    apply RingHom.ext; intro a
    obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective I A a
    rw [RingHom.comp_apply, hf, hf]
    change Ideal.Quotient.mk (J^m) _ = _
    symm
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    apply hd
    simpa [SModEq.sub_mem] using (a.property hmn)
  have : IsAdicComplete J (PowerSeries k) := by
    unfold J; rw [X_irreducible.maximalIdeal_eq]; infer_instance
  let w := IsAdicComplete.liftRingHom J f hcompat
  have hw : w.comp (algebraMap A _) = v := by
    apply RingHom.ext; intro a
    have he (n : ℕ) : Ideal.Quotient.mk (J^n) (w (algebraMap A _ a)) =
        Ideal.Quotient.mk (J^n) (v a) := by
      unfold w; rw [IsAdicComplete.mk_liftRingHom]
      change u n (AdicCompletion.evalₐ I n (AdicCompletion.of I A a)) = _
      rw [AdicCompletion.evalₐ_of]; rfl
    exact congrFun (IsHausdorff.funext' (R := Unit) J (f := fun _ ↦ w (algebraMap A _ a))
      (g := fun _ ↦ v a) (fun n _ ↦ he n)) ()
  refine ⟨w,?_,hw⟩
  apply ((IsLocalRing.local_hom_TFAE w).out 0 2).mpr
  rw [AdicCompletion.maximalIdeal_eq_map_of_fg (maximalIdeal A).fg_of_isNoetherianRing,
    Ideal.map_map, hw]
  exact map_maximalIdeal_le v

lemma full_arc [IsAdicComplete (maximalIdeal S) S] (w : S →+* PowerSeries k) [IsLocalHom w]
    (j : k →+* S) (hj : w.comp j = C) (s : S) (hs : w s = X) :
    Function.Surjective w := by
  have he : (maximalIdeal S).map w = maximalIdeal (PowerSeries k) := by
    refine le_antisymm (map_maximalIdeal_le w) ?_
    rw [X_irreducible.maximalIdeal_eq]
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← hs]
    apply Ideal.mem_map_of_mem
    rw [← maximalIdeal_comap w, Ideal.mem_comap, hs, X_irreducible.maximalIdeal_eq]
    exact Ideal.mem_span_singleton.mpr dvd_rfl
  have : IsHausdorff ((maximalIdeal S).map w) (PowerSeries k) := by rw [he]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := maximalIdeal S) w
  rw [he]
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨j (constantCoeff x), ?_⟩
  rw [RingHom.comp_apply, ← RingHom.comp_apply w j, hj, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    X_irreducible.maximalIdeal_eq, Ideal.mem_span_singleton, X_dvd_iff]
  simp
end
end OMA.Conic427324.Series

namespace OMA.Conic427324.Series
noncomputable section
open IsLocalRing PowerSeries
variable {k S ι : Type} [Field k] [CommRing S] [IsLocalRing S] [Finite ι]

lemma dense_ext (j : k →+* S) (a : ι → S)
    (hres : Function.Surjective ((residue S).comp j))
    (hgen : Ideal.span (Set.range a) = maximalIdeal S)
    (v w : S →+* PowerSeries k) [IsLocalHom v]
    (hc : ∀ x : k, v (j x) = w (j x)) (ha : ∀ i, v (a i) = w (a i)) : v = w := by
  classical
  let J := maximalIdeal (PowerSeries k)
  let := Fintype.ofFinite ι
  have h (n : ℕ) (x : S) : v x - w x ∈ J^n := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨c,hc'⟩ := hres (residue S x)
      have hx : x - j c ∈ Ideal.span (Set.range a) := by
        rw [hgen, ← residue_eq_zero_iff, map_sub, sub_eq_zero]; exact hc'.symm
      obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hx
      rw [← sub_add_cancel x (j c), ← hb, map_add, map_add, hc, add_sub_add_right_eq_sub,
        map_sum, map_sum, ← Finset.sum_sub_distrib, pow_succ]
      refine Ideal.sum_mem _ (fun i _ ↦ ?_)
      rw [smul_eq_mul, map_mul, map_mul, ← ha i, ← sub_mul]
      exact Ideal.mul_mem_mul (ih _) (map_nonunit v _ (hgen ▸ Ideal.subset_span (Set.mem_range_self i)))
  apply RingHom.ext; intro x
  exact congrFun (IsHausdorff.funext' (R := Unit) J (f := fun _ ↦ v x) (g := fun _ ↦ w x)
    (fun n _ ↦ (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (h n x))) ()

lemma adjust (v : S →+* PowerSeries k) [IsLocalHom v] (hv : Function.Surjective v)
    (a : ι → S) (hgen : Ideal.span (Set.range a) = maximalIdeal S) :
    ∃ (σ : Type) (_ : Finite σ) (b : Option σ → S),
      Nat.card (Option σ) = Nat.card ι ∧
      Ideal.span (Set.range b) = maximalIdeal S ∧ v (b none) = X ∧ ∀ i, v (b (some i)) = 0 := by
  classical
  have hmem (i : ι) : a i ∈ maximalIdeal S := by
    rw [← hgen]; exact Ideal.subset_span (Set.mem_range_self _)
  have hd (i : ι) : X ∣ v (a i) := by
    have e := map_nonunit v _ (hmem i)
    rwa [X_irreducible.maximalIdeal_eq, Ideal.mem_span_singleton] at e
  choose f hf using hd
  have huv : ∃ i, IsUnit (f i) := by
    by_contra! h
    have hle : maximalIdeal S ≤ (Ideal.span {X^2}).comap v := by
      rw [← hgen]
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton, hf, sq]
      have hm : f i ∈ maximalIdeal (PowerSeries k) := h i
      rw [X_irreducible.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
      exact mul_dvd_mul_left _ hm
    obtain ⟨r,hr⟩ := hv X
    have hrm : r ∈ maximalIdeal S := by
      rw [← maximalIdeal_comap v, Ideal.mem_comap, hr]; exact X_irreducible.not_isUnit
    have e := hle hrm
    rw [Ideal.mem_comap, hr, Ideal.mem_span_singleton, sq] at e
    exact X_irreducible.not_isUnit (isUnit_of_dvd_one
      ((mul_dvd_mul_iff_left X_ne_zero).mp (by simpa using e : X*X ∣ (X:PowerSeries k)*1)))
  obtain ⟨i,u,hu⟩ := huv
  obtain ⟨d,hd⟩ := hv (↑u⁻¹)
  have hdu : IsUnit d := (isUnit_map_iff v d).mp (by rw [hd]; exact u⁻¹.isUnit)
  let r := a i * d
  have hr : v r = X := by simp [r, hf, ← hu, hd, mul_assoc]
  choose g hg using fun l ↦ hv (f l)
  let σ := {l : ι // l ≠ i}
  let b : Option σ → S := fun o ↦ Option.elim o r (fun l ↦ a l - r * g l)
  refine ⟨σ,inferInstance,b,Nat.card_congr (Equiv.optionSubtypeNe i),?_,hr,?_⟩
  · have hrm : r ∈ maximalIdeal S := Ideal.mul_mem_right _ _ (hmem i)
    have hrb : r ∈ Ideal.span (Set.range b) := Ideal.subset_span ⟨none,rfl⟩
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨(_|l),rfl⟩
      · exact hrm
      · exact Ideal.sub_mem _ (hmem _) (Ideal.mul_mem_right _ _ hrm)
    · rw [← hgen]
      apply Ideal.span_le.mpr
      rintro _ ⟨l,rfl⟩
      by_cases hl : l = i
      · subst l
        exact (Ideal.mul_unit_mem_iff_mem _ hdu).mp hrb
      · exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right (g l) _ hrb)).mp
          (Ideal.subset_span ⟨some ⟨l,hl⟩,rfl⟩)
  · intro l
    change v (a l - r * g l) = 0
    rw [map_sub, map_mul, hr, hg, hf, sub_self]

end
end OMA.Conic427324.Series

namespace OMA.Conic427324.Series
noncomputable section
open IsLocalRing MvPowerSeries
variable {k A S ι : Type} [Field k] [CommRing A] [IsRegularLocalRing A]
    [CommRing S] [IsLocalRing S] [Finite ι]

lemma aligned_coordinates [IsAdicComplete (maximalIdeal S) S]
    (v : S →+* PowerSeries k) [IsLocalHom v] (j : k →+* S)
    (hj : v.comp j = PowerSeries.C) (r : S) (hr : v r = PowerSeries.X)
    (a : ι → S) (hgen : Ideal.span (Set.range a) = maximalIdeal S)
    (hdim : (Nat.card ι : WithBot ℕ∞) ≤ ringKrullDim S) :
    ∃ (σ : Type) (_ : Finite σ) (e : S ≃+* PowerSeries (MvPowerSeries σ k)),
      (PowerSeries.map constantCoeff).comp e.toRingHom = v := by
  let : Algebra k S := j.toAlgebra
  obtain ⟨σ,_,b,hcard,hb,hb₀,hb₁⟩ := adjust v (full_arc v j hj r hr) a hgen
  have hres := coefficient_surjective v j hj
  obtain ⟨e,he,he'⟩ := formal_coordinates (k := k) b hb hres (by rw [hcard]; exact hdim)
  let p := e.symm.trans (optionEquivLeft σ k).toRingEquiv
  let w := (PowerSeries.map constantCoeff).comp p.toRingHom
  refine ⟨σ,inferInstance,p,(dense_ext j b hres hb v w ?_ ?_).symm⟩
  · intro c
    have h : e.symm (j c) = C c := e.symm_apply_eq.mpr (he' c).symm
    change v (j c) = PowerSeries.map constantCoeff (optionEquivLeft σ k (e.symm (j c)))
    rw [← RingHom.comp_apply, hj, h, optionEquivLeft_C, PowerSeries.map_C, constantCoeff_C]
  · intro i
    change v (b i) = PowerSeries.map constantCoeff (optionEquivLeft σ k (e.symm (b i)))
    rw [show e.symm (b i) = X i from e.symm_apply_eq.mpr (he i).symm]
    cases i with
    | none => rw [hb₀, optionEquivLeft_X_none, PowerSeries.map_X]
    | some i => rw [hb₁, optionEquivLeft_X_some, PowerSeries.map_C, constantCoeff_X, map_zero]

lemma flatten_with_section (v : A →+* PowerSeries k) [IsLocalHom v] (j : k →+* A)
    (hj : v.comp j = PowerSeries.C) :
    ∃ (σ : Type) (_ : Finite σ) (i : A →+* PowerSeries (MvPowerSeries σ k)),
      i.Flat ∧ (PowerSeries.map constantCoeff).comp i = v := by
  obtain ⟨T,_,_,f,w,a,hf,hw,hwf,ha⟩ := adjoin v PowerSeries.X
  obtain ⟨u,hu,huw⟩ := extend_arc w
  let g := algebraMap T (Hat T)
  have hg : g.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have h₀ : u.comp (g.comp (f.comp j)) = PowerSeries.C := by
    rw [← RingHom.comp_assoc, huw, ← RingHom.comp_assoc, hwf, hj]
  have h₁ : u (g a) = PowerSeries.X := by rw [← RingHom.comp_apply, huw, ha]
  obtain ⟨ι,_,b,hb,hdim⟩ := hat_parameters T
  obtain ⟨σ,_,e,he⟩ := aligned_coordinates u _ h₀ _ h₁ b hb hdim
  have he' : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  refine ⟨σ,inferInstance,e.toRingHom.comp (g.comp f),(hf.comp hg).comp he',?_⟩

  · rw [← RingHom.comp_assoc, he, ← RingHom.comp_assoc, huw, hwf]

lemma flatten_arc (v : A →+* PowerSeries (RatFunc k)) [IsLocalHom v]
    (c : k →+* A) (hc : v.comp c = PowerSeries.C.comp (algebraMap k (RatFunc k))) :
    ∃ (σ : Type) (_ : Finite σ) (i : A →+* PowerSeries (MvPowerSeries σ (RatFunc k))),
      i.Flat ∧ (PowerSeries.map constantCoeff).comp i = v := by
  obtain ⟨T,_,_,f,w,j,hf,hw,hwf,hj⟩ := supply_coefficients v c hc
  obtain ⟨σ,_,i,hi,he⟩ := flatten_with_section w j hj
  exact ⟨σ,inferInstance,i.comp f,hf.comp hi,by rw [← RingHom.comp_assoc, he, hwf]⟩

end
end OMA.Conic427324.Series

namespace OMA.Conic427324.Series
noncomputable section
open IsLocalRing
section Lex
open MvPowerSeries
variable {σ k : Type} [Field k]

lemma unit_nonsquare (E : Type) [Field E] [Algebra (MvPowerSeries σ k) E]
    [IsFractionRing (MvPowerSeries σ k) E] {u : MvPowerSeries σ k}
    (hu : ¬ IsSquare (constantCoeff u)) : ¬ IsSquare (algebraMap (MvPowerSeries σ k) E u) := by
  classical
  obtain ⟨_,_⟩ := exists_wellFoundedGT σ
  have hu₀ : constantCoeff u ≠ 0 := by
    intro he; exact hu (by rw [he]; exact ⟨0,by simp⟩)
  have hu' : u ≠ 0 := fun e ↦ hu₀ (by rw [e, map_zero])
  have hmin : lexOrder u = toLex (0 : σ →₀ ℕ) := by
    refine le_antisymm (lexOrder_le_of_coeff_ne_zero hu₀) (le_lexOrder_iff.mpr ?_)
    intro d hd
    exact (not_lt_of_ge (WithTop.coe_le_coe.mpr (bot_le : (⊥ : Lex (σ →₀ ℕ)) ≤ toLex d)) hd).elim
  rintro ⟨y,hy⟩
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := MvPowerSeries σ k) y
  have hb := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap (MvPowerSeries σ k) E b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
  have h : u * (b*b) = a*a := by
    apply IsFractionRing.injective (MvPowerSeries σ k) E
    rw [map_mul, map_mul, map_mul, hy]; field_simp
  have ha : a ≠ 0 := by
    intro e; rw [e, mul_zero] at h
    exact mul_ne_zero hu' (mul_ne_zero hb hb) h
  obtain ⟨m,hm⟩ := exists_finsupp_eq_lexOrder_of_ne_zero ha
  obtain ⟨n,hn⟩ := exists_finsupp_eq_lexOrder_of_ne_zero hb
  have he := congrArg lexOrder h
  rw [lexOrder_mul, lexOrder_mul, lexOrder_mul, hmin, hm, hn] at he
  have he' : n+n = m+m := by
    change (↑(0 : Lex (σ →₀ ℕ)) : WithTop (Lex (σ →₀ ℕ))) + _ = _ at he
    simpa only [WithTop.coe_zero, zero_add, ← WithTop.coe_add, WithTop.coe_eq_coe,
      ← toLex_add, EmbeddingLike.apply_eq_iff_eq] using he
  have hbb : lexOrder (b*b) = toLex (n+n) := by rw [lexOrder_mul, hn]; rfl
  have e := congrArg (coeff (0+(n+n))) h
  rw [coeff_mul_of_add_lexOrder hmin hbb, coeff_mul_of_add_lexOrder hn hn, zero_add, he',
    coeff_mul_of_add_lexOrder hm hm, coeff_zero_eq_constantCoeff_apply] at e
  apply hu
  exact ⟨coeff m a / coeff n b, by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (coeff_ne_zero_of_lexOrder hn.symm)
      (coeff_ne_zero_of_lexOrder hn.symm))]; exact e⟩
end Lex

section Preparation
open PowerSeries
variable {B k : Type} [CommRing B] [IsLocalRing B] [Field k]

lemma prepare [IsAdicComplete (maximalIdeal B) B] (ρ : B →+* k) [IsLocalHom ρ]
    (g : PowerSeries B) (n : ℕ) (a : (PowerSeries k)ˣ)
    (ha : map ρ g = X^n * (a : PowerSeries k)) :
    ∃ (f : Polynomial B) (h : PowerSeries B), g.IsWeierstrassFactorization f h ∧
      f.natDegree = n ∧ map ρ h = (a : PowerSeries k) := by
  let r : ResidueField B →+* k := Ideal.Quotient.lift (maximalIdeal B) ρ (by
    intro b hb
    have e := map_nonunit ρ b hb
    exact not_not.mp (fun h ↦ e (isUnit_iff_ne_zero.mpr h)))
  have hcomp : ρ = r.comp (residue B) := rfl
  have hg : map (residue B) g ≠ 0 := by
    intro e
    rw [hcomp, map_comp, RingHom.comp_apply, e, map_zero] at ha
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) a.ne_zero ha.symm
  obtain ⟨f,h,H⟩ := exists_isWeierstrassFactorization hg
  have he : X^n * (a : PowerSeries k) = X^f.natDegree * map ρ h := by
    rw [← ha, H.eq_mul, map_mul, ← Polynomial.polynomial_map_coe]
    have hf : f.map ρ = Polynomial.X^f.natDegree := by
      rw [hcomp, ← Polynomial.map_map, show f.map (residue B) = Polynomial.X^f.natDegree from
        H.isDistinguishedAt.map_eq_X_pow]
      simp
    rw [hf, Polynomial.coe_pow, Polynomial.coe_X]
  have hd := congrArg order he
  rw [order_mul, order_mul, order_zero_of_unit a.isUnit, order_zero_of_unit (H.isUnit.map _),
    order_X_pow, order_X_pow, add_zero, add_zero, Nat.cast_inj] at hd
  subst n
  exact ⟨f,h,H,rfl,(mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) he).symm⟩

omit [IsLocalRing B] in
lemma normalize_unit (h : PowerSeries B) (hh : IsUnit h) (htwo : IsUnit (2 : B)) :
    ∃ r : PowerSeries B, h = C (constantCoeff h)*r^2 ∧ IsUnit r := by
  obtain ⟨u,hu⟩ := isUnit_iff_constantCoeff.mp hh
  let g := h * C (↑u⁻¹ : B)
  have hg : constantCoeff g = 1 := by simp [g, ← hu]
  let I : Ideal (PowerSeries B) := Ideal.span {X}
  let P : Polynomial (PowerSeries B) := Polynomial.X^2 - Polynomial.C g
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C g (by decide)
  have he : P.eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [P,hg]
  have hd : IsUnit (Ideal.Quotient.mk I (P.derivative.eval 1)) := by
    apply IsUnit.map
    rw [isUnit_iff_constantCoeff]
    simpa [P, map_ofNat, one_add_one_eq_two] using htwo
  obtain ⟨r,hr,-⟩ := HenselianRing.is_henselian (I := I) P hP 1 he hd
  have hr' : r^2 = g := sub_eq_zero.mp (by simpa [Polynomial.IsRoot,P] using hr)
  have he' : h = C (constantCoeff h)*r^2 := by
    rw [hr', ← hu]
    dsimp [g]
    rw [mul_left_comm, ← map_mul, Units.mul_inv, map_one, mul_one]
  refine ⟨r,he',?_⟩
  rw [he', sq] at hh
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hh)

end Preparation
end
end OMA.Conic427324.Series

namespace OMA.Conic427324.Symbols
noncomputable section
variable {T F k : Type} [CommRing T] [Field F] [Algebra T F] [Field k]

def EvenValue (T : Type) [CommRing T] [Algebra T F] (x : F) : Prop :=
  ∃ u : T, IsUnit u ∧ IsSquare (x * algebraMap T F u)

def SquareResidue (ρ : T →+* k) (x : F) : Prop :=
  ∃ u : T, IsUnit u ∧ IsSquare (ρ u) ∧ IsSquare (x * algebraMap T F u)

def Unramified (ρ : T →+* k) (a b : F) : Prop :=
  (EvenValue T a ∧ EvenValue T b) ∨ SquareResidue ρ a ∨ SquareResidue ρ b ∨ SquareResidue ρ (a*b)

variable {ρ : T →+* k} {a b c : F}

lemma SquareResidue.even (h : SquareResidue ρ a) : EvenValue T a := by
  obtain ⟨u,hu,-,he⟩ := h
  exact ⟨u,hu,he⟩

lemma SquareResidue.mul (h : SquareResidue ρ a) (hb : IsSquare b) : SquareResidue ρ (a*b) := by
  obtain ⟨u,hu,hs,he⟩ := h
  exact ⟨u,hu,hs,by rw [mul_right_comm]; exact he.mul hb⟩

lemma EvenValue.mul (ha : EvenValue T a) (hb : EvenValue T b) : EvenValue T (a*b) := by
  obtain ⟨u,hu,he⟩ := ha
  obtain ⟨v,hv,hf⟩ := hb
  exact ⟨u*v,hu.mul hv,by rw [map_mul, mul_mul_mul_comm]; exact he.mul hf⟩

lemma EvenValue.square (T : Type) [CommRing T] [Algebra T F] (ha : IsSquare a) : EvenValue T a :=
  ⟨1,isUnit_one,by simpa using ha⟩

lemma Unramified.symm (h : Unramified ρ a b) : Unramified ρ b a := by
  unfold Unramified at *
  rw [mul_comm b a]
  tauto

lemma Unramified.both (h : Unramified ρ a b) : Unramified ρ a (a*b) := by
  rcases h with ⟨ha,hb⟩|ha|hb|hab
  · exact .inl ⟨ha,ha.mul hb⟩
  · exact .inr (.inl ha)
  · exact .inr (.inr (.inr (by rw [← mul_assoc, mul_comm (a*a)]; exact hb.mul (.mul_self a))))
  · exact .inr (.inr (.inl hab))

lemma Unramified.mul_sq (h : Unramified ρ a b) (hc : IsSquare c) : Unramified ρ a (b*c) := by
  rcases h with ⟨ha,hb⟩|ha|hb|hab
  · exact .inl ⟨ha,hb.mul (.square T hc)⟩
  · exact .inr (.inl ha)
  · exact .inr (.inr (.inl (hb.mul hc)))
  · right; right; right; rw [← mul_assoc]
    exact hab.mul hc

lemma Unramified.odd_even (h : Unramified ρ a b) (ha : ¬ EvenValue T a)
    (hb : EvenValue T b) (hb₀ : b ≠ 0) : SquareResidue ρ b := by
  rcases h with ⟨h,-⟩|h|h|h
  · exact (ha h).elim
  · exact (ha h.even).elim
  · exact h
  · apply False.elim; apply ha
    have e := (h.even.mul hb).mul (EvenValue.square T (IsSquare.sq b⁻¹))
    rwa [mul_assoc a, ← sq b, mul_assoc, ← mul_pow, mul_inv_cancel₀ hb₀, one_pow, mul_one] at e

section DVR
variable [IsDomain T] [IsDiscreteValuationRing T] [IsFractionRing T F]

lemma square_in_ring {u : T} (h : IsSquare (algebraMap T F u)) : IsSquare u := by
  obtain ⟨y, hy⟩ := h.exists_sq
  have hI : IsIntegral T (y^2) := by rw [← hy]; exact isIntegral_algebraMap
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hI
  exact (isSquare_iff_exists_sq _).mpr ⟨z,IsFractionRing.injective T F (by rw [map_pow, hy])⟩

lemma cancel_sq {x y : F} (hy : y ≠ 0) (h : IsSquare (x*y^2)) : IsSquare x := by
  have he := h.div (IsSquare.sq y)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)] at he

lemma odd_value {p u : T} (hp : Irreducible p) (hu : IsUnit u) {r : F} (hr : r ≠ 0) :
    ¬ EvenValue T (algebraMap T F (p*u)*r^2) := by
  rintro ⟨v,hv,he⟩
  rw [mul_right_comm, ← map_mul] at he
  exact ((irreducible_mul_isUnit hv).mpr ((irreducible_mul_isUnit hu).mpr hp)).not_isSquare
    (square_in_ring (cancel_sq hr he))

lemma residue_of_square {u : T} {r : F} (hr : r ≠ 0)
    (h : SquareResidue ρ (algebraMap T F u*r^2)) : IsSquare (ρ u) := by
  obtain ⟨v,hv,hv',he⟩ := h
  rw [mul_right_comm, ← map_mul] at he
  have hs := (square_in_ring (cancel_sq hr he)).map ρ
  rw [map_mul] at hs
  simpa [mul_div_cancel_right₀ _ (hv.map ρ).ne_zero] using hs.div hv'

lemma read_symbol {p u v : T} {r s : F} (hp : Irreducible p)
    (hu : IsUnit u) (hv : IsUnit v) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : Unramified ρ (algebraMap T F (p*u)*r^2) (algebraMap T F v*s^2)) :
    IsSquare (ρ v) := by
  apply residue_of_square hs
  apply h.odd_even (odd_value hp hu hr) _ (mul_ne_zero (hv.map _).ne_zero (pow_ne_zero _ hs))
  exact ⟨v,hv,by rw [mul_right_comm]; exact (IsSquare.mul_self _).mul (.sq _)⟩
end DVR
end
end OMA.Conic427324.Symbols

namespace OMA.Conic427324.Symbols
noncomputable section
open IsLocalRing IsDiscreteValuationRing
variable {T F k B : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
  [Field F] [Algebra T F] [IsFractionRing T F] [Field k] [CommRing B]

lemma decompose {p : T} (hp : Irreducible p) {x : F} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Tˣ), (x = algebraMap T F (↑u*p^n) ∨ x = (algebraMap T F (↑u*p^n))⁻¹) ∧
      ∃ z : F, x = algebraMap T F (↑u*p^n) * z^2 := by
  obtain (⟨a,ha⟩|⟨a,ha⟩) := ValuationRing.isInteger_or_isInteger T x
  · obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible (x := a)
      (by intro h; rw [h,map_zero] at ha; exact hx ha.symm) hp
    exact ⟨n,u,.inl ha.symm,1,by simp [ha]⟩
  · obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible (x := a)
      (by intro h; rw [h,map_zero] at ha; exact inv_ne_zero hx ha.symm) hp
    exact ⟨n,u,.inr (by rw [ha,inv_inv]),x,by rw [ha]; field_simp⟩

lemma horizontal {t x : B} (h : ResiduesVanish t x) (g : B →+* F) (hx : g x ≠ 0)
    {i a : T} (hi : i^2 = -1) (ha : IsUnit a) (ht : g t = algebraMap T F a) :
    Unramified (residue T) (g t) (g x) := by
  obtain ⟨p,hp⟩ := exists_irreducible T
  obtain ⟨n,u,hu,z,hz⟩ := decompose hp hx
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · left
    refine ⟨⟨a,ha,by rw [ht]; exact .mul_self _⟩,u,u.isUnit,?_⟩
    rw [hz,map_mul,map_pow,pow_add]
    exact ⟨algebraMap T F ↑u * algebraMap T F p^m * z,by ring⟩
  · right; left
    exact ⟨a,ha,(h T F g p a i hp hi ht).2 m u ha hu,by rw [ht]; exact .mul_self _⟩

def Vertical (ρ : T →+* k) (a b : F) : Prop := SquareResidue ρ b ∨ SquareResidue ρ (a*b)

lemma vertical {t x : B} (h : ResiduesVanish t x) (g : B →+* F) (hx : g x ≠ 0)
    {i a : T} (hi : i^2 = -1) (ha : Irreducible a) (ht : g t = algebraMap T F a) :
    Vertical (residue T) (g t) (g x) := by
  obtain ⟨n,u,hu,z,hz⟩ := decompose ha hx
  have hs := (h T F g a a i ha hi ht).1 n u rfl hu
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · left
    refine ⟨u,u.isUnit,hs,algebraMap T F ↑u * algebraMap T F a^m * z,?_⟩
    rw [hz,map_mul,map_pow,pow_add]; ring
  · right
    refine ⟨u,u.isUnit,hs,algebraMap T F ↑u * algebraMap T F a^(m+1) * z,?_⟩
    rw [ht,hz,map_mul,map_pow]; ring

omit [IsDomain T] [IsDiscreteValuationRing T] [IsFractionRing T F] in
lemma transport {U E l : Type} [CommRing U] [Field E] [Algebra U E] [Field l]
    {ρ : T →+* k} {σ : U →+* l} (f : T →+* U) (g : F →+* E)
    (h : ∀ z, g (algebraMap T F z) = algebraMap U E (f z))
    (q : k →+* l) (hq : ∀ z, q (ρ z) = σ (f z)) {x : F}
    (hx : SquareResidue ρ x) : SquareResidue σ (g x) := by
  obtain ⟨z,hz,hs,he⟩ := hx
  refine ⟨f z,hz.map f,by rw [← hq]; exact hs.map q,?_⟩
  rw [← h, ← map_mul]; exact he.map g

end
end OMA.Conic427324.Symbols

namespace OMA.Conic427324.Symbols
noncomputable section
open IsLocalRing
variable {A T : Type} [CommRing A] [CommRing T] [IsDomain T]

lemma dvr_of_span [IsNoetherianRing T] [IsLocalRing T] {t : T} (ht : t ≠ 0)
    (hm : maximalIdeal T = Ideal.span {t}) : IsDiscreteValuationRing T := by
  have hnf : ¬ IsField T := by
    rw [isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact ht
  have h : (maximalIdeal T).IsPrincipal := ⟨t,hm⟩
  exact ((IsDiscreteValuationRing.TFAE T hnf).out 0 4).mpr h

omit [IsDomain T] in
lemma localize_map {P : Ideal A} [P.IsPrime] [IsLocalRing T] (i : A →+* T)
    (hinj : Function.Injective i) (hP : P = (maximalIdeal T).comap i) :
    ∃ l : Localization.AtPrime P →+* T, IsLocalHom l ∧ Function.Injective l ∧
      l.comp (algebraMap A _) = i := by
  have hu (a : P.primeCompl) : IsUnit (i a) := by
    have ha : a.val ∉ P := a.property
    apply not_not.mp
    intro h
    exact ha ((SetLike.ext_iff.mp hP a.val).mpr h)
  let S := Localization.AtPrime P
  let l : S →+* T := IsLocalization.lift hu
  have he : l.comp (algebraMap A _) = i := RingHom.ext (IsLocalization.lift_eq hu)
  refine ⟨l,?_,?_,he⟩
  · apply ((local_hom_TFAE l).out 0 4).mpr
    apply Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp
    rw [Ideal.under_def, Ideal.comap_comap, he, ← hP]
  · apply (IsLocalization.injective_iff_map_algebraMap_eq P.primeCompl l).mpr
    intro a b
    rw [← RingHom.comp_apply, ← RingHom.comp_apply l, he]
    exact ⟨fun e ↦ by rw [← he, RingHom.comp_apply, RingHom.comp_apply, e],
      fun e ↦ congrArg _ (hinj e)⟩

variable [IsDiscreteValuationRing T]

lemma principal_after_contract [IsNoetherianRing A] [IsDomain A] (i : A →+* T)
    (hi : i.Flat) {P : Ideal A} [P.IsPrime] (hP : P = (maximalIdeal T).comap i)
    {t : A} (ht : i t ≠ 0) (hm : t ∈ P) (hr : (Ideal.span {t}).IsRadical) :
    maximalIdeal (Localization.AtPrime P) =
      Ideal.span {algebraMap A (Localization.AtPrime P) t} := by
  let S := Localization.AtPrime P
  let j := algebraMap A S
  let : Algebra A T := i.toAlgebra
  have : Module.Flat A T := hi
  have hov : (maximalIdeal T).LiesOver P := ⟨hP⟩
  have he : Ideal.span {j t} = (Ideal.span {t}).map j := by rw [Ideal.map_span, Set.image_singleton]
  have hrad : (Ideal.span {j t}).radical = Ideal.span {j t} := by
    rw [he, ← IsLocalization.map_radical P.primeCompl S, Ideal.radical_eq_iff.mpr hr]
  have hm' : j t ∈ maximalIdeal S := by
    change t ∈ (maximalIdeal S).under A
    rw [Localization.AtPrime.under_maximalIdeal]; exact hm
  change maximalIdeal S = Ideal.span {j t}
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hm')
  rw [← hrad, Ideal.radical_eq_sInf]
  apply le_sInf
  rintro Q ⟨hQ,hq⟩
  have hle : Q.under A ≤ P := by
    have e : (maximalIdeal S).under A = P := Localization.AtPrime.under_maximalIdeal
    exact le_trans (Ideal.comap_mono (le_maximalIdeal hq.ne_top)) e.le
  apply le_of_eq; symm
  apply Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp
  by_contra hne
  obtain ⟨q,hlt,hprime,hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (maximalIdeal T)
    (lt_of_le_of_ne hle hne)
  have hmem : t ∈ Q.under A := (Ideal.span_singleton_le_iff_mem Q).mp hQ
  rw [hlo.over] at hmem
  have hne' : q ≠ ⊥ := by
    intro e
    have h : i t ∈ q := hmem
    rw [e, Ideal.mem_bot] at h; exact ht h
  exact hlt.ne (IsLocalRing.eq_maximalIdeal (hprime.isMaximal hne'))

end
end OMA.Conic427324.Symbols

namespace OMA.Conic427324.Symbols
noncomputable section
open IsLocalRing
variable {A T F k : Type} [CommRing A] [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Field F] [Algebra T F] [IsFractionRing T F] [Field k]

omit [IsDomain T] [IsDiscreteValuationRing T] [IsFractionRing T F] in
lemma change_residue [IsLocalRing T] (ρ : T →+* k) [IsLocalHom ρ] {a b : F}
    (h : Unramified (residue T) a b) : Unramified ρ a b := by
  have imp (x : F) (hx : SquareResidue (residue T) x) : SquareResidue ρ x := by
    obtain ⟨u,hu,hs,he⟩ := hx
    exact ⟨u,hu,hs.map (ResidueField.lift ρ),he⟩
  exact h.imp_right (Or.imp (imp _) (Or.imp (imp _) (imp _)))

omit [IsDomain T] [IsDiscreteValuationRing T] in
lemma eval_at_embedding {P : Ideal A} [P.IsPrime] {x : Localization.AtPrime P} {a b : A}
    (h : x * algebraMap A _ b = algebraMap A _ a)
    (ha : a ≠ 0) (i : A →+* T) (hi : Function.Injective i) :
    ∃ g : Localization.AtPrime P →+* F,
      (∀ z : A, g (algebraMap A _ z) = algebraMap T F (i z)) ∧
      g x ≠ 0 ∧ algebraMap T F (i (a*b)) = g x * algebraMap T F (i b)^2 := by
  let j := (algebraMap T F).comp i
  have hj : Function.Injective j := (IsFractionRing.injective T F).comp hi
  have hu (d : P.primeCompl) : IsUnit (j d) := by
    apply isUnit_iff_ne_zero.mpr
    exact (map_ne_zero_iff _ hj).mpr (fun e ↦ d.property (e ▸ P.zero_mem))
  let g : Localization.AtPrime P →+* F := IsLocalization.lift hu
  have hg (z : A) : g (algebraMap A _ z) = j z := IsLocalization.lift_eq hu z
  have he := congrArg g h
  rw [map_mul,hg,hg] at he
  refine ⟨g,hg,?_,?_⟩
  · intro e; rw [e,zero_mul] at he
    exact (map_ne_zero_iff _ hj).mpr ha he.symm
  · change j (a*b) = g x * j b^2
    rw [map_mul, ← he, sq, mul_assoc]

lemma exists_fraction_field (R : Type) [CommRing R] [IsDomain R] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra R E), IsFractionRing R E :=
  ⟨FractionRing R,inferInstance,inferInstance,inferInstance⟩

lemma unramified_flat [IsNoetherianRing A] {P : Ideal A} [P.IsPrime]
    {x : Localization.AtPrime P} {a b t c : A}
    (h : x * algebraMap A _ b = algebraMap A _ a)
    (ha : a ≠ 0) (ht : t ≠ 0) (hc : c^2 = -1)
    (hr : (Ideal.span {t}).IsRadical)
    (hres : ResiduesVanish (algebraMap A _ t) x)
    (i : A →+* T) (hi : i.Flat) (hinj : Function.Injective i)
    (ρ : T →+* k) [IsLocalHom ρ] :
    Unramified ρ (algebraMap T F (i t)) (algebraMap T F (i (a*b))) := by
  have : IsDomain A := Function.Injective.isDomain i hinj
  apply change_residue
  obtain ⟨g,hg,hx,hab⟩ := eval_at_embedding (F := F) h ha i hinj
  rw [hab]
  apply Unramified.mul_sq _ (.sq _)
  by_cases hm : IsUnit (i t)
  · rw [← hg t]
    exact horizontal hres g hx (i := i c) (by rw [← map_pow,hc,map_neg,map_one]) hm (hg t)
  let Q := (maximalIdeal T).comap i
  let S := Localization.AtPrime Q
  let j := algebraMap A S
  have hM := principal_after_contract i hi (P := Q) rfl ((map_ne_zero_iff _ hinj).mpr ht) hm hr
  obtain ⟨l,hl,hl',hlj⟩ := localize_map (P := Q) i hinj rfl
  have hj : Function.Injective j := Function.Injective.of_comp (f := l)
    (show Function.Injective (l.comp j) by rw [hlj]; exact hinj)
  have hjt := (map_ne_zero_iff j hj).mpr ht
  have : IsDiscreteValuationRing S := dvr_of_span hjt hM
  have ht' := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (j t) hjt hM
  obtain ⟨E,_,_,_⟩ := exists_fraction_field S
  obtain ⟨g',hg',hx',-⟩ := eval_at_embedding (F := E) h ha j hj
  have h' := vertical hres g' hx' (i := j c) (by rw [← map_pow,hc,map_neg,map_one]) ht' (hg' t)
  let m : E →+* F := IsFractionRing.lift (g := (algebraMap T F).comp l)
    ((IsFractionRing.injective T F).comp hl')
  have em (z : S) : m (algebraMap S E z) = algebraMap T F (l z) :=
    IsFractionRing.lift_algebraMap _ _
  have eg : m.comp g' = g := by
    apply IsLocalization.ringHom_ext P.primeCompl
    apply RingHom.ext; intro z
    rw [RingHom.comp_apply, RingHom.comp_apply, hg', em, ← RingHom.comp_apply l, hlj,
      RingHom.comp_apply,hg]
  have im {y : E} (hy : SquareResidue (residue S) y) : SquareResidue (residue T) (m y) :=
    transport l m em (ResidueField.map l) (ResidueField.map_residue l) hy
  rcases h' with h'|h'
  · right; right; left
    rw [← eg]; exact im h'
  · right; right; right
    rw [← hg t, ← eg, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    exact im h'

end
end OMA.Conic427324.Symbols

namespace OMA.Conic427324.Symbols
noncomputable section
open IsLocalRing Polynomial
variable {B E k S : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Field E] [Algebra B E] [IsFractionRing B E]
    [CommRing S] [Field k]

omit [IsDomain B] [IsNoetherianRing B] in
lemma quotient_map {q : B[X]} (hq : q.IsDistinguishedAt (maximalIdeal B))
    (f : B[X] →+* k) (hf : f q = 0) :
    (∃ φ : PowerSeries B →+* k, ∀ a : B[X], φ a = f a) ∧
    ∀ x : PowerSeries B, ∃ a : B[X], (q : PowerSeries B) ∣ x - a := by
  let I : Ideal B[X] := Ideal.span {q}
  let J : Ideal (PowerSeries B) := Ideal.span {↑q}
  let e := hq.algEquivQuotient
  have he (a : B[X]) : e (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J a := by
    change Ideal.Quotient.mk J (coeToPowerSeries.algHom B a) = _
    simp [coeToPowerSeries.algHom_apply]
  constructor
  · let g : B[X] ⧸ I →+* k := Ideal.Quotient.lift I f
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hf))
    refine ⟨g.comp (e.symm.toAlgHom.toRingHom.comp (Ideal.Quotient.mk J)),?_⟩
    intro a
    change g (e.symm (Ideal.Quotient.mk J a)) = _
    rw [← he, e.symm_apply_apply]; rfl
  · intro x
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk J x))
    refine ⟨a,Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ?_)⟩
    change Ideal.Quotient.mk J x = Ideal.Quotient.mk J a
    rw [← he, ha, e.apply_symm_apply]

lemma lift_to_local (φ : S →+* k) :
    ∃ ρ : Localization.AtPrime (RingHom.ker φ) →+* k,
      IsLocalHom ρ ∧ ∀ a, ρ (algebraMap S _ a) = φ a := by
  let P := RingHom.ker φ
  let T := Localization.AtPrime P
  have hu (d : P.primeCompl) : IsUnit (φ d) := isUnit_iff_ne_zero.mpr d.property
  let ρ : T →+* k := IsLocalization.lift hu
  have h (a : S) : ρ (algebraMap S T a) = φ a := IsLocalization.lift_eq hu _
  refine ⟨ρ,?_,h⟩
  constructor
  intro x hx
  obtain ⟨r,d,rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
  apply (IsLocalization.AtPrime.isUnit_mk'_iff T P r d).mpr
  change φ r ≠ 0
  intro e
  apply hx.ne_zero
  unfold ρ
  rw [IsLocalization.lift_mk', e, zero_mul]

omit [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] in
lemma extend_polynomials (i : PowerSeries B →+* S) (ρ : S →+* k) [IsLocalHom ρ]
    (m : E[X] →+* k) (h : ∀ a : B[X], ρ (i a) = m (a.map (algebraMap B E))) :
    ∃ j : E[X] →+* S, (∀ a : B[X], j (a.map (algebraMap B E)) = i a) ∧ ρ.comp j = m := by
  let v := i.comp PowerSeries.C
  have hv (z : B) : ρ (v z) = m (C (algebraMap B E z)) := by
    simpa [v] using h (C z)
  have hu (d : nonZeroDivisors B) : IsUnit (v d) := by
    rw [← isUnit_map_iff ρ, hv]
    apply IsUnit.map
    apply IsUnit.map
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective B E)).mpr
      (nonZeroDivisors.ne_zero d.property))
  let l : E →+* S := IsLocalization.lift hu
  let j := eval₂RingHom l (i PowerSeries.X)
  have hj : j.comp (mapRingHom (algebraMap B E)) = i.comp coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C, coeToPowerSeries.ringHom_apply, coe_C,
        j, coe_eval₂RingHom, eval₂_C]
      exact IsLocalization.lift_eq hu a
    · simp [j]
  have hj' (a : B[X]) : j (a.map (algebraMap B E)) = i a := DFunLike.congr_fun hj a
  refine ⟨j,hj',?_⟩
  apply Polynomial.ringHom_ext
  · suffices (ρ.comp j).comp C = m.comp C from fun z ↦ DFunLike.congr_fun this z
    apply IsLocalization.ringHom_ext (nonZeroDivisors B)
    apply RingHom.ext; intro a
    simp only [RingHom.comp_apply]
    rw [← map_C, hj', h]
  · simpa using (show ρ (j ((X : B[X]).map (algebraMap B E))) =
      m ((X : B[X]).map (algebraMap B E)) by rw [hj',h])

lemma polynomial_place {q : B[X]} (hq : q.IsDistinguishedAt (maximalIdeal B))
    {p : E[X]} [Fact (Irreducible p)] (hd : p ∣ q.map (algebraMap B E)) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T)
      (i : PowerSeries B →+* T) (j : E[X] →+* T) (ρ : T →+* AdjoinRoot p),
      i.Flat ∧ Function.Injective i ∧ (∀ a : B[X], j (a.map (algebraMap B E)) = i a) ∧
      IsLocalHom ρ ∧ ρ.comp j = AdjoinRoot.mk p ∧ Irreducible (j p) := by
  let m := AdjoinRoot.mk p
  let α := algebraMap B E
  obtain ⟨⟨φ,hφ⟩,hmod⟩ := quotient_map hq (m.comp (mapRingHom α))
    (AdjoinRoot.mk_eq_zero.mpr hd)
  let P := RingHom.ker φ
  let T := Localization.AtPrime P
  let i := algebraMap (PowerSeries B) T
  obtain ⟨ρ,hρ,hρi⟩ := lift_to_local φ
  have hv (a : B[X]) : ρ (i a) = m (a.map α) := (hρi _).trans (hφ a)
  obtain ⟨j,hj,hρj⟩ := extend_polynomials i ρ m hv
  have hinj : Function.Injective i := IsLocalization.injective T
    (show P.primeCompl ≤ nonZeroDivisors (PowerSeries B) from
      fun _ h ↦ mem_nonZeroDivisors_of_ne_zero (fun e ↦ h (e ▸ P.zero_mem)))
  have he : j p ∣ i q := by rw [← hj]; exact map_dvd j hd
  have hn : j p ≠ 0 := by
    intro e
    rw [e, zero_dvd_iff] at he
    exact hq.monic.ne_zero (coe_eq_zero_iff.mp ((map_eq_zero_iff i hinj).mp he))
  have hmax : maximalIdeal T = Ideal.span {j p} := by
    apply le_antisymm
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      change j p ∣ i z
      obtain ⟨a,ha⟩ := hmod z
      have h₀ : φ z = 0 := hz
      have h₁ : φ (z - a) = 0 := by
        apply zero_dvd_iff.mp
        have hq₀ : φ q = 0 := (hφ q).trans (AdjoinRoot.mk_eq_zero.mpr hd)
        simpa only [hq₀] using map_dvd φ ha
      rw [map_sub,h₀,zero_sub,neg_eq_zero,hφ] at h₁
      have hpa : p ∣ a.map α := AdjoinRoot.mk_eq_zero.mp h₁
      have hₐ : j p ∣ i a := by rw [← hj]; exact map_dvd j hpa
      have hsub := he.trans (map_dvd i ha)
      rw [map_sub] at hsub
      exact (dvd_sub_left hₐ).mp hsub
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [← maximalIdeal_comap ρ, Ideal.mem_comap, ← RingHom.comp_apply, hρj, AdjoinRoot.mk_self]
      exact Ideal.zero_mem _
  have : IsDiscreteValuationRing T := dvr_of_span hn hmax
  exact ⟨T,inferInstance,inferInstance,inferInstance,i,j,ρ,
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T P.primeCompl),hinj,hj,hρ,hρj,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax⟩

end
end OMA.Conic427324.Symbols

namespace OMA.Conic427324.Symbols
noncomputable section
open Polynomial
variable {E : Type} [Field E]

def Tested (p f g : E[X]) [Fact (Irreducible p)] : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T)
    (F : Type) (_ : Field F) (_ : Algebra T F) (_ : IsFractionRing T F)
    (j : E[X] →+* T) (ρ : T →+* AdjoinRoot p),
    IsLocalHom ρ ∧ ρ.comp j = AdjoinRoot.mk p ∧ Irreducible (j p) ∧
    j f ≠ 0 ∧ j g ≠ 0 ∧ Unramified ρ (algebraMap T F (j f)) (algebraMap T F (j g))

variable {p f g : E[X]} [Fact (Irreducible p)]

lemma Tested.symm (h : Tested p f g) : Tested p g f := by
  obtain ⟨T,_,_,_,F,_,_,_,j,ρ,hρ,hj,hp,hf,hg,h⟩ := h
  exact ⟨T,‹_›,‹_›,‹_›,F,‹_›,‹_›,‹_›,j,ρ,hρ,hj,hp,hg,hf,h.symm⟩

lemma Tested.both (h : Tested p f g) : Tested p f (f*g) := by
  obtain ⟨T,_,_,_,F,_,_,_,j,ρ,hρ,hj,hp,hf,hg,h⟩ := h
  exact ⟨T,‹_›,‹_›,‹_›,F,‹_›,‹_›,‹_›,j,ρ,hρ,hj,hp,hf,by rw [map_mul]; exact mul_ne_zero hf hg,
    by rw [map_mul,map_mul]; exact h.both⟩

lemma odd_even_of_tested (h : ∀ p : E[X], ∀ [Fact (Irreducible p)], p ∣ f → Tested p f g) :
    Reciprocity.OddEven f g := by
  intro p _ hp a r b s he he' ha hb
  have : Fact (Irreducible p) := ⟨hp⟩
  obtain ⟨T,_,_,_,F,_,_,_,j,ρ,hρ,hj,hp',hf,hg,hu⟩ := h p
    (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hunit (z : E[X]) (hz : ¬p ∣ z) : IsUnit (j z) := by
    rw [← isUnit_map_iff ρ, ← RingHom.comp_apply, hj, isUnit_iff_ne_zero, Ne, AdjoinRoot.mk_eq_zero]
    exact hz
  have hr : j r ≠ 0 := fun e ↦ hf (by rw [he,map_mul,map_pow,e]; simp)
  have hs : j s ≠ 0 := fun e ↦ hg (by rw [he',map_mul,map_pow,e]; simp)
  rw [he,he'] at hu
  simp only [map_mul,map_pow] at hu
  have hsq := read_symbol (ρ := ρ) hp' (hunit a ha) (hunit b hb)
    ((map_ne_zero_iff _ (IsFractionRing.injective T F)).mpr hr)
    ((map_ne_zero_iff _ (IsFractionRing.injective T F)).mpr hs)
    (by rw [map_mul]; exact hu)
  rw [← RingHom.comp_apply, hj] at hsq
  obtain ⟨y,hy⟩ := hsq.exists_sq
  obtain ⟨z,rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨z,AdjoinRoot.mk_eq_mk.mp (by rw [map_pow,hy])⟩

lemma square_of_tested (hi : IsSquare (-1:E)) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hf : f.Monic) (hg : g.Monic) (hfe : Even f.natDegree) (hgo : Odd g.natDegree)
    (h : ∀ p : E[X], ∀ [Fact (Irreducible p)], p ∣ f*g → Tested p (C u*f) (C v*g)) :
    IsSquare u := by
  have sep (p r : E[X]) [hpi : Fact (Irreducible p)] (c : E) (hc : c ≠ 0)
      (hd : p ∣ C c*r) : p ∣ r :=
    (hpi.out.prime.dvd_or_dvd hd).resolve_left fun hd' ↦
      hpi.out.not_isUnit (isUnit_of_dvd_unit hd' (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  apply Reciprocity.odd_even_reciprocity hi hu hv hf hg hfe hgo
  · exact odd_even_of_tested (fun p _ hd ↦ h p (dvd_mul_of_dvd_left (sep p f u hu hd) _))
  · exact odd_even_of_tested (fun p _ hd ↦ (h p (dvd_mul_of_dvd_right (sep p g v hv hd) _)).symm)
  · exact odd_even_of_tested (fun p _ hd ↦ (h p (dvd_mul_of_dvd_left (sep p f u hu hd) _)).both)
end
end OMA.Conic427324.Symbols

namespace OMA.Conic427324.Symbols
noncomputable section
open IsLocalRing Polynomial
variable {B E k : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Field E] [Algebra B E] [IsFractionRing B E]
    [Field k] [CharZero k]

def FlatTests {S : Type} [CommRing S] (t x : S) : Prop :=
  ∀ (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
    (F : Type) [Field F] [Algebra T F] [IsFractionRing T F]
    (l : Type) [Field l] (ρ : T →+* l) [IsLocalHom ρ] (i : S →+* T),
    i.Flat → Function.Injective i → Unramified ρ (algebraMap T F (i t)) (algebraMap T F (i x))

omit [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B] [IsFractionRing B E] in
lemma remove_unit {T F : Type} [CommRing T] [Field F] [Algebra T F]
    (i : PowerSeries B →+* T) (j : E[X] →+* T)
    (hj : ∀ a : B[X], j (a.map (algebraMap B E)) = i a)
    (f : B[X]) (h : PowerSeries B) (hh : IsUnit h) (htwo : IsUnit (2:B)) :
    ∃ z : F, algebraMap T F (j (C (algebraMap B E h.constantCoeff)*f.map (algebraMap B E))) =
      algebraMap T F (i (f*h)) * z^2 := by
  obtain ⟨r,he,⟨u,hu⟩⟩ := Series.normalize_unit h hh htwo
  refine ⟨algebraMap T F (i (↑u⁻¹)),?_⟩
  rw [← map_C, ← Polynomial.map_mul, hj, coe_mul, coe_C, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  conv_rhs => rw [he, ← hu]
  rw [mul_assoc _ _ ((↑u⁻¹ : PowerSeries B)^2), mul_assoc, ← mul_pow, Units.mul_inv, one_pow,
    mul_one, mul_comm (f : PowerSeries B)]

lemma test_polynomials (htwo : IsUnit (2:B)) {t x u v : PowerSeries B} {f g : B[X]}
    (hf : t.IsWeierstrassFactorization f u) (hg : x.IsWeierstrassFactorization g v)
    (H : FlatTests t x) (p : E[X]) [Fact (Irreducible p)]
    (hd : p ∣ f.map (algebraMap B E)*g.map (algebraMap B E)) :
    Tested p (C (algebraMap B E u.constantCoeff)*f.map (algebraMap B E))
      (C (algebraMap B E v.constantCoeff)*g.map (algebraMap B E)) := by
  obtain ⟨T,_,_,_,i,j,ρ,hi,hinj,hj,hρ,hρj,hp⟩ :=
    polynomial_place (hf.mul hg).isDistinguishedAt (p := p) (by rw [Polynomial.map_mul]; exact hd)
  obtain ⟨F,_,_,_⟩ := exists_fraction_field T
  refine ⟨T,inferInstance,inferInstance,inferInstance,F,inferInstance,inferInstance,inferInstance,
    j,ρ,hρ,hρj,hp,?_,?_,?_⟩
  · rw [← map_C, ← Polynomial.map_mul, hj, coe_mul, coe_C, map_ne_zero_iff _ hinj]
    exact mul_ne_zero ((PowerSeries.isUnit_iff_constantCoeff.mp hf.isUnit).map _).ne_zero
      (coe_eq_zero_iff.not.mpr hf.isDistinguishedAt.monic.ne_zero)
  · rw [← map_C, ← Polynomial.map_mul, hj, coe_mul, coe_C, map_ne_zero_iff _ hinj]
    exact mul_ne_zero ((PowerSeries.isUnit_iff_constantCoeff.mp hg.isUnit).map _).ne_zero
      (coe_eq_zero_iff.not.mpr hg.isDistinguishedAt.monic.ne_zero)
  · obtain ⟨a,ha⟩ := remove_unit (F := F) i j hj f u hf.isUnit htwo
    obtain ⟨b,hb⟩ := remove_unit (F := F) i j hj g v hg.isUnit htwo
    rw [ha,hb,← hf.eq_mul,← hg.eq_mul]
    exact (((H T F _ ρ i hi hinj).symm.mul_sq (.sq a)).symm.mul_sq (.sq b))

lemma flat_reciprocity (E : Type) [Field E] [Algebra B E] [IsFractionRing B E]
    (ρ : B →+* k) [IsLocalHom ρ] (hi : IsSquare (-1 : B))
    (t x : PowerSeries B) (n m : ℕ) (hn : Even n) (hm : Odd m)
    (a b : (PowerSeries k)ˣ)
    (ha : PowerSeries.map ρ t = PowerSeries.X^n * (a : PowerSeries k))
    (hb : PowerSeries.map ρ x = PowerSeries.X^m * (b : PowerSeries k))
    (H : FlatTests t x) :
    ∃ u : B, ρ u = PowerSeries.constantCoeff (a : PowerSeries k) ∧
      IsSquare (algebraMap B E u) := by
  obtain ⟨f,u,hf,hfn,hu⟩ := Series.prepare ρ t n a ha
  obtain ⟨g,v,hg,hgm,-⟩ := Series.prepare ρ x m b hb
  let α := algebraMap B E
  have htwo : IsUnit (2 : B) := by rw [← isUnit_map_iff ρ, map_ofNat]; simp
  refine ⟨u.constantCoeff,?_,?_⟩
  · rw [← hu]; rfl
  have hfn' := hf.isDistinguishedAt.monic
  have hgm' := hg.isDistinguishedAt.monic
  apply square_of_tested (by simpa using hi.map α)
    ((PowerSeries.isUnit_iff_constantCoeff.mp hf.isUnit).map α).ne_zero
    ((PowerSeries.isUnit_iff_constantCoeff.mp hg.isUnit).map α).ne_zero
    (hfn'.map α) (hgm'.map α)
  · rwa [hfn'.natDegree_map,hfn]
  · rwa [hgm'.natDegree_map,hgm]
  · exact test_polynomials htwo hf hg H
end
end OMA.Conic427324.Symbols

namespace OMA.Conic427324
noncomputable section
open IsLocalRing PowerSeries Symbols OMA.S_mo_427324

lemma injective_of_flat_local {A S : Type} [CommRing A] [IsLocalRing A] [CommRing S]
    [IsLocalRing S] (i : A →+* S) (hi : i.Flat) (hl : IsLocalHom i) : Function.Injective i := by
  let : Algebra A S := i.toAlgebra
  have : Module.Flat A S := hi
  have : IsLocalHom (algebraMap A S) := hl
  have : Module.FaithfullyFlat A S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A S

lemma series_obstruction {σ : Type} [Finite σ] (t x : PowerSeries (MvPowerSeries σ ArcField))
    (ht : map MvPowerSeries.constantCoeff t = X^2*C arcUnit)
    (n : ℕ) (u : Dˣ)
    (hx : map MvPowerSeries.constantCoeff x = X^(2*n+1) * (u : D))
    (h : FlatTests t x) : False := by
  let B := MvPowerSeries σ ArcField
  let ρ : B →+* ArcField := MvPowerSeries.constantCoeff
  have : IsLocalHom ρ := ⟨fun _ ha ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr ha⟩
  have : IsAdicComplete (maximalIdeal B) B := by
    unfold B; rw [Series.series_max]; infer_instance
  have : IsDomain B := NoZeroDivisors.to_isDomain B
  obtain ⟨E,_,_,_⟩ := exists_fraction_field B
  have hi : IsSquare (-1 : B) := by
    let z : ℂ →+* B := MvPowerSeries.C.comp (algebraMap ℂ ArcField)
    exact ⟨z Complex.I,by rw [← map_mul,Complex.I_mul_I,map_neg,map_one]⟩
  let a : Dˣ := ((isUnit_iff_ne_zero.mpr arcUnit_ne_zero).map (C : ArcField →+* D)).unit
  obtain ⟨r,hr,hs⟩ := flat_reciprocity E ρ hi t x 2 (2*n+1) (by decide) ⟨n,rfl⟩ a u ht hx h
  apply Series.unit_nonsquare E (u := r) _ hs
  change ¬IsSquare (ρ r)
  rw [hr]
  change ¬IsSquare (constantCoeff (C arcUnit))
  simpa using arcUnit_nonsquare

lemma arc_obstruction {A : Type} [CommRing A] [IsRegularLocalRing A]
    (v : A →+* D) [IsLocalHom v] (j : ℂ →+* A)
    (hj : v.comp j = C.comp (algebraMap ℂ ArcField))
    {t a d : A} (ht : v t = X^2*C arcUnit) (ht' : t ≠ 0)
    (hr : (Ideal.span {t}).IsRadical) (hd : v d ≠ 0)
    (ha : v a = X * v d) (x : Localization.AtPrime (RingHom.ker v))
    (he : x * algebraMap A _ d = algebraMap A _ a)
    (hres : ResiduesVanish (algebraMap A _ t) x) : False := by
  obtain ⟨σ,_,i,hi,hv⟩ := Series.flatten_arc v j hj
  let ρ : MvPowerSeries σ ArcField →+* ArcField := MvPowerSeries.constantCoeff
  have hi' := injective_of_flat_local i hi (by
    have : IsLocalHom ((map ρ).comp i) := by rw [hv]; infer_instance
    exact isLocalHom_of_comp i (map ρ))
  have htest : FlatTests (i t) (i (a*d)) := by
    intro T _ _ _ F _ _ _ k _ f _ g hg hg'
    have ha' : a ≠ 0 := by
      intro e; rw [e,map_zero] at ha
      exact mul_ne_zero X_ne_zero hd ha.symm
    exact unramified_flat he ha' ht' (c := j Complex.I)
      (by rw [← map_pow, Complex.I_sq, map_neg, map_one]) hr hres
      (g.comp i) (hi.comp hg) (hg'.comp hi') f
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd X_irreducible
  refine series_obstruction (i t) (i (a*d)) ?_ n (u^2) ?_ htest
  · rw [← RingHom.comp_apply, hv, ht]
  · rw [← RingHom.comp_apply, hv, map_mul, ha, hu, Units.val_pow_eq_pow_val]; ring

theorem symbol_specialization : SymbolSpecialization := by
  intro A hA b v hvl hv hr w _ hw x hres hx
  exfalso
  obtain ⟨a,d,hx'⟩ := IsLocalization.exists_mk'_eq (RingHom.ker v).primeCompl x
  have he : x * algebraMap A _ d.val = algebraMap A _ a := by
    rw [← hx']; exact IsLocalization.mk'_spec _ _ _
  have ha : v a = X * v d.val := by
    apply IsFractionRing.injective D L
    rw [map_mul, ← hw, ← hw, ← he, map_mul, hx]; rfl
  have ht : v (b X) = X^2*C arcUnit := by
    rw [← RingHom.comp_apply, hv, baseArc_X]
  have ht' : b (X : R) ≠ 0 := by
    intro e
    have h : baseArc X = 0 := by rw [← hv, RingHom.comp_apply, e, map_zero]
    exact X_ne_zero ((map_eq_zero_iff _ baseArc_injective).mp h)
  have hj : v.comp (b.comp C) = C.comp (algebraMap ℂ ArcField) := by
    rw [← RingHom.comp_assoc,hv]
    apply RingHom.ext; intro z
    exact ((substAlgHom (R := ℂ) (HasSubst.of_constantCoeff_zero'
      (show constantCoeff ((X : D)^2*C arcUnit) = 0 by simp))).commutes z).trans MvPowerSeries.algebraMap_apply
  exact arc_obstruction v _ hj ht ht' hr d.property ha x he hres

end
end OMA.Conic427324

/-! ## 射影空间的标准仿射图与齐次坐标 -/

namespace OMA.Conic427324.PSpace
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization

variable {σ k R : Type} [CommRing k] [CommRing R]

lemma scale_hom {n : ℕ} {p : MvPolynomial σ k} (hp : p.IsHomogeneous n)
    (f g : MvPolynomial σ k →+* R) (s : R)
    (hc : ∀ a, f (C a) = g (C a)) (hv : ∀ j, f (X j)*s = g (X j)) :
    f p * s^n = g p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,add_mul,ha,hb]
  | monomial d r hr =>
    have hd : d.degree = n := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, ← hr]
    rw [monomial_eq, map_mul, map_mul, hc, mul_assoc]
    congr 1
    rw [← hd, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod, map_prod, map_prod]
    simp_rw [map_pow, ← Finset.prod_mul_distrib, ← mul_pow, hv]

abbrev Gr (σ k : Type) [CommRing k] := homogeneousSubmodule σ k
local instance grading (σ k : Type) [CommRing k] : GradedAlgebra (Gr σ k) :=
  MvPolynomial.gradedAlgebra

abbrev Space (σ k : Type) [CommRing k] := Proj (Gr σ k)
abbrev Std (k : Type) [CommRing k] (j : σ) := Away (Gr σ k) (X j)

def coeffs (k : Type) [CommRing k] (i : σ) : k →+* Std k i :=
  (fromZeroRingHom (Gr σ k) _).comp (algebraMap k (Gr σ k 0))

def ratio (k : Type) [CommRing k] (i j : σ) : Std k i :=
  Away.mk (Gr σ k) (isHomogeneous_X k i) 1 (X j) (by simpa using isHomogeneous_X k j)

abbrev Loc (k : Type) [CommRing k] (i : σ) := Localization.Away (X i : MvPolynomial σ k)
abbrev inc (k : Type) [CommRing k] (i : σ) := algebraMap (Std k i) (Loc k i)
abbrev incl (k : Type) [CommRing k] (i : σ) := algebraMap (MvPolynomial σ k) (Loc k i)

lemma inc_coeffs (i : σ) (a : k) : inc k i (coeffs k i a) = incl k i (C a) := by
  change Localization.mk (C a) (1 : Submonoid.powers (X i : MvPolynomial σ k)) = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]

lemma inc_mk (i : σ) (n : ℕ) (p : MvPolynomial σ k) (hp : p ∈ Gr σ k (n • (1:ℕ))) :
    inc k i (Away.mk (Gr σ k) (isHomogeneous_X k i) n p hp) * incl k i (X i)^n =
      incl k i p := by
  rw [← map_pow]
  change Localization.mk p (⟨X i ^ n,⟨n,rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial σ k)) * _ = _
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec (Loc k i) p (⟨X i ^ n,⟨n,rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial σ k))

lemma inc_ratio (i j : σ) : inc k i (ratio k i j)*incl k i (X i) = incl k i (X j) := by
  simpa only [pow_one] using! inc_mk i 1 (X j : MvPolynomial σ k)
    (by simpa using isHomogeneous_X k j)

lemma ratio_eq (i : σ) : ratio k i i = 1 := by
  apply HomogeneousLocalization.val_injective
  change inc k i (ratio k i i) = inc k i 1
  apply (IsLocalization.Away.algebraMap_isUnit (S := Loc k i) (X i : MvPolynomial σ k)).mul_left_inj.mp
  rw [inc_ratio, map_one, one_mul]

lemma ratio_surjective (k : Type) [CommRing k] (i : σ) :
    Function.Surjective (eval₂Hom (coeffs k i) (ratio k i)) := by
  let e := eval₂Hom (coeffs k i) (ratio k i)
  intro z
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (Gr σ k) (isHomogeneous_X k i) z
  refine ⟨a,?_⟩
  apply HomogeneousLocalization.val_injective
  change inc k i (e a) = inc k i (Away.mk (Gr σ k) (isHomogeneous_X k i) n a ha)
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Loc k i) (X i : MvPolynomial σ k)).pow n).mul_left_inj.mp
  rw [inc_mk]
  have ha' : a.IsHomogeneous n := by simpa using ha
  apply scale_hom ha' ((inc k i).comp e) (incl k i)
  · intro r
    rw [RingHom.comp_apply, show e (C r) = coeffs k i r from eval₂Hom_C _ _ _,inc_coeffs]
  · intro j
    rw [RingHom.comp_apply, show e (X j) = ratio k i j from eval₂Hom_X' _ _ _,inc_ratio]

def evaluate (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i)) : Std k i →+* R :=
  (Localization.awayLift (eval₂Hom f x) (X i) (by rw [eval₂Hom_X']; exact hi)).comp (inc k i)

lemma eval_c (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i)) (c : k) :
    evaluate f x i hi (coeffs k i c) = f c := by
  unfold evaluate
  rw [RingHom.comp_apply, inc_coeffs, IsLocalization.Away.lift_eq, eval₂Hom_C]

lemma eval_r (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i)) (j : σ) :
    evaluate f x i hi (ratio k i j) * x i = x j := by
  let m := Localization.awayLift (eval₂Hom f x) (X i) (by rw [eval₂Hom_X']; exact hi)
  have h (a : σ) : m (incl k i (X a)) = x a := by
    unfold m; rw [IsLocalization.Away.lift_eq,eval₂Hom_X']
  change m (inc k i _) * _ = _
  rw [← h i, ← map_mul, inc_ratio, h]

lemma std_ext {i : σ} {u v : Std k i →+* R}
    (hc : ∀ c, u (coeffs k i c) = v (coeffs k i c))
    (hx : ∀ j, u (ratio k i j) = v (ratio k i j)) : u = v := by
  let e := eval₂Hom (coeffs k i) (ratio k i)
  have he : u.comp e = v.comp e := by
    ext c <;> simp [e,hc,hx]
  apply RingHom.ext; intro z
  obtain ⟨p,rfl⟩ := ratio_surjective k i z
  exact DFunLike.congr_fun he p

def openMap (k : Type) [CommRing k] (i : σ) : Spec (.of (Std k i)) ⟶ Space σ k :=
  Proj.awayι (Gr σ k) (X i) (isHomogeneous_X k i) one_pos

instance (k : Type) [CommRing k] (i : σ) : IsOpenImmersion (openMap k i) := by
  exact IsOpenImmersion.comp (Proj.basicOpenIsoSpec (Gr σ k) (X i) (isHomogeneous_X k i) one_pos).inv
    (Proj.basicOpen (Gr σ k) (X i)).ι

def proj (σ k : Type) [CommRing k] : Space σ k ⟶ Spec (.of k) :=
  Proj.toSpecZero (Gr σ k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Gr σ k 0)))

lemma openMap_proj (k : Type) [CommRing k] (i : σ) :
    openMap k i ≫ proj σ k = Spec.map (CommRingCat.ofHom (coeffs k i)) := by
  unfold openMap proj
  erw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

lemma covers (y : Space σ k) : ∃ i : σ, y ∈ (openMap k i).opensRange := by
  have hs : Algebra.adjoin (Gr σ k 0) (Set.range (X : σ → MvPolynomial σ k)) = ⊤ := by
    refine top_unique (fun p htop ↦ ?_)
    clear htop
    induction p using MvPolynomial.induction_on with
    | C c => exact (Algebra.adjoin _ _).algebraMap_mem (algebraMap k (Gr σ k 0) c)
    | add _ _ h h' => exact add_mem h h'
    | mul_X _ j h => exact mul_mem h (Algebra.subset_adjoin (Set.mem_range_self j))
  have e := Proj.iSup_basicOpen_eq_top' (Gr σ k) X (fun i ↦ ⟨1,isHomogeneous_X k i⟩) hs
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (e.ge (show y ∈ ⊤ from trivial))
  exact ⟨i,by unfold openMap; erw [Proj.opensRange_awayι]; exact hi⟩

def pt (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i)) :
    Spec (.of R) ⟶ Space σ k :=
  Spec.map (CommRingCat.ofHom (evaluate f x i hi)) ≫ openMap k i

lemma pt_proj (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i)) :
    pt f x i hi ≫ proj σ k = Spec.map (CommRingCat.ofHom f) := by
  rw [pt, Category.assoc, openMap_proj, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (eval_c f x i hi)))

lemma pt_map {S : Type} [CommRing S] (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i))
    (g : R →+* S) : Spec.map (CommRingCat.ofHom g) ≫ pt f x i hi =
      pt (g.comp f) (g ∘ x) i (hi.map g) := by
  rw [pt,pt,← Spec.map_comp_assoc]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change g.comp (evaluate f x i hi) = evaluate (g.comp f) (g ∘ x) i (hi.map g)
  refine std_ext (fun c ↦ ?_) (fun j ↦ ?_)
  · rw [RingHom.comp_apply,eval_c,eval_c,RingHom.comp_apply]
  · apply (hi.map g).mul_left_inj.mp
    rw [RingHom.comp_apply, ← map_mul,eval_r]
    exact (eval_r _ (g ∘ x) _ _ j).symm

lemma pt_scale (f : k →+* R) {x y : σ → R} (i : σ) (hi : IsUnit (x i)) (hj : IsUnit (y i))
    (h : ∀ j, x j * y i = y j * x i) : pt f x i hi = pt f y i hj := by
  have e : evaluate f x i hi = evaluate f y i hj := by
    refine std_ext (fun c ↦ by rw [eval_c,eval_c]) (fun j ↦ ?_)
    apply (hi.mul hj).mul_left_inj.mp
    rw [← mul_assoc, eval_r, mul_comm (x i), ← mul_assoc, eval_r, h]
  rw [pt,pt,e]

lemma pt_overlap {p : MvPolynomial σ k} {i j : σ} (hp : p = X i * X j)
    (f : k →+* R) (x : σ → R) (hi : IsUnit (x i))
    (hu : IsUnit (eval₂Hom f x p))
    (hd : p ∈ Gr σ k (1+1)) :
    pt f x i hi =
      Spec.map (CommRingCat.ofHom ((Localization.awayLift (eval₂Hom f x) p hu).comp
        (algebraMap (Away (Gr σ k) p) (Localization.Away p)))) ≫
        Proj.awayι (Gr σ k) p hd (by decide) := by
  let φ := eval₂Hom f x
  let m := Localization.awayLift φ p hu
  let a := awayMap (Gr σ k) (isHomogeneous_X k j) hp
  let l : Loc k i →+* Localization.Away p := Localization.awayLift (algebraMap _ _) _
    (isUnit_of_dvd_unit (map_dvd _ ⟨_,hp⟩) (IsLocalization.Away.algebraMap_isUnit p))
  have uh : IsUnit (φ (X i)) := by rw [show φ (X i) = x i from eval₂Hom_X' ..]; exact hi
  have e : m.comp l = Localization.awayLift φ (X i) uh := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X i : MvPolynomial σ k))
    unfold l m Localization.awayLift
    rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp,
      IsLocalization.Away.lift_comp]
  have e' : evaluate f x i hi =
      (m.comp (algebraMap (Away (Gr σ k) p) (Localization.Away p))).comp a := by
    apply RingHom.ext; intro z
    change Localization.awayLift φ (X i) uh z.val = m (a z).val
    rw [← e, RingHom.comp_apply]
    exact congrArg m (val_awayMap (Gr σ k) (isHomogeneous_X k j) hp z).symm
  rw [pt, e', CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  unfold a openMap
  erw [Proj.SpecMap_awayMap_awayι]

lemma pt_eq (f : k →+* R) (x : σ → R) (i j : σ) (hi : IsUnit (x i)) (hj : IsUnit (x j)) :
    pt f x i hi = pt f x j hj := by
  have hu : IsUnit (eval₂Hom f x (X i * X j)) := by simp [hi,hj]
  have hd : X i * X j ∈ Gr σ k (1+1) :=
    (isHomogeneous_X k i).mul (isHomogeneous_X k j)
  exact (pt_overlap rfl f x hi hu hd).trans (pt_overlap (mul_comm _ _) f x hj hu hd).symm

end
end OMA.Conic427324.PSpace

noncomputable local instance OMA.Conic427324.projectiveGrading (σ k : Type) [CommRing k] :
    GradedAlgebra (OMA.Conic427324.PSpace.Gr σ k) := OMA.Conic427324.PSpace.grading σ k

namespace OMA.Conic427324.PSpace
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

lemma dense_spec {A F : Type} [CommRing A] [CommRing F] (u : A →+* F)
    (hu : Function.Injective u) : IsDominant (Spec.map (CommRingCat.ofHom u)) := by
  constructor
  change DenseRange (PrimeSpectrum.comap u)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.injective_iff_ker_eq_bot u).mp hu]
  exact bot_le

lemma image_chart {P U V Y : Scheme} (f : Y ⟶ P) [QuasiCompact f]
    (j : U ⟶ P) [IsOpenImmersion j] (a : V ⟶ U) [IsClosedImmersion a]
    [QuasiCompact (a ≫ j)]
    (hk : f.ker = (a ≫ j).ker) :
    ∃ i : V ⟶ f.image, IsOpenImmersion i ∧ i ≫ f.imageι = a ≫ j ∧
      ∀ z : f.image, f.imageι z ∈ j.opensRange → z ∈ Set.range i := by
  let q := a ≫ j
  have hk' : f.imageι.ker = q.imageι.ker := by
    rw [Scheme.Hom.imageι,Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι,hk]
  let e := IsClosedImmersion.lift f.imageι q.imageι hk'.le
  have : IsIso e := IsClosedImmersion.isIso_lift _ _ hk'
  let i := q.toImage ≫ e
  have hi : i ≫ f.imageι = q := by simp [i,e]
  refine ⟨i,inferInstance,hi,?_⟩
  intro z hz
  have hcl : f.imageι z ∈ closure (Set.range q) := by
    rw [← Scheme.Hom.support_ker, ← hk, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z,rfl⟩
  obtain ⟨y,hy⟩ := hz
  have hmem : y ∈ Set.range a := by
    have eq : Set.range q = j '' Set.range a := Set.range_comp j a
    rw [eq, ← hy] at hcl
    rw [← j.isOpenEmbedding.isOpenMap.preimage_closure_image j.isOpenEmbedding.injective
      j.continuous _ a.isClosedEmbedding.isClosed_range]
    exact hcl
  obtain ⟨x,hx⟩ := hmem
  refine ⟨x,f.imageι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, hi]
  change j (a x) = _
  rw [hx,hy]

end
end OMA.Conic427324.PSpace

namespace OMA.Conic427324.PSpace
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
variable {σ k R : Type} [CommRing k] [CommRing R]

lemma read_poly (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i))
    (n : ℕ) (p : MvPolynomial σ k) (hp : p ∈ Gr σ k (n • (1:ℕ))) :
    evaluate f x i hi (Away.mk (Gr σ k) (isHomogeneous_X k i) n p hp) * x i^n = eval₂Hom f x p := by
  let m := Localization.awayLift (eval₂Hom f x) (X i) (by rw [eval₂Hom_X']; exact hi)
  have h (q : MvPolynomial σ k) : m (incl k i q) = eval₂Hom f x q := by
    unfold m; rw [IsLocalization.Away.lift_eq]
  have he := congrArg m (inc_mk i n p hp)
  rw [map_mul,map_pow,h,h,eval₂Hom_X'] at he
  exact he

lemma vanishes (f : k →+* R) (x : σ → R) (i : σ) (hi : IsUnit (x i))
    {n : ℕ} (hn : 0 < n) {p : MvPolynomial σ k} (hp : p.IsHomogeneous n)
    (he : eval₂Hom f x p = 0)
    {a : Space σ k} (ha : a ∈ closure (Set.range (pt f x i hi))) :
    p ∈ a.asHomogeneousIdeal.toIdeal := by
  let U := Proj.basicOpen (Gr σ k) p
  have h : Set.range (pt f x i hi) ⊆ (U : Set (Space σ k))ᶜ := by
    rintro _ ⟨z,rfl⟩ h
    change (Spec.map (CommRingCat.ofHom (evaluate f x i hi))) z ∈
      (openMap k i) ⁻¹ᵁ Proj.basicOpen (Gr σ k) p at h
    unfold openMap at h
    rw [Proj.awayι_preimage_basicOpen (Gr σ k) (isHomogeneous_X k i) one_pos hp hn] at h
    apply h
    change evaluate f x i hi (Away.isLocalizationElem (isHomogeneous_X k i) hp) ∈ z.asIdeal
    have e : evaluate f x i hi (Away.isLocalizationElem (isHomogeneous_X k i) hp) = 0 := by
      apply (hi.pow n).mul_left_inj.mp
      unfold Away.isLocalizationElem
      rw [read_poly,pow_one,he,zero_mul]
    rw [e]; exact Ideal.zero_mem _
  exact not_not.mp (closure_minimal h U.isOpen.isClosed_compl ha : a ∉ U)

lemma in_open {a : Space σ k} (i : σ) :
    a ∈ (openMap k i).opensRange ↔ X i ∉ a.asHomogeneousIdeal.toIdeal := by
  unfold openMap; erw [Proj.opensRange_awayι]; rfl

end
end OMA.Conic427324.PSpace

/-! ## 圆锥曲线族的四张仿射图 -/

namespace OMA.Conic427324.Bundle
noncomputable section
open Polynomial
variable {k R : Type} [Field k] [CommRing R]

def form {R : Type} [CommRing R] (t : R) (rev : Bool) (x : R) : R :=
  if rev then x * (1-t*x^3) * (1-t^2*x^3) else x * (x^3-t) * (x^3-t^2)

lemma map_form {S : Type} [CommRing S] (φ : R →+* S) (t x : R) (r : Bool) :
    φ (form t r x) = form (φ t) r (φ x) := by
  cases r <;> simp [form]

abbrev Plane (k : Type) [Field k] := Polynomial (Polynomial k)

def rhs (t : k) (r d : Bool) : Plane k :=
  let p := form (C (C t)) r (X : Plane k)
  if d then C (C t⁻¹)*(1-C X^2*p) else C (C t)*C X^2 + p

lemma deg_form {S : Type} [CommRing S] [IsDomain S] {c : S} (hc : c ≠ 0) (r : Bool) :
    natDegree (form (C c) r X) = 7 := by
  have deg (a : S) (ha : a ≠ 0) : natDegree (1-C a*X^3) = 3 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp [natDegree_mul (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)]
  cases r
  · simp only [form,Bool.false_eq_true,↓reduceIte]
    have h (a : S) : (X^3-C a) ≠ 0 := (monic_X_pow_sub_C a (by decide)).ne_zero
    rw [← C_pow, natDegree_mul (mul_ne_zero X_ne_zero (h _)) (h _), natDegree_mul X_ne_zero (h _)]
    rw [natDegree_X_pow_sub_C,natDegree_X_pow_sub_C,natDegree_X]
  · have hn (a : S) (ha : a ≠ 0) : (1-C a*X^3) ≠ 0 := by
      intro e; have h := deg a ha; rw [e,natDegree_zero] at h; contradiction
    simp only [form,↓reduceIte]
    rw [← C_pow, natDegree_mul (mul_ne_zero X_ne_zero (hn _ hc)) (hn _ (pow_ne_zero _ hc)),
      natDegree_mul X_ne_zero (hn _ hc), deg _ hc, deg _ (pow_ne_zero _ hc), natDegree_X]

lemma deg_rhs {t : k} (ht : t ≠ 0) (r d : Bool) : (rhs t r d).natDegree = 7 := by
  let p := form (C (C t)) r (X : Plane k)
  have hd : p.natDegree = 7 := deg_form (C_ne_zero.mpr ht) _
  have hn : p ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; contradiction
  cases d
  · change natDegree (C (C t)*C X^2+p) = 7
    rw [← C_pow, ← C_mul,natDegree_add_eq_right_of_natDegree_lt,hd]
    rw [natDegree_C,hd]; decide
  · change natDegree (C (C t⁻¹)*(1-C X^2*p)) = 7
    have he : natDegree (C X^2*p) = 7 := by
      rw [← C_pow, natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) hn,hd]; simp
    have h : natDegree (1-C X^2*p) = 7 := by
      rw [natDegree_sub_eq_right_of_natDegree_lt,he]; simp [he]
    have h' : 1-C X^2*p ≠ 0 := by intro e; rw [e,natDegree_zero] at h; contradiction
    rw [natDegree_mul (C_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero ht))) h',natDegree_C,h,zero_add]

def quad (t : k) (r d : Bool) := X^2-C (rhs t r d)
abbrev Q (t : k) (r d : Bool) := AdjoinRoot (quad t r d)

lemma quad_domain {t : k} (ht : t ≠ 0) (r d : Bool) : IsDomain (Q t r d) := by
  let S := Plane k
  let E := FractionRing S
  have hm : (quad t r d).Monic := monic_X_pow_sub_C _ (by decide)
  apply AdjoinRoot.isDomain_of_prime
  apply Irreducible.prime
  apply hm.isPrimitive.irreducible_of_irreducible_map_of_injective (IsFractionRing.injective S E)
  rw [quad, Polynomial.map_sub, Polynomial.map_pow, map_X,map_C]
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b he
  have hi : IsIntegral S (b^2) := by rw [he]; exact isIntegral_algebraMap
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  have e : a^2 = rhs t r d := IsFractionRing.injective S E (by rw [map_pow,ha,he])
  have h := deg_rhs ht r d
  rw [← e, natDegree_pow] at h
  omega

variable (t : k) (r d : Bool)
def x : Q t r d := AdjoinRoot.of _ X
def z : Q t r d := AdjoinRoot.of _ (C X)
def y : Q t r d := AdjoinRoot.root _

def Eqn {R : Type} [CommRing R] (t : R) (r d : Bool) (x y z : R) : Prop :=
  if d then 1 - t*y^2 = z^2*form t r x else y^2 - t*z^2 = form t r x

lemma eval_rhs (f : Plane k →+* R) :
    f (rhs t r d) =
      if d then f (C (C t⁻¹))*(1-f (C X)^2 * form (f (C (C t))) r (f X))
      else f (C (C t))*f (C X)^2 + form (f (C (C t))) r (f X) := by
  cases d <;> simp only [rhs, Bool.false_eq_true, ↓reduceIte, map_form, map_mul, map_add,
    map_pow, map_sub,map_one]

lemma eval_quad_iff (ht : t ≠ 0) (f : Plane k →+* R) (u : R) :
    eval₂ f u (quad t r d) = 0 ↔ Eqn (f (C (C t))) r d (f X) u (f (C X)) := by
  simp only [quad,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,eval_rhs]
  have he : f (C (C t)) * f (C (C t⁻¹)) = 1 := by
    rw [← map_mul, ← C_mul, ← C_mul, mul_inv_cancel₀ ht, map_one, map_one, map_one]
  cases d <;> simp only [Eqn,Bool.false_eq_true,↓reduceIte] <;> constructor <;> intro h
  · linear_combination h
  · linear_combination h
  · linear_combination - f (C (C t)) * h + (f (C X)^2 * form (f (C (C t))) r (f X) - 1) * he
  · linear_combination - f (C (C t⁻¹)) * h - u^2 * he

lemma law (ht : t ≠ 0) :
    Eqn (algebraMap k (Q t r d) t) r d (x t r d) (y t r d) (z t r d) :=
  (eval_quad_iff t r d ht (AdjoinRoot.of _) _).mp (AdjoinRoot.eval₂_root _)

lemma quad_deg : (quad t r d).degree = 2 := by
  rw [quad, degree_X_pow_sub_C (by decide : 0 < 2)]; rfl

lemma x_ne : x t r d ≠ 0 :=
  (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero
    (f := quad t r d) (by rw [quad_deg]; norm_num))).mpr X_ne_zero

lemma z_ne : z t r d ≠ 0 :=
  (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero
    (f := quad t r d) (by rw [quad_deg]; norm_num))).mpr (C_ne_zero.mpr X_ne_zero)

lemma y_ne : y t r d ≠ 0 := by
  rw [y,← AdjoinRoot.mk_X]
  exact AdjoinRoot.mk_ne_zero_of_degree_lt (monic_X_pow_sub_C _ (by decide)) X_ne_zero
    (by rw [degree_X, degree_X_pow_sub_C (by decide : 0 < 2)]; norm_num)

lemma hom_ext {f g : Q t r d →+* R} (hc : ∀ a, f (algebraMap k _ a) = g (algebraMap k _ a))
    (hx : f (x t r d) = g (x t r d)) (hy : f (y t r d) = g (y t r d))
    (hz : f (z t r d) = g (z t r d)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hy
  apply Polynomial.ringHom_ext _ hx
  exact fun a ↦ DFunLike.congr_fun (Polynomial.ringHom_ext (f := (f.comp (AdjoinRoot.of _)).comp C)
    (g := (g.comp (AdjoinRoot.of _)).comp C) hc hz) a

lemma lift (ht : t ≠ 0) (j : k →+* R) (a b c : R) (he : Eqn (j t) r d a b c) :
    ∃ f : Q t r d →+* R, f.comp (algebraMap k _) = j ∧
      f (x t r d) = a ∧ f (y t r d) = b ∧ f (z t r d) = c := by
  let m := eval₂RingHom (eval₂RingHom j c) a
  have hm : eval₂ m b (quad t r d) = 0 := by
    rw [eval_quad_iff t r d ht]
    simpa only [m, coe_eval₂RingHom, eval₂_X, eval₂_C] using he
  let f := AdjoinRoot.lift m b hm
  have hf (q : Plane k) : f (AdjoinRoot.of _ q) = m q := AdjoinRoot.lift_of hm
  refine ⟨f, RingHom.ext (fun u ↦ ?_),?_,AdjoinRoot.lift_root hm,?_⟩
  · change f (AdjoinRoot.of _ (C (C u))) = _
    rw [hf]; simp [m]
  · rw [x,hf]; simp [m]
  · rw [z,hf]; simp [m]

lemma generated (A : Subring (Q t r d)) (h : ∀ a, algebraMap k _ a ∈ A)
    (hx : x t r d ∈ A) (hy : y t r d ∈ A) (hz : z t r d ∈ A) : ∀ u, u ∈ A := by
  have poly {S : Type} [CommRing S] (f : S[X] →+* Q t r d)
      (hc : ∀ a, f (C a) ∈ A) (hx : f X ∈ A) (u : S[X]) : f u ∈ A := by
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact A.mul_mem (hc _) (A.pow_mem hx _)
  intro u
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective u
  apply poly _ _ (by rw [AdjoinRoot.mk_X]; exact hy)
  intro q
  change AdjoinRoot.of (quad t r d) q ∈ A
  exact poly (AdjoinRoot.of _) (fun a ↦ poly ((AdjoinRoot.of _).comp C) h hz a) hx q

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {k L R : Type} [Field k] [Field L] [CommRing R] {t : k} {r d : Bool}

lemma map_eqn {S : Type} [CommRing S] (f : R →+* S) {a b c e : R}
    (h : Eqn a r d b c e) : Eqn (f a) r d (f b) (f c) (f e) := by
  cases d <;> simp only [Eqn,Bool.false_eq_true,↓reduceIte] at h ⊢
  all_goals simpa only [map_sub,map_mul,map_pow,map_one,map_form] using congrArg f h

lemma ring_push (ht : t ≠ 0) (j : k →+* L)
    (u : Q t r d →+* Q (j t) r d) (hu : u.comp (algebraMap k _) = (algebraMap L _).comp j)
    (hx : u (x t r d) = x (j t) r d) (hy : u (y t r d) = y (j t) r d)
    (hz : u (z t r d) = z (j t) r d)
    (a : Q t r d →+* R) (b : L →+* R) (he : a.comp (algebraMap k _) = b.comp j) :
    ∃! v : Q (j t) r d →+* R, v.comp u = a ∧ v.comp (algebraMap L _) = b := by
  have h := map_eqn a (law t r d ht)
  rw [← RingHom.comp_apply, he, RingHom.comp_apply] at h
  obtain ⟨v,hv,h1,h2,h3⟩ := lift (j t) r d ((map_ne_zero_iff j j.injective).mpr ht) b _ _ _ h
  refine ⟨v,⟨?_,hv⟩,?_⟩
  · apply hom_ext t r d
    · intro c
      rw [← RingHom.comp_apply, RingHom.comp_assoc, hu, ← RingHom.comp_assoc, hv, ← he]
      rfl
    · rw [RingHom.comp_apply,hx,h1]
    · rw [RingHom.comp_apply,hy,h2]
    · rw [RingHom.comp_apply,hz,h3]
  · rintro v' ⟨h',h''⟩
    apply hom_ext (j t) r d
    · intro c; rw [← RingHom.comp_apply,← RingHom.comp_apply,h'',hv]
    · rw [h1,← hx,← RingHom.comp_apply,h']
    · rw [h2,← hy,← RingHom.comp_apply,h']
    · rw [h3,← hz,← RingHom.comp_apply,h']

lemma pushout_of_rings {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : A →+* C) (i : B →+* D) (j : C →+* D) (he : i.comp f = j.comp g)
    (H : ∀ {T : Type} [CommRing T] (u : B →+* T) (v : C →+* T), u.comp f = v.comp g →
      ∃! w : D →+* T, w.comp i = u ∧ w.comp j = v) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom i)
      (CommRingCat.ofHom j) := by
  have h (s : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom g)) :=
    H s.inl.hom s.inr.hom (CommRingCat.hom_ext_iff.mp s.condition)
  apply IsPushout.of_isColimit' ⟨CommRingCat.hom_ext he⟩
  refine PushoutCocone.IsColimit.mk _ (fun s ↦ CommRingCat.ofHom (h s).choose)
    (fun s ↦ CommRingCat.hom_ext (h s).choose_spec.1.1)
    (fun s ↦ CommRingCat.hom_ext (h s).choose_spec.1.2) ?_
  intro s m hm hn
  exact CommRingCat.hom_ext ((h s).choose_spec.2 m.hom
    ⟨CommRingCat.hom_ext_iff.mp hm,CommRingCat.hom_ext_iff.mp hn⟩)

lemma geometric (ht : t ≠ 0) (r d : Bool) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k (Q t r d)))) := by
  rw [GeometricallyIntegral.eq_geometrically]
  intro L _ g Z f s h
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  let j : k →+* L := φ.hom
  have hn := (map_ne_zero_iff j j.injective).mpr ht
  have : IsDomain (Q (j t) r d) := quad_domain hn _ _
  obtain ⟨u,hu,hx,hy,hz⟩ := lift t r d ht ((algebraMap L _).comp j) _ _ _ (law (j t) r d hn)
  have hp := pushout_of_rings _ _ _ _ hu (fun a b h ↦ ring_push ht j u hu hx hy hz a b h)
  have H := isPullback_SpecMap_of_isPushout _ _ _ _ hp
  exact IsIntegral.of_isIso (H.isoIsPullback _ _ h).hom
end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open Polynomial
variable {k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
variable {t : k} (r : Bool)

lemma form_sep (ht : t ≠ 0) (ht' : t ≠ t^2) : (form (C t) r X).Separable := by
  cases r
  · change (X * (X^3-C t) * (X^3-C t^2)).Separable
    rw [← C_pow]; exact separable_cubicPair ht (pow_ne_zero _ ht) ht'
  · have h : form (C t) true X = C t^3 * cubicPair t⁻¹ (t⁻¹^2) := by
      have e : C t * C t⁻¹ = (1 : k[X]) := by rw [← C_mul, mul_inv_cancel₀ ht,map_one]
      have h₁ : 1-C t*X^3 = -(C t)*(X^3-C t⁻¹) := by linear_combination -e
      have h₂ : 1-C t^2*X^3 = -(C t)^2*(X^3-C (t⁻¹^2)) := by
        rw [C_pow]; linear_combination -(C t * C t⁻¹ + 1) * e
      simp only [form,↓reduceIte,h₁,h₂,cubicPair]; ring
    rw [h]
    apply Separable.unit_mul (IsUnit.pow _ ((isUnit_iff_ne_zero.mpr ht).map _))
    exact separable_cubicPair (inv_ne_zero ht) (pow_ne_zero _ (inv_ne_zero ht))
      (by rw [inv_pow]; exact inv_injective.ne ht')

omit [CharZero k] in
lemma eval_form (t : k) (x : R) :
    aeval x (form (C t) r X) = form (algebraMap k R t) r x := by
  simpa using map_form (aeval x : k[X] →ₐ[k] R).toRingHom (C t) X r

lemma fix_eqn (ht : t ≠ 0) (ht' : t ≠ t^2) (d : Bool)
    (I : Ideal R) (hI : I^2 = ⊥) (a b c : R)
    (h : Eqn (algebraMap k (R ⧸ I) t) r d (Ideal.Quotient.mk I a)
      (Ideal.Quotient.mk I b) (Ideal.Quotient.mk I c)) :
    ∃ a' b' c' : R, a' ∈ I ∧ b' ∈ I ∧ c' ∈ I ∧
      Eqn (algebraMap k R t) r d (a+a') (b+b') (c+c') := by
  let m := Ideal.Quotient.mk I
  let T := algebraMap k R t
  have em : m T = algebraMap k (R ⧸ I) t := rfl
  cases d
  · have he : b^2 - T*c^2 - aeval a (form (C t) r X) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [eval_form]
      change m (b^2 - T*c^2 - form T r a) = 0
      rw [map_sub,map_sub,map_mul,map_pow,map_pow,map_form,em,sub_eq_zero]
      exact h
    obtain ⟨a',b',c',ha,hb,hc,e⟩ := correct_equation (form_sep r ht ht') I hI he
    rw [eval_form, sub_eq_zero] at e
    exact ⟨a',b',c',ha,hb,hc,e⟩
  · let p := form T r a
    let e := 1-T*b^2-c^2*p
    have he : e ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change m (1-T*b^2-c^2*form T r a) = 0
      rw [map_sub,map_sub,map_mul,map_pow,map_one,map_mul,map_pow,map_form,em,sub_eq_zero]
      exact h
    have he2 : e^2 = 0 := hI.le (Ideal.pow_mem_pow he 2)
    let v := algebraMap k R (2⁻¹)
    have hv : 2*v = 1 := by
      simpa only [v, map_mul, map_ofNat, map_one] using congrArg (algebraMap k R)
        (mul_inv_cancel₀ (by norm_num : (2:k) ≠ 0))
    refine ⟨0,b*v*e,c*v*e,I.zero_mem,I.mul_mem_left _ he,I.mul_mem_left _ he,?_⟩
    rw [add_zero]
    change 1-T*(b+b*v*e)^2 = (c+c*v*e)^2*p
    have eq : 1-T*b^2-c^2*p = e := rfl
    linear_combination (1+2*v*e)*eq - e*hv + (2*v-v^2*(T*b^2+c^2*p))*he2

lemma smooth (ht : t ≠ 0) (ht' : t ≠ t^2) (d : Bool) : Algebra.Smooth k (Q t r d) := by
  constructor
  · apply Algebra.FormallySmooth.iff_comp_surjective.mpr
    intro B _ _ I hI f
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f (x t r d))
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f (y t r d))
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (f (z t r d))
    have h := map_eqn f.toRingHom (law t r d ht)
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom, AlgHom.commutes, ← ha,← hb,← hc] at h
    obtain ⟨a',b',c',ha',hb',hc',e⟩ := fix_eqn r ht ht' d I hI a b c h
    obtain ⟨g,hg,ga,gb,gc⟩ := lift t r d ht (algebraMap k B) _ _ _ e
    let l : Q t r d →ₐ[k] B := { g with commutes' := fun u ↦ DFunLike.congr_fun hg u }
    refine ⟨l,?_⟩
    apply AlgHom.coe_ringHom_injective
    apply hom_ext t r d
    · intro u; simp
    · change Ideal.Quotient.mk I (g (x t r d)) = _
      rw [ga,map_add,ha,Ideal.Quotient.eq_zero_iff_mem.mpr ha',add_zero]; rfl
    · change Ideal.Quotient.mk I (g (y t r d)) = _
      rw [gb,map_add,hb,Ideal.Quotient.eq_zero_iff_mem.mpr hb',add_zero]; rfl
    · change Ideal.Quotient.mk I (g (z t r d)) = _
      rw [gc,map_add,hc,Ideal.Quotient.eq_zero_iff_mem.mpr hc',add_zero]; rfl
  · infer_instance
end
end OMA.Conic427324.Bundle

/-! ## 在九维射影空间中紧化，比较各图的概形闭包 -/

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace
variable {k R : Type} [Field k] [CommRing R]

abbrev Idx := Fin 10
abbrev Amb (k : Type) [CommRing k] := Space Idx k

def vec (r : Bool) (a b c w : R) : Idx → R :=
  if r then ![w*a^5,w*a^4,w*a^3,w*a^2,w*a,w,b*a,b,c*a,c]
  else ![w,w*a,w*a^2,w*a^3,w*a^4,w*a^5,b,b*a,c,c*a]

def idx (r d : Bool) : Idx :=
  if d then (if r then 7 else 6) else (if r then 5 else 0)

def row (r d : Bool) (a b c : R) : Idx → R :=
  if d then vec r a 1 b c else vec r a b c 1

lemma row_idx (r d : Bool) (a b c : R) : row r d a b c (idx r d) = 1 := by
  cases r <;> cases d <;> rfl

lemma map_row {S : Type} [CommRing S] (f : R →+* S) (r d : Bool) (a b c : R) :
    f ∘ row r d a b c = row r d (f a) (f b) (f c) := by
  ext j
  cases r <;> cases d <;> fin_cases j <;>
    simp [row,vec,Fin.reduceFinMk]

variable (t : k) (r d : Bool)
def coords : Idx → Q t r d := row r d (x t r d) (y t r d) (z t r d)
lemma coord_idx : coords t r d (idx r d) = 1 := row_idx ..
lemma coord_unit : IsUnit (coords t r d (idx r d)) := by rw [coord_idx]; exact isUnit_one

def immersion := pt (algebraMap k _) (coords t r d) (idx r d) (coord_unit t r d)

lemma coord_surjective : Function.Surjective
    (evaluate (algebraMap k _) (coords t r d) (idx r d) (coord_unit t r d)) := by
  let q := evaluate (algebraMap k _) (coords t r d) (idx r d) (coord_unit t r d)
  let U : Subring (Q t r d) := RingHom.range (R := Std k (idx r d)) (S := Q t r d) q
  have h (j : Idx) : coords t r d j ∈ U := by
    refine ⟨ratio k (idx r d) j,?_⟩
    simpa only [coord_idx,mul_one] using eval_r (algebraMap k _) (coords t r d)
      (idx r d) (coord_unit t r d) j
  have hc (a : k) : algebraMap k (Q t r d) a ∈ U :=
    ⟨coeffs k (idx r d) a,eval_c _ _ _ _ a⟩
  apply generated t r d U hc
  · cases r <;> cases d
    · simpa [coords,row,vec] using h 1
    · simpa [coords,row,vec] using h 7
    · simpa [coords,row,vec] using h 4
    · simpa [coords,row,vec] using h 6
  · cases r <;> cases d
    · exact h 6
    · exact h 8
    · exact h 7
    · exact h 9
  · cases r <;> cases d
    · exact h 8
    · exact h 0
    · exact h 9
    · exact h 5

lemma immersion_proj : immersion t r d ≫ proj Idx k =
    Spec.map (CommRingCat.ofHom (algebraMap k (Q t r d))) := pt_proj ..

lemma eval_immersion (φ : Q t r d →+* R) (j : k →+* R)
    (hj : φ.comp (algebraMap k _) = j)
    {a b c : R} (ha : φ (x t r d) = a) (hb : φ (y t r d) = b) (hc : φ (z t r d) = c) :
    Spec.map (CommRingCat.ofHom φ) ≫ immersion t r d =
      pt j (row r d a b c) (idx r d) (by rw [row_idx]; exact isUnit_one) := by
  rw [immersion,pt_map]
  have h : φ ∘ coords t r d = row r d a b c := by rw [coords,map_row,ha,hb,hc]
  subst j
  generalize_proofs h₁ h₂
  congr

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace
variable {k L : Type} [Field k] [Field L]

def Presents (j : k →+* L) (v : Idx → L) (p : Spec (.of L) ⟶ Amb k) : Prop :=
  ∃ (i : Idx) (hi : IsUnit (v i)), pt j v i hi = p

lemma Presents.at_idx {j : k →+* L} {v : Idx → L} {p : Spec (.of L) ⟶ Amb k}
    (h : Presents j v p) (i : Idx) (hi : IsUnit (v i)) : pt j v i hi = p := by
  obtain ⟨l,hl,rfl⟩ := h
  exact pt_eq ..

lemma Presents.rescale {j : k →+* L} {v w : Idx → L} {p : Spec (.of L) ⟶ Amb k}
    (h : Presents j v p) (c : L) (he : ∀ i, w i*c = v i) : Presents j w p := by
  obtain ⟨i,hi,rfl⟩ := h
  have hw : IsUnit (w i) := isUnit_of_mul_isUnit_left ((he i).symm ▸ hi : IsUnit (w i*c))
  refine ⟨i,hw,pt_scale j i hw hi ?_⟩
  intro l
  rw [← he i,← he l]; ring

lemma rev_form (r : Bool) (u a : L) (ha : a ≠ 0) :
    form u (!r) a⁻¹ = form u r a / a^8 := by
  cases r <;> simp [form] <;> field_simp

lemma rev_vec (r : Bool) (a b c w : L) (ha : a ≠ 0) (i : Idx) :
    vec (!r) a⁻¹ (b/a^4) (c/a^4) w i * a^5 = vec r a b c w i := by
  cases r <;> fin_cases i <;> simp [vec] <;> field_simp

lemma through_base {t : k} (ht : t ≠ 0) (j : k →+* L) (r d : Bool)
    {p : Spec (.of L) ⟶ Amb k} {a b c w : L}
    (hp : Presents j (vec r a b c w) p)
    (he : b^2 - j t*c^2 = w^2*form (j t) r a) (hb : b ≠ 0) (hw : w ≠ 0) :
    ∃ φ : Q t r d →+* L, Spec.map (CommRingCat.ofHom φ) ≫ immersion t r d = p := by
  cases d
  · have h : Eqn (j t) r false a (b/w) (c/w) := by
      change (b/w)^2 - j t*(c/w)^2 = _
      field_simp; linear_combination he
    obtain ⟨φ,hφ,hx,hy,hz⟩ := lift _ _ _ ht j _ _ _ h
    refine ⟨φ,?_⟩
    rw [eval_immersion _ _ _ φ j hφ hx hy hz]
    apply Presents.at_idx
    refine hp.rescale w ?_
    intro i
    cases r <;> fin_cases i <;> simp [row,vec] <;> field_simp
  · have h : Eqn (j t) r true a (c/b) (w/b) := by
      change 1-j t*(c/b)^2 = (w/b)^2*form (j t) r a
      field_simp; linear_combination he
    obtain ⟨φ,hφ,hx,hy,hz⟩ := lift _ _ _ ht j _ _ _ h
    refine ⟨φ,?_⟩
    rw [eval_immersion _ _ _ φ j hφ hx hy hz]
    apply Presents.at_idx
    refine hp.rescale b ?_
    intro i
    cases r <;> fin_cases i <;> simp [row,vec] <;> field_simp

lemma through_all {t : k} (ht : t ≠ 0) (j : k →+* L) (r : Bool)
    {p : Spec (.of L) ⟶ Amb k} {a b c w : L}
    (hp : Presents j (vec r a b c w) p)
    (he : b^2 - j t*c^2 = w^2*form (j t) r a) (ha : a ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0)
    (s d : Bool) :
    ∃ φ : Q t s d →+* L, Spec.map (CommRingCat.ofHom φ) ≫ immersion t s d = p := by
  by_cases h : s = r
  · subst s; exact through_base ht j r d hp he hb hw
  have h' : s = !r := by cases r <;> cases s <;> simp_all
  rw [h']
  apply through_base ht j (!r) d (hp.rescale (a^5) (rev_vec r a b c w ha)) _
    (div_ne_zero hb (pow_ne_zero _ ha)) hw
  rw [rev_form _ _ _ ha]
  field_simp; linear_combination he

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace
variable {k : Type} [Field k] {t : k}

lemma common_generic (ht : t ≠ 0) (r d s e : Bool) :
    (immersion t s e).ker ≤ (immersion t r d).ker := by
  have : IsDomain (Q t r d) := quad_domain ht r d
  let F := FractionRing (Q t r d)
  let φ := algebraMap (Q t r d) F
  let j := φ.comp (algebraMap k (Q t r d))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let p := Spec.map (CommRingCat.ofHom φ) ≫ immersion t r d
  have hp : Presents j (row r d (φ (x t r d)) (φ (y t r d)) (φ (z t r d))) p :=
    ⟨idx r d,by rw [row_idx]; exact isUnit_one, (eval_immersion t r d φ j rfl rfl rfl rfl).symm⟩
  have hx := (map_ne_zero_iff φ hφ).mpr (x_ne t r d)
  have hy := (map_ne_zero_iff φ hφ).mpr (y_ne t r d)
  have hz := (map_ne_zero_iff φ hφ).mpr (z_ne t r d)
  have h := map_eqn φ (law t r d ht)
  have hfactor : ∃ ψ : Q t s e →+* F, Spec.map (CommRingCat.ofHom ψ) ≫ immersion t s e = p := by
    cases d
    · apply through_all ht j r (b := φ (y t r false)) (c := φ (z t r false)) (w := 1)
        hp _ hx hy one_ne_zero
      rw [one_pow,one_mul]; exact h
    · apply through_all ht j r (b := 1) (c := φ (y t r true)) (w := φ (z t r true))
        hp _ hx one_ne_zero hz
      rw [one_pow]; exact h
  obtain ⟨ψ,hψ⟩ := hfactor
  have hdom := dense_spec φ hφ
  have hs := IsSchemeTheoreticallyDominant.of_isDominant (Spec.map (CommRingCat.ofHom φ))
  have hk := Scheme.Hom.le_ker_comp (Spec.map (CommRingCat.ofHom ψ)) (immersion t s e)
  rw [hψ] at hk
  unfold p at hk
  rwa [Scheme.Hom.ker_comp, hs.ker_eq_bot, Scheme.IdealSheafData.map_bot] at hk

abbrev closureSurface (t : k) := (immersion t false false).image
abbrev embed (t : k) : closureSurface t ⟶ Amb k := (immersion t false false).imageι
abbrev projection (t : k) := embed t ≫ proj Idx k

lemma charts (ht : t ≠ 0) (r d : Bool) :
    ∃ i : Spec (.of (Q t r d)) ⟶ closureSurface t, IsOpenImmersion i ∧
      i ≫ embed t = immersion t r d ∧
      ∀ z : closureSurface t, embed t z ∈ (openMap k (idx r d)).opensRange → z ∈ Set.range i := by
  let a := evaluate (algebraMap k _) (coords t r d) (idx r d) (coord_unit t r d)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom a)) :=
    IsClosedImmersion.spec_of_surjective _ (coord_surjective t r d)
  exact image_chart (immersion t false false) (openMap k (idx r d))
    (Spec.map (CommRingCat.ofHom a)) (le_antisymm
      (common_generic ht r d false false) (common_generic ht false false r d))

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace MvPolynomial
variable {k : Type} [Field k] {t : k}

def rel (t : k) (b c i j l m u v : Idx) : MvPolynomial Idx k :=
  (X b^2-C t*X c^2) - (X i*X j - C (t+t^2)*(X l*X m) + C (t^3)*(X u*X v))

lemma rel_deg (t : k) (b c i j l m u v : Idx) : (rel t b c i j l m u v).IsHomogeneous 2 :=
  let h := isHomogeneous_X k (σ := Idx)
  ((h b).pow 2 |>.sub (((h c).pow 2).C_mul _)).sub
    ((((h i).mul (h j)).sub (((h l).mul (h m)).C_mul _)).add (((h u).mul (h v)).C_mul _))

lemma rel_mem {I : Ideal (MvPolynomial Idx k)} [hI : I.IsPrime] (ht : t ≠ 0)
    {b c i j l m u v : Idx} (h : rel t b c i j l m u v ∈ I)
    (hb : X b ∈ I) (hj : X j ∈ I) (hlm : X l*X m ∈ I) (hu : X u ∈ I) : X c ∈ I := by
  have h' : X b^2-C t*X c^2 ∈ I := by
    apply (Submodule.sub_mem_iff_left I _).mp h
    exact I.add_mem (I.sub_mem (I.mul_mem_left _ hj) (I.mul_mem_left _ hlm))
      (I.mul_mem_left _ (I.mul_mem_right _ hu))
  have h'' := (Submodule.sub_mem_iff_right I (I.pow_mem_of_mem hb 2 (by decide))).mp h'
  have hh := (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr ht).map C)).mp h''
  exact hI.isRadical ⟨2,hh⟩

lemma rel_eval (ht : t ≠ 0) :
    let f := eval₂Hom (algebraMap k _) (coords t false false)
    f (rel t 6 8 2 5 0 4 0 1) = 0 ∧ f (rel t 7 9 4 5 1 5 0 3) = 0 := by
  have h : y t false false ^2 - algebraMap k _ t * z t false false ^2 =
      form (algebraMap k _ t) false (x t false false) := law t false false ht
  simp only [form,Bool.false_eq_true,↓reduceIte] at h
  dsimp only
  constructor
  · simp [rel,coords,row,vec]
    linear_combination h
  · simp [rel,coords,row,vec]
    linear_combination x t false false ^2 * h

lemma adjacent (i j l : Idx) (hj : i.val+1 = j.val) (hl : j.val+1 = l.val) (hl' : l.val ≤ 5) :
    eval₂Hom (algebraMap k _) (coords t false false) (X j^2-X i*X l) = 0 := by
  have h (a : Idx) (ha : a.val ≤ 5) : coords t false false a = x t false false ^ a.val := by
    fin_cases a <;> simp_all [coords,row,vec]
  rw [map_sub,map_pow,map_mul,eval₂Hom_X',eval₂Hom_X',eval₂Hom_X',
    h i (by omega), h j (by omega), h l hl',← pow_mul,← pow_add,
    show j.val*2 = i.val+l.val by omega,sub_self]

lemma covered (ht : t ≠ 0) (a : closureSurface t) :
    ∃ r d, embed t a ∈ (openMap k (idx r d)).opensRange := by
  by_contra! h
  have hm (r d : Bool) : X (idx r d) ∈ (embed t a).asHomogeneousIdeal.toIdeal :=
    not_not.mp (fun e ↦ h r d ((in_open _).mpr e))
  let I := (embed t a).asHomogeneousIdeal.toIdeal
  have h₀ : (X 0 : MvPolynomial Idx k) ∈ I := hm false false
  have h₅ : (X 5 : MvPolynomial Idx k) ∈ I := hm true false
  have h₆ : (X 6 : MvPolynomial Idx k) ∈ I := hm false true
  have h₇ : (X 7 : MvPolynomial Idx k) ∈ I := hm true true
  have ha : embed t a ∈ closure (Set.range (immersion t false false)) := by
    rw [← Scheme.Hom.support_ker, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨a,rfl⟩
  have hz {p : MvPolynomial Idx k} (hd : p.IsHomogeneous 2)
      (he : eval₂Hom (algebraMap k _) (coords t false false) p = 0) : p ∈ I :=
    vanishes _ _ _ (coord_unit t false false) (by decide : 0 < 2) hd he ha
  have hp : I.IsPrime := (embed t a).isPrime
  have step (i j l : Idx) (h₁ : i.val+1 = j.val) (h₂ : j.val+1 = l.val) (h₃ : l.val ≤ 5)
      (hi : X i ∈ I) : X j ∈ I := by
    have hd : (X j^2-X i*X l : MvPolynomial Idx k).IsHomogeneous 2 :=
      ((isHomogeneous_X k j).pow 2).sub ((isHomogeneous_X k i).mul (isHomogeneous_X k l))
    exact hp.isRadical ⟨2,(Submodule.sub_mem_iff_left I (I.mul_mem_right (X l) hi)).mp
      (hz hd (adjacent _ _ _ h₁ h₂ h₃))⟩
  have h₁ := step 0 1 2 rfl rfl (by decide) h₀
  have h₂ := step 1 2 3 rfl rfl (by decide) h₁
  have h₃ := step 2 3 4 rfl rfl (by decide) h₂
  have h₄ := step 3 4 5 rfl rfl (by decide) h₃
  have h₈ := rel_mem ht (hz (rel_deg _ _ _ _ _ _ _ _ _) (rel_eval ht).1) h₆ h₅
    (I.mul_mem_right _ h₀) h₀
  have h₉ := rel_mem ht (hz (rel_deg _ _ _ _ _ _ _ _ _) (rel_eval ht).2) h₇ h₅
    (I.mul_mem_left _ h₅) h₀
  obtain ⟨i,hi⟩ := covers (embed t a)
  apply (in_open i).mp hi
  change X i ∈ I
  fin_cases i <;> assumption

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace
variable {k : Type} [Field k] {t : k}

lemma geom_dense {X Y : Scheme} (i : Y ⟶ X) [QuasiCompact i]
    [IsSchemeTheoreticallyDominant i] (f : X ⟶ Spec (.of k))
    (h : GeometricallyIntegral (i ≫ f)) : GeometricallyIntegral f := by
  rw [GeometricallyIntegral.eq_geometrically] at h ⊢
  intro L _ g Z a b hp
  have : Flat g := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective g
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let : Algebra k L := φ.hom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k L)
  have : Flat a := MorphismProperty.of_isPullback hp.flip ‹Flat g›
  have : IsIntegral (pullback i a) :=
    h g _ _ ((IsPullback.of_hasPullback i a).paste_vert hp)
  let q := pullback.snd i a
  have : IsReduced Z := IsSchemeTheoreticallyDominant.isReduced q
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def,Set.top_eq_univ, ← q.denseRange.closure_eq]
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ q.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma properties [CharZero k] (ht : t ≠ 0) (ht' : t ≠ t^2) :
    Smooth (projection t) ∧ GeometricallyIntegral (projection t) := by
  choose i hi he hc using fun p : Bool × Bool ↦ charts ht p.1 p.2
  let 𝒰 : (closureSurface t).OpenCover := .mkOfCovers (Bool × Bool)
    (fun p ↦ Spec (.of (Q t p.1 p.2))) i (by
      intro a
      obtain ⟨r,d,h⟩ := covered ht a
      exact ⟨(r,d),hc (r,d) a h⟩) hi
  constructor
  · have : ∀ p, IsAffine (𝒰.X p) := by
      intro p
      change IsAffine (Spec (.of (Q t p.1 p.2)))
      infer_instance
    refine HasRingHomProperty.of_source_openCover (P := @Smooth) 𝒰 ?_
    intro p
    refine HasRingHomProperty.appTop @Smooth (𝒰.f p ≫ projection t) ?_
    change Smooth (i p ≫ embed t ≫ proj Idx k)
    erw [← Category.assoc,he p,immersion_proj, HasRingHomProperty.Spec_iff (P := @Smooth)]
    change RingHom.Smooth (algebraMap k (Q t p.1 p.2))
    rw [RingHom.smooth_algebraMap]
    exact smooth _ ht ht' _
  · have : IsReduced (closureSurface t) := by
      rw [IsReduced.iff_of_openCover _ 𝒰]
      intro p
      have : IsDomain (Q t p.1 p.2) := quad_domain ht _ _
      change IsReduced (Spec (.of (Q t p.1 p.2)))
      infer_instance
    let u := (immersion t false false).toImage
    have : IsSchemeTheoreticallyDominant u := .of_isDominant u
    apply geom_dense u
    unfold u projection embed
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,immersion_proj]
    exact geometric ht _ _

end
end OMA.Conic427324.Bundle

/-! ## 消去多项式坐标的公因子，沿射影直线的两张标准图粘合 -/

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace Polynomial
variable {k L F : Type} [Field k] [Field L] [Field F]

open Submodule.IsPrincipal in
lemma primitive (v : Idx → L[X]) (h : ∃ i, v i ≠ 0) :
    ∃ (w : Idx → L[X]) (d : L[X]), Ideal.span (Set.range w) = ⊤ ∧ ∀ i, v i = d * w i := by
  let I := Ideal.span (Set.range v)
  let d := generator I
  have hd (i) : d ∣ v i := (mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨i,rfl⟩)
  choose w hw using hd
  have hn : d ≠ 0 := by
    obtain ⟨i,hi⟩ := h
    intro e
    exact hi (by rw [hw,e,zero_mul])
  let J := Ideal.span (Set.range w)
  have hm (z : L[X]) (hz : z ∈ I) : ∃ a ∈ J, z = d*a := by
    induction hz using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact ⟨w i,Ideal.subset_span ⟨i,rfl⟩,hw i⟩
    | zero => exact ⟨0,J.zero_mem,(mul_zero _).symm⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := hb
      exact ⟨_,J.add_mem ha hb,(mul_add _ _ _).symm⟩
    | smul c _ _ ha =>
      obtain ⟨a,ha,rfl⟩ := ha
      exact ⟨_,J.mul_mem_left c ha,mul_left_comm ..⟩
  obtain ⟨a,ha,he⟩ := hm d (generator_mem I)
  have : 1 = a := mul_left_cancel₀ hn ((mul_one _).trans he)
  exact ⟨w,d,(Ideal.eq_top_iff_one J).mpr (this.symm ▸ ha : (1 : L[X]) ∈ J),hw⟩

lemma aff_line (j : k →+* L) (w : Idx → L[X]) (hw : Ideal.span (Set.range w) = ⊤) :
    ∃ f : Spec (.of L[X]) ⟶ Amb k, ∀ {F : Type} [Field F] (u : L[X] →+* F),
      Presents (u.comp (C.comp j)) (u ∘ w) (Spec.map (CommRingCat.ofHom u) ≫ f) := by
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of L[X]) w hw).openCover
  let m (i) := algebraMap L[X] (Localization.Away (w i))
  have hu (i) : IsUnit ((m i ∘ w) i) := IsLocalization.Away.algebraMap_isUnit _
  let a : ∀ i, 𝒰.X i ⟶ Amb k := fun i ↦ pt ((m i).comp (C.comp j)) (m i ∘ w) i (hu i)
  have ha {R : Type} [CommRing R] (u : L[X] →+* R) (i : Idx) (hi : IsUnit (u (w i))) :
      ∃ b : Spec (.of R) ⟶ 𝒰.X i, b ≫ 𝒰.f i = Spec.map (CommRingCat.ofHom u) ∧
        b ≫ a i = pt (u.comp (C.comp j)) (u ∘ w) i hi := by
    let l := Localization.awayLift u (w i) hi
    have hl : l.comp (m i) = u := IsLocalization.Away.lift_comp _ _
    refine ⟨Spec.map (CommRingCat.ofHom l),?_,?_⟩
    · change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (m i)) = _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hl)
    · unfold a
      erw [pt_map]
      have hv : l ∘ (m i ∘ w) = u ∘ w := congrArg (fun e : L[X] →+* R ↦ e ∘ w) hl
      simp only [← RingHom.comp_assoc,hl,hv]
  have hcompat (i l : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f l) ≫ a i = pullback.snd _ _ ≫ a l := by
    let T := pullback (𝒰.f i) (𝒰.f l)
    let q := pullback.fst (𝒰.f i) (𝒰.f l)
    let r := pullback.snd (𝒰.f i) (𝒰.f l)
    apply T.affineCover.hom_ext
    intro z
    let c := T.affineCover.f z
    let e := (T.affineCover.X z).isoSpec.inv ≫ c
    rw [← cancel_epi (T.affineCover.X z).isoSpec.inv,← Category.assoc,← Category.assoc _ c]
    obtain ⟨u,huq⟩ := Spec.map_surjective (e ≫ q ≫ 𝒰.f i)
    have hstep (b : 𝒰.I₀) (v : _ ⟶ 𝒰.X b) (hb : v ≫ 𝒰.f b = Spec.map u) :
        ∃ h, v ≫ a b = pt (u.hom.comp (C.comp j)) (u.hom ∘ w) b h := by
      obtain ⟨g,hg⟩ := Spec.map_surjective (R := .of (Localization.Away (w b))) v
      have hbb := hb
      rw [← hg] at hb
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (m b)) = _ at hb
      rw [← Spec.map_comp, Spec.map_inj] at hb
      have h : IsUnit (u.hom (w b)) := by rw [← hb]; exact (hu b).map g.hom
      obtain ⟨b',hb',ha'⟩ := ha u.hom b h
      have : v = b' := (cancel_mono (𝒰.f b)).mp (hbb.trans hb'.symm)
      exact ⟨h,this.symm ▸ ha'⟩
    obtain ⟨h₁,h₁'⟩ := hstep i (e ≫ q) (by rw [Category.assoc]; exact huq.symm)
    obtain ⟨h₂,h₂'⟩ := hstep l (e ≫ r) (by rw [Category.assoc,huq]; unfold q r; rw [pullback.condition])
    exact (Category.assoc e q _).symm.trans (h₁'.trans
      ((pt_eq _ _ _ _ _ _).trans (h₂'.symm.trans (Category.assoc e r _))))
  refine ⟨𝒰.glueMorphisms a hcompat,?_⟩
  intro F _ u
  have h : ∃ i, u (w i) ≠ 0 := by
    by_contra! e
    have : Ideal.span (Set.range w) ≤ RingHom.ker u :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr e)
    rw [hw,top_le_iff] at this
    exact RingHom.ker_ne_top u this
  obtain ⟨i,hi⟩ := h
  obtain ⟨b,hb,hb'⟩ := ha u i (isUnit_iff_ne_zero.mpr hi)
  refine ⟨i,isUnit_iff_ne_zero.mpr hi,?_⟩
  erw [← hb, Category.assoc,𝒰.ι_glueMorphisms a hcompat i,hb']

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.PSpace
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
variable (L : Type) [Field L]

abbrev Line := Space (Fin 2) L
def lineVec (i j : Fin 2) : L[X] := if i = j then 1 else X
lemma line_unit (i : Fin 2) : IsUnit (lineVec L i i) := by simp [lineVec]
def line (i : Fin 2) : Spec (.of L[X]) ⟶ Line L := pt C (lineVec L i) i (line_unit L i)
lemma line_proj (i : Fin 2) :
    line L i ≫ proj (Fin 2) L = Spec.map (CommRingCat.ofHom C) := pt_proj ..

lemma iso_eval (i : Fin 2) :
    IsIso (Spec.map (CommRingCat.ofHom (evaluate C (lineVec L i) i (line_unit L i)))) := by
  let u := evaluate C (lineVec L i) i (line_unit L i)
  let v := eval₂RingHom (coeffs L i) (ratio L i (1-i))
  have hr (j) : u (ratio L i j) = lineVec L i j := by
    simpa [u,lineVec] using eval_r C (lineVec L i) i (line_unit L i) j
  have hc (a) : u (coeffs L i a) = C a := eval_c ..
  have hv (a) : v (C a) = coeffs L i a := by simp [v]
  have hx : v X = ratio L i (1-i) := by simp [v]
  have e : v.comp u = RingHom.id _ := by
    refine std_ext (fun c ↦ ?_) (fun j ↦ ?_)
    · rw [RingHom.comp_apply,hc,hv]; rfl
    rw [RingHom.comp_apply,hr,RingHom.id_apply,lineVec]
    split
    · subst j; rw [map_one,ratio_eq]
    · rw [hx,show 1-i = j by fin_cases i <;> fin_cases j <;> trivial]
  have e' : u.comp v = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [RingHom.comp_apply,hv,hc]; rfl
    · rw [RingHom.comp_apply,hx,hr,lineVec,if_neg (show i ≠ 1-i by fin_cases i <;> decide)]
      rfl
  refine ⟨Spec.map (CommRingCat.ofHom v),?_,?_⟩
  · rw [← Spec.map_comp, show CommRingCat.ofHom v ≫ CommRingCat.ofHom u = 𝟙 _ from
      CommRingCat.hom_ext e',Spec.map_id]
  · rw [← Spec.map_comp, show CommRingCat.ofHom u ≫ CommRingCat.ofHom v = 𝟙 _ from
      CommRingCat.hom_ext e,Spec.map_id]

instance (i : Fin 2) : IsOpenImmersion (line L i) := by
  have := iso_eval L i
  unfold line pt; infer_instance

def lineCover : (Line L).OpenCover := .mkOfCovers (Fin 2) _ (line L) (by
  intro x
  obtain ⟨i,y,hy⟩ := covers x
  have := iso_eval L i
  let a := Spec.map (CommRingCat.ofHom (evaluate C (lineVec L i) i (line_unit L i)))
  exact ⟨i,inv a y,by change (inv a ≫ a ≫ openMap L i) y = x; rwa [IsIso.inv_hom_id_assoc]⟩)

end
end OMA.Conic427324.PSpace

namespace OMA.Conic427324.PSpace
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
variable (L : Type) [Field L]

abbrev FunField := FractionRing L[X]
abbrev toF := algebraMap L[X] (FunField L)
def rev := eval₂RingHom ((toF L).comp C) (toF L X)⁻¹
lemma revC : (rev L).comp C = (toF L).comp C := by
  ext a; simp [rev]

lemma cross :
    Spec.map (CommRingCat.ofHom (rev L)) ≫ line L 0 =
    Spec.map (CommRingCat.ofHom (toF L)) ≫ line L 1 := by
  have ht : toF L X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero
  have h : IsUnit ((toF L ∘ lineVec L 1) 0) := isUnit_iff_ne_zero.mpr ht
  rw [line,line,pt_map,pt_map,revC,← pt_eq _ _ 0 1 h]
  apply pt_scale
  intro j
  fin_cases j <;> simp [rev,lineVec,ht]

lemma glue_two {Y : Scheme} [Y.IsSeparated] (a b : Spec (.of L[X]) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (rev L)) ≫ a =
      Spec.map (CommRingCat.ofHom (toF L)) ≫ b) :
    ∃ c : Line L ⟶ Y, line L 0 ≫ c = a ∧ line L 1 ≫ c = b := by
  let u := line L 0
  let v := line L 1
  let q := pullback.lift _ _ (cross L)
  have : IsDominant (q ≫ pullback.snd u v) := by
    unfold q u v; rw [pullback.lift_snd]
    exact dense_spec _ (IsFractionRing.injective _ _)
  have : IsDominant q := IsDominant.of_comp_of_isOpenImmersion q (pullback.snd u v)
  have : IsReduced (pullback u v) := isReduced_of_isOpenImmersion (pullback.fst u v)
  have hab : pullback.fst u v ≫ a = pullback.snd _ _ ≫ b := by
    apply ext_of_isDominant q
    unfold q u v
    rw [pullback.lift_fst_assoc,pullback.lift_snd_assoc,h]
  let 𝒰 := lineCover L
  let f₀ (i : Fin 2) := if i = 0 then a else b
  let f : ∀ i, 𝒰.X i ⟶ Y := f₀
  have he (i l : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f l) ≫ f i = pullback.snd _ _ ≫ f l := by
    by_cases e : i = l
    · subst l
      rw [show pullback.fst (𝒰.f i) (𝒰.f i) = pullback.snd _ _ from
        (cancel_mono _).mp pullback.condition]
    change Fin 2 at i l
    fin_cases i <;> fin_cases l
    · exact (e rfl).elim
    · exact hab
    · change pullback.fst v u ≫ b = pullback.snd _ _ ≫ a
      have ee := congrArg (fun m ↦ pullback.lift (pullback.snd v u) (pullback.fst v u)
        pullback.condition.symm ≫ m) hab
      simpa only [pullback.lift_snd_assoc,pullback.lift_fst_assoc] using ee.symm
    · exact (e rfl).elim
  exact ⟨𝒰.glueMorphisms f he,𝒰.ι_glueMorphisms f he (0 : Fin 2),
    𝒰.ι_glueMorphisms f he (1 : Fin 2)⟩
end
end OMA.Conic427324.PSpace

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace Polynomial
variable {k L : Type} [Field k] [Field L] {V : Scheme} (m : V ⟶ Amb k) [IsClosedImmersion m]

lemma affine_poly (j : k →+* L) (v : Idx → L[X]) (h : ∃ i, v i ≠ 0) :
    ∃ f : Spec (.of L[X]) ⟶ Amb k, (∀ {F : Type} [Field F] (u : L[X] →+* F),
      ∃ w, Presents (u.comp (C.comp j)) w (Spec.map (CommRingCat.ofHom u) ≫ f)) ∧
      ∀ {F : Type} [Field F] (u : L[X] →+* F) (p : Spec (.of F) ⟶ Amb k),
      Presents (u.comp (C.comp j)) (u ∘ v) p → Spec.map (CommRingCat.ofHom u) ≫ f = p := by
  obtain ⟨w,d,hw,hd⟩ := primitive v h
  obtain ⟨f,hf⟩ := aff_line j w hw
  refine ⟨f,fun u ↦ ⟨_,hf u⟩,?_⟩
  intro F _ u p hp
  have hp' : Presents (u.comp (C.comp j)) (u ∘ w) p :=
    hp.rescale (u d) (fun i ↦ by simp only [Function.comp_apply,hd,map_mul,mul_comm])
  obtain ⟨i,hi,he⟩ := hf u
  exact he.symm.trans (hp'.at_idx i hi)

lemma generic_extend (j : k →+* L) (p : Spec (.of (FunField L)) ⟶ Amb k)
    (h : ∃ w, Presents ((toF L).comp (C.comp j)) w p) :
    ∃ f : Spec (.of L[X]) ⟶ Amb k, Spec.map (CommRingCat.ofHom (toF L)) ≫ f = p := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors L[X]) w
  choose v hv using hb
  have hn : toF L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero b.2)
  have hv' : Presents ((toF L).comp (C.comp j)) (toF L ∘ v) p := by
    refine hw.rescale (toF L b)⁻¹ ?_
    intro i
    change toF L (v i) * _ = _
    rw [hv, Algebra.smul_def]
    change toF L b * _ * _ = _
    field_simp
  have hvn : ∃ i, v i ≠ 0 := by
    obtain ⟨i,hi,_⟩ := hv'
    exact ⟨i,fun e ↦ hi.ne_zero (by simp [e])⟩
  obtain ⟨f,_,hf⟩ := affine_poly j v hvn
  exact ⟨f,hf _ _ hv'⟩

lemma lift_affine {f : Spec (.of L[X]) ⟶ Amb k} (p : Spec (.of (FunField L)) ⟶ V)
    (h : Spec.map (CommRingCat.ofHom (toF L)) ≫ f = p ≫ m) :
    ∃ a : Spec (.of L[X]) ⟶ V, a ≫ m = f := by
  have hd := dense_spec (toF L) (IsFractionRing.injective _ _)
  have hs := IsSchemeTheoreticallyDominant.of_isDominant (Spec.map (CommRingCat.ofHom (toF L)))
  have hk := Scheme.Hom.le_ker_comp p m
  rw [← h,Scheme.Hom.ker_comp,hs.ker_eq_bot,Scheme.IdealSheafData.map_bot] at hk
  exact ⟨IsClosedImmersion.lift m f hk,IsClosedImmersion.lift_fac ..⟩

set_option maxHeartbeats 800000 in
lemma polynomial_curve (j : k →+* L) (v : Idx → L[X])
    (p : Spec (.of (FunField L)) ⟶ V)
    (hp : Presents ((toF L).comp (C.comp j)) (toF L ∘ v) (p ≫ m)) :
    ∃ c : Line L ⟶ V, c ≫ m ≫ proj Idx k = proj (Fin 2) L ≫ Spec.map (CommRingCat.ofHom j) ∧
      ∀ (x : L) (a : Spec (.of L) ⟶ V), Presents j (evalRingHom x ∘ v) (a ≫ m) →
        (Spec.map (CommRingCat.ofHom (evalRingHom x)) ≫ line L 0) ≫ c = a := by
  have hn : ∃ i, v i ≠ 0 := by
    obtain ⟨i,hi,_⟩ := hp
    exact ⟨i,fun e ↦ hi.ne_zero (by simp [e])⟩
  obtain ⟨f,hf,hv⟩ := affine_poly j v hn
  obtain ⟨a,ha⟩ := lift_affine m p (hv _ _ hp)
  let q := Spec.map (CommRingCat.ofHom (rev L)) ≫ a
  have hq : ∃ w, Presents ((toF L).comp (C.comp j)) w (q ≫ m) := by
    rw [show q ≫ m = Spec.map (CommRingCat.ofHom (rev L)) ≫ f by
      unfold q; rw [Category.assoc,ha], ← RingHom.comp_assoc,← revC,RingHom.comp_assoc]
    exact hf (rev L)
  obtain ⟨g,hg⟩ := generic_extend j _ hq
  obtain ⟨b,hb⟩ := lift_affine m q hg
  have he : q = Spec.map (CommRingCat.ofHom (toF L)) ≫ b := by
    rw [← cancel_mono m,Category.assoc _ b,hb,hg]
  have : V.IsSeparated := by
    constructor
    rw [← terminal.comp_from m]
    infer_instance
  obtain ⟨c,hc₀,hc₁⟩ := glue_two L a b he
  refine ⟨c,?_,?_⟩
  · have hd := dense_spec (toF L) (IsFractionRing.injective _ _)
    have aux (u : Spec (.of L[X]) ⟶ Amb k)
        (hu : ∃ w, Presents ((toF L).comp (C.comp j)) w
          (Spec.map (CommRingCat.ofHom (toF L)) ≫ u)) :
        u ≫ proj Idx k = Spec.map (CommRingCat.ofHom C) ≫ Spec.map (CommRingCat.ofHom j) := by
      obtain ⟨w,i,hi,hi'⟩ := hu
      apply ext_of_isDominant (Spec.map (CommRingCat.ofHom (toF L)))
      rw [← Category.assoc,← hi',pt_proj,← Spec.map_comp,← Spec.map_comp]
      rfl
    apply (lineCover L).hom_ext
    intro i
    change Fin 2 at i
    change line L i ≫ _ = line L i ≫ _
    rw [← Category.assoc,← Category.assoc (line L i) (proj _ _),line_proj L i]
    fin_cases i
    · erw [hc₀,← Category.assoc,ha]
      exact aux _ (hf _)
    · erw [hc₁,← Category.assoc,hb]
      apply aux; rw [hg]; exact hq
  · intro x y hy
    have hj : (evalRingHom x).comp (C.comp j) = j := by ext; simp
    rw [Category.assoc,hc₀,← cancel_mono m,Category.assoc,ha]
    exact hv _ _ (by rw [hj]; exact hy)

end
end OMA.Conic427324.Bundle

/-! ## 在两个端点分配零点重数，插值构造连接曲线 -/

namespace OMA.Conic427324.Bundle
noncomputable section
open Polynomial
variable {L : Type} [Field L]

def good (u v l r : L) : Prop :=
  (u ≠ 0 → l ≠ 0) ∧ (v ≠ 0 → r ≠ 0) ∧ (u = 0 → v = 0 → l = 0 ∧ r = 0)

lemma split_root (H : L[X]) (h : H ≠ 0) (x y u v : L) (hy : y ≠ x)
    (h₁ : H.eval x = 0 → u*v = 0)
    (h₂ : u = 0 → v = 0 → H.eval x = 0 ∧ (derivative H).eval x = 0) :
    ∃ p q : L[X], H = p*q ∧ good u v (p.eval x) (q.eval x) ∧ p.eval y ≠ 0 := by
  by_cases hu : u ≠ 0
  · refine ⟨1,H,(one_mul _).symm,⟨by simp,fun hv e ↦ mul_ne_zero hu hv (h₁ e),
      fun e ↦ (hu e).elim⟩,by simp⟩
  push Not at hu
  by_cases hv : v ≠ 0
  · obtain ⟨q,he,hq⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h x
    refine ⟨_,_,he,⟨fun hn ↦ (hn hu).elim,fun _ ↦ ?_,fun _ e ↦ (hv e).elim⟩,?_⟩
    · exact fun e ↦ hq (dvd_iff_isRoot.mpr e)
    · rw [eval_pow,eval_sub,eval_X,eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr hy)
  push Not at hv
  obtain ⟨hh,hd⟩ := h₂ hu hv
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot (p := H) (a := x)).mpr hh
  refine ⟨_,_,hq,⟨fun hn ↦ (hn hu).elim,fun hn ↦ (hn hv).elim,fun _ _ ↦ ⟨by simp,?_⟩⟩,?_⟩
  · simpa [hq,derivative_mul] using hd
  · simpa using sub_ne_zero.mpr hy

lemma split_two (H : L[X]) (h : H ≠ 0) (u v w a b c : L)
    (h₀ : u*v = w^2 * H.eval 0) (h₁ : a*b = c^2 * H.eval 1)
    (hw : u = 0 → v = 0 → w ≠ 0) (hc : a = 0 → b = 0 → c ≠ 0)
    (hd₀ : (derivative H).eval 0 = 0) (hd₁ : (derivative H).eval 1 = 0) :
    ∃ P Q : L[X], H = P*Q ∧ good u v (P.eval 0) (Q.eval 0) ∧
      good a b (P.eval 1) (Q.eval 1) := by
  obtain ⟨p,q,hpq,⟨hu,hv,hw'⟩,hp⟩ := split_root H h 0 1 u v one_ne_zero
    (by intro e; rw [h₀,e,mul_zero]) (by
      intro e f
      exact ⟨(mul_eq_zero.mp (h₀.symm.trans (by rw [e,zero_mul]))).resolve_left
        (pow_ne_zero _ (hw e f)),hd₀⟩)
  have hq : q ≠ 0 := by intro e; exact h (by rw [hpq,e,mul_zero])
  rw [hpq,eval_mul] at h₁
  obtain ⟨r,s,hrs,⟨ha,hb,hc'⟩,hr⟩ := split_root q hq 1 0 a b zero_ne_one
    (by intro e; rw [h₁,e,mul_zero,mul_zero]) (by
      intro e f
      have he := (mul_eq_zero.mp (h₁.symm.trans (by rw [e,zero_mul]))).resolve_left
        (pow_ne_zero _ (hc e f))
      have he' := (mul_eq_zero.mp he).resolve_left hp
      rw [hpq,derivative_mul,eval_add,eval_mul,eval_mul,he',mul_zero,zero_add] at hd₁
      exact ⟨he',(mul_eq_zero.mp hd₁).resolve_left hp⟩)
  rw [hrs,eval_mul] at hv hw'
  refine ⟨p*r,s,by rw [hpq,hrs,mul_assoc],?_,?_⟩
  · rw [eval_mul]
    exact ⟨fun hn ↦ mul_ne_zero (hu hn) hr,fun hn ↦ right_ne_zero_of_mul (hv hn),
      fun e f ↦ ⟨by rw [(hw' e f).1,zero_mul],(mul_eq_zero.mp (hw' e f).2).resolve_left hr⟩⟩
  · rw [eval_mul]
    exact ⟨fun hn ↦ mul_ne_zero hp (ha hn),hb,fun e f ↦
      ⟨by rw [(hc' e f).1,mul_zero],(hc' e f).2⟩⟩

lemma adjust {u v w l r : L} (h : good u v l r) (he : u*v = w^2*(l*r))
    (hw : u = 0 → v = 0 → w ≠ 0) :
    ∃ d e z : L, z ≠ 0 ∧ l*d^2 = z*u ∧ r*e^2 = z*v ∧ d*e = z*w := by
  by_cases hu : u ≠ 0
  · exact ⟨u,l*w,l*u,mul_ne_zero (h.1 hu) hu,by ring,by linear_combination -l * he,by ring⟩
  by_cases hv : v ≠ 0
  · exact ⟨r*w,v,r*v,mul_ne_zero (h.2.1 hv) hv,by linear_combination -r * he,by ring,by ring⟩
  push Not at hu hv
  obtain ⟨hl,hr⟩ := h.2.2 hu hv
  exact ⟨1,1,w⁻¹,inv_ne_zero (hw hu hv),by simp [hl,hu],by simp [hr,hv],
    by rw [one_mul,inv_mul_cancel₀ (hw hu hv)]⟩

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open Polynomial

def oct {R : Type} [CommRing R] (t a b : R) :=
  a*b*(a^3-t*b^3)*(a^3-t^2*b^3)

structure Fiber {L : Type} [Field L] (t : L) where
  a : L
  b : L
  u : L
  v : L
  w : L
  eqn : u*v = w^2 * oct t a b
  nz : u = 0 → v = 0 → w ≠ 0

variable {L : Type} [Field L] [CharZero L] {t : L}

lemma interpolate (a b c : L) :
    ∃ p : L[X], p.eval 0 = a ∧ p.eval 1 = b ∧ p.eval 2 = c ∧
      (derivative p).eval 0 = 0 ∧ (derivative p).eval 1 = 0 := by
  refine ⟨C a + C (b-a)*X^2*(3-2*X) + C ((c+4*b-5*a)/4)*X^2*(X-1)^2,?_⟩
  simp only [derivative_mul,derivative_pow,derivative_X,derivative_C,map_add,map_sub,
    derivative_ofNat,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero,
    eval_ofNat]
  norm_num
  ring

lemma oct_nonzero (t : L) : ∃ a : L, oct t a 1 ≠ 0 := by
  by_contra! h
  have he : (X * (X^3-C t) * (X^3-C (t^2)) : L[X]) = 0 := by
    apply Polynomial.funext
    intro x
    simpa [oct] using h x
  have hn (z : L) : X^3-C z ≠ 0 := by
    intro e
    have h' := congrArg (fun p : L[X] ↦ p.coeff 3) e
    simp [coeff_X_pow] at h'
  exact mul_ne_zero (mul_ne_zero X_ne_zero (hn _)) (hn _) he

omit [CharZero L] in
lemma oct_deriv (t x : L) (A B : L[X]) (ha : (derivative A).eval x = 0)
    (hb : (derivative B).eval x = 0) :
    (derivative (oct (C t) A B)).eval x = 0 := by
  simp [oct,derivative_mul,derivative_pow,ha,hb]

lemma path (p q : Fiber t) :
    ∃ A B U V W : L[X], U*V = W^2 * oct (C t) A B ∧ B ≠ 0 ∧ W ≠ 0 ∧
      (A.eval 0 = p.a ∧ B.eval 0 = p.b ∧ ∃ z : L, z ≠ 0 ∧
        U.eval 0 = z*p.u ∧ V.eval 0 = z*p.v ∧ W.eval 0 = z*p.w) ∧
      (A.eval 1 = q.a ∧ B.eval 1 = q.b ∧ ∃ z : L, z ≠ 0 ∧
        U.eval 1 = z*q.u ∧ V.eval 1 = z*q.v ∧ W.eval 1 = z*q.w) := by
  obtain ⟨a,ha⟩ := oct_nonzero t
  obtain ⟨A,hA,hA',hA2,dA,dA'⟩ := interpolate p.a q.a a
  obtain ⟨B,hB,hB',hB2,dB,dB'⟩ := interpolate p.b q.b 1
  let H := oct (C t) A B
  have hH (x) : H.eval x = oct t (A.eval x) (B.eval x) := by simp [H,oct]
  have hn : H ≠ 0 := by
    intro e
    apply ha
    rw [← hA2,← hB2,← hH,e,eval_zero]
  have he₀ : p.u*p.v = p.w^2 * H.eval 0 := by rw [hH,hA,hB,p.eqn]
  have he₁ : q.u*q.v = q.w^2 * H.eval 1 := by rw [hH,hA',hB',q.eqn]
  obtain ⟨P,Q,hPQ,h₀,h₁⟩ := split_two H hn _ _ _ _ _ _ he₀ he₁ p.nz q.nz
    (oct_deriv t _ _ _ dA dB) (oct_deriv t _ _ _ dA' dB')
  rw [hPQ,eval_mul] at he₀ he₁
  obtain ⟨d,e,z,hz,hd,he,hw⟩ := adjust h₀ he₀ p.nz
  obtain ⟨d',e',z',hz',hd',he',hw'⟩ := adjust h₁ he₁ q.nz
  obtain ⟨D,hD,hD',hD2,_⟩ := interpolate d d' 1
  obtain ⟨E,hE,hE',hE2,_⟩ := interpolate e e' 1
  refine ⟨A,B,P*D^2,Q*E^2,D*E,?_,?_,?_,⟨hA,hB,z,hz,?_⟩,⟨hA',hB',z',hz',?_⟩⟩
  · change _ = _ * H
    rw [hPQ]; ring
  · intro e; simp [e] at hB2
  · intro e
    have he : (D*E).eval 2 = 1 := by rw [eval_mul,hD2,hE2,one_mul]
    simp [e] at he
  · simpa only [eval_mul,eval_pow,hD,hE] using And.intro hd (And.intro he hw)
  · simpa only [eval_mul,eval_pow,hD',hE'] using And.intro hd' (And.intro he' hw')

end
end OMA.Conic427324.Bundle

/-! ## 由分裂的二次型回到射影坐标，验证整条曲线与两个端点 -/

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace
variable {k L R : Type} [Field k] [Field L] [CommRing R] {t : k}

def homogeneous (a b y z w : R) : Idx → R :=
  ![w*b^5,w*a*b^4,w*a^2*b^3,w*a^3*b^2,w*a^4*b,w*a^5,y*b,y*a,z*b,z*a]

def polar (δ a b u v w : R) : Idx → R :=
  homogeneous a b (δ*(u+v)) (u-v) (2*δ*w)

lemma map_polar {S : Type} [CommRing S] (φ : R →+* S) (δ a b u v w : R) :
    φ ∘ polar δ a b u v w = polar (φ δ) (φ a) (φ b) (φ u) (φ v) (φ w) := by
  funext i
  fin_cases i <;> simp [polar,homogeneous,map_ofNat]

lemma polar_scale {j : k →+* L} {p : Spec (.of L) ⟶ Amb k} {δ a b u v w : L}
    (h : Presents j (polar δ a b u v w) p) (c : L) (hc : c ≠ 0) :
    Presents j (polar δ a b (c*u) (c*v) (c*w)) p := by
  apply h.rescale c⁻¹
  intro i
  fin_cases i <;> simp [polar,homogeneous] <;> field_simp

lemma polar_point [CharZero L] {j : k →+* L} {p : Spec (.of L) ⟶ Amb k}
    {δ : L} (hd : δ^2 = j t) (hn : δ ≠ 0) (r : Bool) {a y z w : L}
    (hp : Presents j (vec r a y z w) p) (he : y^2-j t*z^2 = w^2 * form (j t) r a)
    (hw : y = 0 → w ≠ 0) :
    ∃ s : Fiber (j t), Presents j (polar δ s.a s.b s.u s.v s.w) p := by
  let A := if r then 1 else a
  let B := if r then a else 1
  have hform : oct (j t) A B = form (j t) r a := by
    cases r <;> simp [oct,A,B,form]
  have he' : (y+δ*z)*(y-δ*z) = w^2 * oct (j t) A B := by
    rw [hform,← he,← hd]; ring
  have hne (h₁ : y+δ*z = 0) (h₂ : y-δ*z = 0) : w ≠ 0 := by
    apply hw
    apply mul_left_cancel₀ (by norm_num : (2 : L) ≠ 0)
    linear_combination h₁ + h₂
  refine ⟨⟨A,B,y+δ*z,y-δ*z,w,he',hne⟩,?_⟩
  apply hp.rescale (2*δ)⁻¹
  intro i
  cases r <;> fin_cases i <;> simp [polar,homogeneous,A,B,vec] <;> field_simp <;> ring

lemma normalized {j : k →+* L} {a b y z w : L} (hb : b ≠ 0) (hw : w ≠ 0)
    (h : y^2-j t*z^2 = w^2 * oct (j t) a b) :
    Eqn (j t) false false (a/b) (y/(w*b^4)) (z/(w*b^4)) := by
  change (y/(w*b^4))^2 - j t*(z/(w*b^4))^2 =
    a/b * ((a/b)^3-j t) * ((a/b)^3-(j t)^2)
  unfold oct at h
  field_simp
  linear_combination h

lemma generic_point (ht : t ≠ 0) (j : k →+* L) {a b y z w : L} (hb : b ≠ 0) (hw : w ≠ 0)
    (h : y^2-j t*z^2 = w^2 * oct (j t) a b) :
    ∃ p : Spec (.of L) ⟶ closureSurface t, Presents j (homogeneous a b y z w) (p ≫ embed t) := by
  obtain ⟨i,_,hi,_⟩ := charts ht false false
  obtain ⟨φ,hφ,hx,hy,hz⟩ := lift _ _ _ ht j _ _ _ (normalized hb hw h)
  refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ i,?_⟩
  rw [Category.assoc,hi,eval_immersion t _ _ φ j hφ hx hy hz]
  generalize_proofs h'
  exact (show Presents j (row false false (a/b) (y/(w*b^4)) (z/(w*b^4))) _ from
    ⟨_,h',rfl⟩).rescale (w*b^5)⁻¹ (by
      intro l
      fin_cases l <;> simp [homogeneous,row,vec] <;> field_simp)

lemma generic_polar [CharZero L] (ht : t ≠ 0) (j : k →+* L) {δ a b u v w : L}
    (hd : δ^2 = j t) (hb : b ≠ 0) (hw : w ≠ 0) (h : u*v = w^2 * oct (j t) a b) :
    ∃ p : Spec (.of L) ⟶ closureSurface t, Presents j (polar δ a b u v w) (p ≫ embed t) := by
  have hn : δ ≠ 0 := by
    intro e; apply (map_ne_zero_iff j j.injective).mpr ht
    rw [← hd,e]; ring
  apply generic_point ht j hb (mul_ne_zero (mul_ne_zero (by norm_num) hn) hw)
  rw [← hd] at h ⊢
  linear_combination 4*δ^2*h

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace IsLocalRing
variable {k L : Type} [Field k] [Field L] [CharZero L] {t : k}

lemma point_fiber (ht : t ≠ 0) (j : k →+* L) {δ : L}
    (hd : δ^2 = j t) (hn : δ ≠ 0) (p : Spec (.of L) ⟶ closureSurface t)
    (hp : p ≫ projection t = Spec.map (CommRingCat.ofHom j)) :
    ∃ s : Fiber (j t), Presents j (polar δ s.a s.b s.u s.v s.w) (p ≫ embed t) := by
  obtain ⟨r,d,h⟩ := covered ht (p (closedPoint L))
  obtain ⟨i,hi,he,hc⟩ := charts ht r d
  have hsub : Set.range p ⊆ Set.range i := by
    rintro _ ⟨a,rfl⟩
    change a ∈ p ⁻¹ᵁ i.opensRange
    rw [Scheme.preimage_eq_top_of_closedPoint_mem p (hc _ h)]
    trivial
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift i p hsub)
  have e : Spec.map φ ≫ i = p := by rw [hφ,IsOpenImmersion.lift_fac]
  have hj : φ.hom.comp (algebraMap k (Q t r d)) = j := by
    unfold projection at hp
    rw [← e,Category.assoc,← Category.assoc i,he,immersion_proj,← Spec.map_comp,Spec.map_inj] at hp
    exact CommRingCat.hom_ext_iff.mp hp
  have hv : Presents j (row r d (φ.hom (x t r d)) (φ.hom (y t r d)) (φ.hom (z t r d)))
      (p ≫ embed t) := by
    rw [← e,Category.assoc,he]
    exact ⟨idx r d,by rw [row_idx]; exact isUnit_one,
      (eval_immersion t r d φ.hom j hj rfl rfl rfl).symm⟩
  have hl := map_eqn φ.hom (law t r d ht)
  rw [← RingHom.comp_apply,hj] at hl
  cases d
  · apply polar_point hd hn r (y := φ.hom (y t r false)) (z := φ.hom (z t r false)) (w := 1)
      hv _ (fun _ ↦ one_ne_zero)
    rw [one_pow,one_mul]; exact hl
  · apply polar_point hd hn r (y := 1) (z := φ.hom (y t r true)) (w := φ.hom (z t r true))
      hv _ (fun e ↦ (one_ne_zero e).elim)
    rw [one_pow]; exact hl

end
end OMA.Conic427324.Bundle

namespace OMA.Conic427324.Bundle
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PSpace Polynomial
variable {k L : Type} [Field k] [Field L] [CharZero L] {t : k}

omit [CharZero L] in
lemma anchor (x : L) : (Spec.map (CommRingCat.ofHom (evalRingHom x)) ≫ line L 0) ≫
    proj (Fin 2) L = 𝟙 _ := by
  rw [Category.assoc,line_proj,← Spec.map_comp]
  have h : (evalRingHom x).comp C = RingHom.id L := by ext; simp
  rw [show CommRingCat.ofHom C ≫ CommRingCat.ofHom (evalRingHom x) = 𝟙 _ from
    CommRingCat.hom_ext h,Spec.map_id]

lemma join [IsAlgClosed L] (ht : t ≠ 0) (j : k →+* L)
    (p q : Spec (.of L) ⟶ closureSurface t)
    (hp : p ≫ projection t = Spec.map (CommRingCat.ofHom j))
    (hq : q ≫ projection t = Spec.map (CommRingCat.ofHom j)) :
    ∃ (c : Line L ⟶ closureSurface t) (s u : Spec (.of L) ⟶ Line L),
      c ≫ projection t = proj (Fin 2) L ≫ Spec.map (CommRingCat.ofHom j) ∧
      s ≫ proj (Fin 2) L = 𝟙 _ ∧ u ≫ proj (Fin 2) L = 𝟙 _ ∧
      s ≫ c = p ∧ u ≫ c = q := by
  obtain ⟨δ,hd⟩ := IsAlgClosed.exists_pow_nat_eq (j t) (by decide : 0 < 2)
  have hn : δ ≠ 0 := by
    intro e; apply (map_ne_zero_iff j j.injective).mpr ht
    rw [← hd,e]; ring
  obtain ⟨a,ha⟩ := point_fiber ht j hd hn p hp
  obtain ⟨b,hb⟩ := point_fiber ht j hd hn q hq
  obtain ⟨A,B,U,V,W,h,hB,hW,⟨a₀,b₀,z,hz,u₀,v₀,w₀⟩,⟨a₁,b₁,z',hz',u₁,v₁,w₁⟩⟩ :=
    path a b
  let v := polar (C δ) A B U V W
  let J := (toF L).comp (C.comp j)
  have hδ : (toF L (C δ))^2 = J t := by rw [← map_pow,← C_pow,hd]; rfl
  have h' : toF L U * toF L V = (toF L W)^2 * oct (J t) (toF L A) (toF L B) := by
    simpa only [oct,map_mul,map_pow,map_sub,J,RingHom.comp_apply] using congrArg (toF L) h
  have hi : Function.Injective (toF L) := IsFractionRing.injective _ _
  obtain ⟨r,hr⟩ := generic_polar ht J hδ ((map_ne_zero_iff _ hi).mpr hB)
    ((map_ne_zero_iff _ hi).mpr hW) h'
  have hr' : Presents J (toF L ∘ v) (r ≫ embed t) := by unfold v; rw [map_polar]; exact hr
  obtain ⟨c,hc,hc'⟩ := polynomial_curve (embed t) j v r hr'
  refine ⟨c,_,_,hc,anchor 0,anchor 1,hc' 0 p ?_,hc' 1 q ?_⟩
  · unfold v
    rw [map_polar]
    simpa only [coe_evalRingHom,eval_C,a₀,b₀,u₀,v₀,w₀] using polar_scale ha z hz
  · unfold v
    rw [map_polar]
    simpa only [coe_evalRingHom,eval_C,a₁,b₁,u₁,v₁,w₁] using polar_scale hb z' hz'

end
end OMA.Conic427324.Bundle

/-! ## 把光滑射影曲面代入测试弧的局部障碍 -/

namespace OMA.Conic427324
noncomputable section
open OMA.S_mo_427324 AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing _root_.OMA.Conic427324.Bundle

local instance pointLocal : IsLocalRing L := local_field L

/-- 用第一张仿射图承载测试弧，另外三张图补全无穷远处。 -/
theorem conic_chart : ConicChart := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ht := parameter_ne_zero
  have ht' : parameter ≠ parameter^2 := fun e ↦
    parameter_nonsquare ((isSquare_iff_exists_sq _).mpr ⟨_,e⟩)
  obtain ⟨hf,hint⟩ := properties ht ht'
  refine ⟨closureSurface parameter,projection parameter,hf,hint,
    ⟨9,embed parameter,inferInstance,rfl⟩,?_,?_⟩
  · intro a b ha hb
    exact Bundle.join ht (algebraMap K GeometricField) a b ha hb
  obtain ⟨i,hi,he,_⟩ := charts ht false false
  let T := Q parameter false false
  let f := projection parameter
  let V := closureSurface parameter
  let g := Spec.map (CommRingCat.ofHom (algebraMap K T))
  have hif : i ≫ f = g := by
    unfold f projection
    rw [← Category.assoc,he,immersion_proj]
  intro Y Z hyz
  obtain ⟨q,hq,hx,hy,hz⟩ := Bundle.lift parameter false false ht genericArc s Y Z hyz
  let P := Spec.map (CommRingCat.ofHom q)
  refine ⟨P ≫ i, ?_, ?_⟩
  · change (P ≫ i) ≫ f = _
    rw [Category.assoc, hif]
    unfold P g fieldToGeneric
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hq)
  intro B _ _ j w hw d hd hd'
  have hmem : d (closedPoint B) ∈ i.opensRange := by
    change ∃ a, i a = _
    refine ⟨P (closedPoint L), ?_⟩
    have e := congrArg (fun k : fieldSpec ⟶ V ↦ k (closedPoint L)) hd'
    change (Spec.map (CommRingCat.ofHom w) ≫ d) (closedPoint L) =
      (P ≫ i) (closedPoint L) at e
    erw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Spec_closedPoint] at e
    exact e.symm
  have hsub : Set.range d ⊆ Set.range i := by
    rintro _ ⟨a,rfl⟩
    change a ∈ d ⁻¹ᵁ i.opensRange
    rw [Scheme.preimage_eq_top_of_closedPoint_mem d hmem]
    trivial
  let a := IsOpenImmersion.lift i d hsub
  have ha : a ≫ i = d := IsOpenImmersion.lift_fac i d hsub
  have he : a ≫ g = Spec.map (CommRingCat.ofHom j) := by
    rw [← hif, ← Category.assoc, ha, hd]
  have he' : Spec.map (CommRingCat.ofHom w) ≫ a = P := by
    rw [← cancel_mono i, Category.assoc, ha, hd']
  obtain ⟨b,hb⟩ := Spec.map_surjective a
  rw [← hb] at he he'
  unfold g at he
  unfold P at he'
  rw [← Spec.map_comp, Spec.map_inj] at he he'
  have hbj (r : K) : b.hom (algebraMap K T r) = j r :=
    DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he) r
  have hbw (r : T) : w (b.hom r) = q r :=
    DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he') r
  refine ⟨b.hom (x parameter false false),b.hom (y parameter false false),
    b.hom (z parameter false false),?_,(hbw _).trans hx,(hbw _).trans hy,(hbw _).trans hz⟩
  have eq := map_eqn b.hom (law parameter false false ht)
  rw [hbj] at eq
  exact eq

end
end OMA.Conic427324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427324.main) :=
  OMA.Conic427324.disproof_of_chart_and_specialization
    OMA.Conic427324.conic_chart OMA.Conic427324.symbol_specialization
