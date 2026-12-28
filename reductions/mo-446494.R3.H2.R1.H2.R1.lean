import OMAReductions.R_mo_446494_R3_H2_R1
import Mathlib

-- Reduction mo-446494.R3.H2.R1.H2.R1 of step mo-446494.R3.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
A descent for the four cubes problem

Take the four signed sums given in `contrasts`. Work at 3X and clear denominators.
A polynomial will be called primitive here if at least one coefficient is prime to 3.
The value at zero of each of the three differences has an extra factor of 3,
by the four cubes lemma of the parent reduction.

* If the total has no 3 in its denominator at 3X, `unitSum` gives a contradiction,
  with no restriction on the degrees or the denominators of the differences.
  In the descent the polynomial s has constant coefficient prime to 3.
  Two primitive differences would produce an isotropic pair modulo 3 at zero,
  even after stripping off common powers of X. A lone primitive difference
  can be replaced by the other root of a quadratic. This lowers the common
  denominator. At the last stage the linear coefficient gives a contradiction.
* Otherwise let p be the positive exponent left in the denominator of the total.
  Apply the same quadratic move until two differences are primitive.
  To stay over the integers we multiply through by the current total at each
  move, so its exponent k+1 is a power of two. The values on the grid j/3
  retain divisibility information throughout the descent.
* Diagonalize the resulting binary form using the sum and difference of the
  primitive pair. Its first argument and second coefficient can both be taken
  primitive. The exponent of 3 in the first coefficient is now forced to be
  twice the exponent in the second argument, or the odd exponent on the right.
  Evaluating at zero bounds both possibilities. The smallest odd case is
  impossible by `oddSmall`.

The two remaining questions concern representation of an explicit polynomial
by a diagonal binary quadratic form over the integers. The coefficients and
the right side are fixed by s, f and the scalar parameters. Only a and b are
the arguments of the form.
-/

namespace OMA.R_mo_446494_R3_H2_R1_H2_R1

open Polynomial

/-- Even exponent 2r. Both arguments of the reduced quadratic form are primitive. -/
def H1 : Prop := ∀ (p k r l : ℕ) (c : ℤ) (s f a b : ℤ[X]),
    let m := p*(k+1)
    let z := s^(k+1)
    let w := 3^(2*r)*f-z
    let g := z-w
    let t := 32*(3*X+4)*(s^k*(3^p*C c))^3 - (3^(2*r)*f)^3 - g^3
    0 < p → 2*r ≤ m → ¬ (3:ℤ) ∣ c →
    ¬ 3 ∣ s → ¬ 3 ∣ f → ¬ 3 ∣ g → ¬ 3 ∣ a → ¬ 3 ∣ b →
    (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c →
    (∃ i : ℕ, k+1 = 2^i) →
    (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) →
    ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
      (3:ℤ)^(m+1) ∣ w.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(r+l+1+m) * (val:ℚ)) ∧
      (3:ℤ)^((r+l+1+m)+1) ∣ a.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(l+1+m) * (val:ℚ)) ∧
      (3:ℤ)^((l+1+m)+1) ∣ b.eval 0) →
    f*a^2 + g*b^2 ≠ 3^(2*l+1)*t

/-- Odd exponent 2n+1. The first argument is primitive and the second may be divisible by 3. -/
def H2 : Prop := ∀ (p k n : ℕ) (c : ℤ) (s f a b : ℤ[X]),
    let m := p*(k+1)
    let z := s^(k+1)
    let w := 3^(2*n+1)*f-z
    let g := z-w
    let t := 32*(3*X+4)*(s^k*(3^p*C c))^3 - (3^(2*n+1)*f)^3 - g^3
    0 < p → 2 ≤ m → 2*n+1 ≤ m → ¬ (3:ℤ) ∣ c →
    ¬ 3 ∣ s → ¬ 3 ∣ f → ¬ 3 ∣ g → ¬ 3 ∣ a →
    (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c →
    (∃ i : ℕ, k+1 = 2^i) →
    (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) →
    ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
      (3:ℤ)^(m+1) ∣ w.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (val:ℚ)) ∧
      (3:ℤ)^((n+1+m)+1) ∣ a.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
      (3:ℤ)^(m+1) ∣ b.eval 0) →
    f*a^2 + 3*g*b^2 ≠ t

-- The total and the three pair differences are the four Hadamard coordinates.
lemma contrasts {R : Type*} [CommRing R] (a b c d : R) :
    16 * (a^3 + b^3 + c^3 + d^3) = (a+b+c+d)^3 +
      3 * (a+b+c+d) * ((a+b-c-d)^2 + (a+c-b-d)^2 + (a+d-b-c)^2) +
      6 * (a+b-c-d) * (a+c-b-d) * (a+d-b-c) := by ring

lemma zeroSqs (a b : (ZMod 3)) (h : a^2 + b^2 = 0) : a = 0 ∧ b = 0 := by
  revert a b
  decide

-- Reduce modulo 3 and divide both coordinates by X as long as they vanish at zero.
lemma noTieAux (s w : (ZMod 3)[X]) (hs : s.eval 0 ≠ 0) (hw : w.eval 0 = 0)
    (n : ℕ) (u v : (ZMod 3)[X]) (hu : u ≠ 0) (hn : u.natDegree ≤ n)
    (h : s * (u^2 + v^2) + 2*u*v*w = 0) : False := by
  induction n generalizing u v with
  | zero =>
    have h0 := congrArg (eval 0) h
    simp only [eval_add, eval_mul, eval_pow, hw, mul_zero, add_zero, eval_zero] at h0
    have hz := (zeroSqs _ _ ((mul_eq_zero.mp h0).resolve_left hs)).1
    apply hu
    rw [eq_C_of_natDegree_le_zero hn, coeff_zero_eq_eval_zero, hz, map_zero]
  | succ n ih =>
    have h0 := congrArg (eval 0) h
    simp only [eval_add, eval_mul, eval_pow, hw, mul_zero, add_zero, eval_zero] at h0
    obtain ⟨hu0, hv0⟩ := zeroSqs _ _ ((mul_eq_zero.mp h0).resolve_left hs)
    obtain ⟨a, rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero u).trans hu0)
    obtain ⟨b, rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero v).trans hv0)
    have ha : a ≠ 0 := right_ne_zero_of_mul hu
    rw [natDegree_X_mul ha] at hn
    apply ih a b ha (by omega)
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := (ZMod 3))))
    linear_combination h

lemma dvd3coeff (x : ℤ[X]) : 3 ∣ x ↔ ∀ i, 3 ∣ x.coeff i := by
  simpa using C_dvd_iff_dvd_coeff (3:ℤ) x

lemma threePrime : Prime (3 : ℤ[X]) := by
  simpa using prime_C_iff.mpr Int.prime_three

lemma red_zero (x : ℤ[X]) : (mapRingHom (Int.castRingHom (ZMod 3))) x = 0 ↔ 3 ∣ x := by
  rw [dvd3coeff, Polynomial.ext_iff]
  apply forall_congr'
  intro n
  change (x.map (Int.castRingHom (ZMod 3))).coeff n = _ ↔ _
  simp only [coeff_map, coeff_zero, eq_intCast]
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd (x.coeff n) 3

lemma red0 (x : ℤ[X]) : ((mapRingHom (Int.castRingHom (ZMod 3))) x).eval 0 = 0 ↔ 3 ∣ x.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
  change (x.map (Int.castRingHom (ZMod 3))).coeff 0 = _ ↔ _
  rw [coeff_map, eq_intCast]
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd (x.coeff 0) 3

lemma noTie (s w u v : ℤ[X]) (hs : ¬ 3 ∣ s.eval 0) (hw : 3 ∣ w.eval 0)
    (hu : ¬ 3 ∣ u) (h : 3 ∣ s*(u^2+v^2)+2*u*v*w) : False := by
  replace h := (red_zero _).mpr h
  simp only [map_add, map_mul, map_pow, map_ofNat] at h
  exact noTieAux _ _ (mt (red0 s).mp hs) ((red0 w).mpr hw)
    _ _ _ (mt (red_zero u).mp hu) le_rfl h

lemma coeffOne (p q : ℤ[X]) :
    (p*q).coeff 1 = p.eval 0 * q.coeff 1 + p.coeff 1 * q.eval 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_zero_eq_eval_zero]

lemma coeffCube (p : ℤ[X]) : (p^3).coeff 1 = 3*(p.eval 0)^2 * p.coeff 1 := by
  simp only [pow_succ, pow_zero, one_mul, coeffOne, eval_mul]
  ring

lemma unitCube (a : ℤ) (ha : ¬ 3 ∣ a) : ¬ 3 ∣ a^3 :=
  fun h => ha (Int.prime_three.dvd_of_dvd_pow h)

lemma slopeInvariant (s t : ℤ[X]) (hs : ¬ 3 ∣ s.eval 0)
    (ht : 3 ∣ t.eval 0) (h1 : ¬ 9 ∣ t.coeff 1) : ¬ 9 ∣ (s^3 * t).coeff 1 := by
  rw [coeffOne, coeffCube, eval_pow]
  intro h
  have h' : (3:ℤ)^2 ∣ (s.eval 0)^3 * t.coeff 1 := by
    obtain ⟨b, hb⟩ := ht
    obtain ⟨k, hk⟩ := h
    refine ⟨k - (s.eval 0)^2 * s.coeff 1 * b, ?_⟩
    rw [hb] at hk
    linear_combination hk
  exact h1 (Int.prime_three.pow_dvd_of_dvd_mul_left 2 (unitCube _ hs) h')

lemma baseSlope (s u v w t : ℤ[X]) (hu : 3 ∣ u.eval 0) (hv : 3 ∣ v.eval 0)
    (hw : 3 ∣ w.eval 0) (h : 3*(s*(u^2+v^2+w^2)+2*u*v*w) = t) : 9 ∣ t.coeff 1 := by
  subst t
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hw
  simp only [sq, coeffOne, eval_mul, eval_add, coeff_add, eval_ofNat,
    show (3:ℤ[X]).coeff 1 = 0 by norm_num,
    show (2:ℤ[X]).coeff 1 = 0 by norm_num, ha, hb, hc]
  refine ⟨s.eval 0 * (2*a*u.coeff 1 + 2*b*v.coeff 1 + 2*c*w.coeff 1) +
    3*s.coeff 1*(a^2+b^2+c^2) +
    6*(a*b*w.coeff 1 + a*c*v.coeff 1 + b*c*u.coeff 1), ?_⟩
  ring

lemma scaleEval (k : ℕ) (u v : ℤ[X]) (hu : 3^(k+1) ∣ u.eval 0)
    (hv : 3*v = u) : 3^k ∣ v.eval 0 := by
  subst u
  rw [pow_succ', eval_mul, eval_ofNat] at hu
  exact (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hu

lemma downEval (m : ℕ) (v w q : ℤ[X]) (hv : (3:ℤ)^(m+1) ∣ v.eval 0)
    (hw : (3:ℤ)^(m+1) ∣ w.eval 0) (hq : v*w = 3^m*q) : (3:ℤ)^(m+1) ∣ q.eval 0 := by
  have h := congrArg (eval 0) hq
  simp only [eval_mul, eval_pow, eval_ofNat] at h
  have d := mul_dvd_mul (dvd_trans (pow_dvd_pow (3:ℤ) (Nat.le_succ m)) hv) hw
  rw [h] at d
  exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ)^m ≠ 0)).mp d

lemma ndThreeTwo : ¬ (3 : ℤ[X]) ∣ 2 := by
  intro h
  have := (dvd3coeff 2).mp h 0
  norm_num [coeff_zero_eq_eval_zero] at this

-- After clearing the denominator of the three differences, a primitive u forces 3^(k+1) ∣ v*w.
lemma factorVW {k : ℕ} {s t u v w : ℤ[X]} (eqn : (3 * (3^(k+1)*s*(u^2+v^2+w^2)+2*u*v*w) = (3^(k+1))^3*t))
    (hu : ¬ 3 ∣ u) : (3:ℤ[X])^(k+1) ∣ v*w := by
  apply threePrime.pow_dvd_of_dvd_mul_left (k+1) (a := 2*u)
    (fun h => (threePrime.dvd_or_dvd h).elim ndThreeTwo hu)
  refine ⟨3 * (3^k)^2 * t - s*(u^2+v^2+w^2), ?_⟩
  apply mul_left_cancel₀ threePrime.ne_zero
  rw [pow_succ] at eqn ⊢
  linear_combination eqn

lemma divided {k : ℕ} {s t u v w q : ℤ[X]} (eqn : (3 * (3^(k+1)*s*(u^2+v^2+w^2)+2*u*v*w) = (3^(k+1))^3*t))
    (hq : v*w = 3^(k+1)*q) : 3 ∣ s*(u^2+v^2+w^2)+2*u*q := by
  refine ⟨(3^k)^2 * t, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (k+2) threePrime.ne_zero)
  rw [pow_succ] at eqn hq
  rw [pow_succ, pow_succ]
  linear_combination eqn - 6*u*hq

lemma single {k : ℕ} {s t u v w : ℤ[X]} (eqn : (3 * (3^(k+1)*s*(u^2+v^2+w^2)+2*u*v*w) = (3^(k+1))^3*t))
    (hs : ¬ 3 ∣ s.eval 0) (hw : (3:ℤ)^(k+1+1) ∣ w.eval 0)
    (hu : ¬ 3 ∣ u) : 3 ∣ v := by
  by_contra hv
  obtain ⟨r, hr⟩ := threePrime.pow_dvd_of_dvd_mul_left _ hv (factorVW eqn hu)
  have h0 : 3 ∣ r.eval 0 := by
    rw [hr, eval_mul, eval_pow, eval_ofNat, pow_succ] at hw
    exact (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(k+1) ≠ 0)).mp hw
  have hq : v*w = 3^(k+1)*(v*r) := by rw [hr]; ring
  apply noTie s r u v hs h0 hu
  obtain ⟨a, ha⟩ := divided eqn hq
  refine ⟨a-s*3^k*r*w, ?_⟩
  rw [hr, pow_succ] at ha ⊢
  linear_combination ha

-- Vieta substitution in u. Multiply all coordinates by s to avoid division by s.
lemma shapeFlip {n : ℕ} {s t u v w q : ℤ[X]} (eqn : (3 * (3^n*s*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*t))
    (hq : v*w = 3^n*q) :
    (3 * (3^n*(s^2)*((-(s*u)-2*q)^2+(s*v)^2+(s*w)^2)+2*(-(s*u)-2*q)*(s*v)*(s*w)) = (3^n)^3*(s^3*t)) := by
  linear_combination s^3*eqn - (12*s^3*u+12*s^2*q)*hq

lemma flipDiv {k : ℕ} {s t u v w q : ℤ[X]} (eqn : (3 * (3^(k+1)*s*(u^2+v^2+w^2)+2*u*v*w) = (3^(k+1))^3*t))
    (hu : ¬ 3 ∣ u) (hv : 3 ∣ v) (hw : 3 ∣ w) (hq : v*w = 3^(k+1)*q) :
    3 ∣ -(s*u)-2*q := by
  apply Or.resolve_left (threePrime.dvd_or_dvd (a := u) _) hu
  obtain ⟨a, ha⟩ := divided eqn hq
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hw
  refine ⟨s*(b*v+c*w)-a, ?_⟩
  rw [hb, hc] at ha ⊢
  linear_combination -ha

lemma shapeSwap {n : ℕ} {s t u v w : ℤ[X]} (h : (3 * (3^n*s*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*t)) :
    (3 * (3^n*s*(v^2+u^2+w^2)+2*v*u*w) = (3^n)^3*t) := by
  linear_combination h

lemma shapeRotate {n : ℕ} {s t u v w : ℤ[X]} (h : (3 * (3^n*s*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*t)) :
    (3 * (3^n*s*(w^2+u^2+v^2)+2*w*u*v) = (3^n)^3*t) := by
  linear_combination h

lemma down {k : ℕ} {s t u v w : ℤ[X]} (h : (¬ 3 ∣ s.eval 0 ∧
        3 ∣ t.eval 0 ∧
        (3 ∣ t → ¬ 9 ∣ t.coeff 1) ∧
        (3:ℤ)^((k+1)+1) ∣ u.eval 0 ∧
        (3:ℤ)^((k+1)+1) ∣ v.eval 0 ∧
        (3:ℤ)^((k+1)+1) ∣ w.eval 0 ∧
        (3 * (3^(k+1)*s*(u^2+v^2+w^2)+2*u*v*w) = (3^(k+1))^3*t)))
    (hu : 3 ∣ u) (hv : 3 ∣ v) (hw : 3 ∣ w) :
    ∃ a b c, (¬ 3 ∣ s.eval 0 ∧
        3 ∣ t.eval 0 ∧
        (3 ∣ t → ¬ 9 ∣ t.coeff 1) ∧
        (3:ℤ)^(k+1) ∣ a.eval 0 ∧
        (3:ℤ)^(k+1) ∣ b.eval 0 ∧
        (3:ℤ)^(k+1) ∣ c.eval 0 ∧
        (3 * (3^k*s*(a^2+b^2+c^2)+2*a*b*c) = (3^k)^3*t)) := by
  obtain ⟨hs, ht, h1, hu0, hv0, hw0, eqn⟩ := h
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hw
  refine ⟨a, b, c, hs, ht, h1, scaleEval _ _ _ hu0 ha.symm, scaleEval _ _ _ hv0 hb.symm,
    scaleEval _ _ _ hw0 hc.symm, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (27 : ℤ[X]) ≠ 0)
  rw [ha,hb,hc,pow_succ] at eqn
  linear_combination eqn

lemma primitiveDown {k : ℕ} {s t u v w : ℤ[X]} (h : (¬ 3 ∣ s.eval 0 ∧
        3 ∣ t.eval 0 ∧
        (3 ∣ t → ¬ 9 ∣ t.coeff 1) ∧
        (3:ℤ)^((k+1)+1) ∣ u.eval 0 ∧
        (3:ℤ)^((k+1)+1) ∣ v.eval 0 ∧
        (3:ℤ)^((k+1)+1) ∣ w.eval 0 ∧
        (3 * (3^(k+1)*s*(u^2+v^2+w^2)+2*u*v*w) = (3^(k+1))^3*t)))
    (hu : ¬ 3 ∣ u) : ∃ a b c, (¬ 3 ∣ (s^2).eval 0 ∧
        3 ∣ (s^3*t).eval 0 ∧
        (3 ∣ (s^3*t) → ¬ 9 ∣ (s^3*t).coeff 1) ∧
        (3:ℤ)^(k+1) ∣ a.eval 0 ∧
        (3:ℤ)^(k+1) ∣ b.eval 0 ∧
        (3:ℤ)^(k+1) ∣ c.eval 0 ∧
        (3 * (3^k*(s^2)*(a^2+b^2+c^2)+2*a*b*c) = (3^k)^3*(s^3*t))) := by
  obtain ⟨hs, ht, h1, hu0, hv0, hw0, eqn⟩ := h
  have hv := single eqn hs hw0 hu
  have hw := single (shapeSwap (shapeRotate eqn)) hs hv0 hu
  obtain ⟨q, hq⟩ := factorVW eqn hu
  have hq0 := downEval _ v w q hv0 hw0 hq
  refine down ?_ (flipDiv eqn hu hv hw hq) (dvd_mul_of_dvd_right hv s)
    (dvd_mul_of_dvd_right hw s)
  refine ⟨?_, ?_, fun ht3 => slopeInvariant s t hs ht (h1 ((threePrime.dvd_or_dvd ht3).resolve_left (fun h => hs (by
    rw [← coeff_zero_eq_eval_zero]
    exact (dvd3coeff _).mp (threePrime.dvd_of_dvd_pow h) 0)))), ?_, ?_, ?_, shapeFlip eqn hq⟩
  · rw [eval_pow]
    exact fun H => hs (Int.prime_three.dvd_of_dvd_pow H)
  · rw [eval_mul]
    exact dvd_mul_of_dvd_right ht _
  · rw [eval_sub, eval_neg, eval_mul, eval_mul]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hu0 _)) (dvd_mul_of_dvd_right hq0 _)
  · rw [eval_mul]
    exact dvd_mul_of_dvd_right hv0 _
  · rw [eval_mul]
    exact dvd_mul_of_dvd_right hw0 _

-- Descent for a total with unit constant coefficient. The linear coefficient survives each move.
lemma descent (n : ℕ) (s t u v w : ℤ[X]) (h : (¬ 3 ∣ s.eval 0 ∧
        3 ∣ t.eval 0 ∧
        (3 ∣ t → ¬ 9 ∣ t.coeff 1) ∧
        (3:ℤ)^(n+1) ∣ u.eval 0 ∧
        (3:ℤ)^(n+1) ∣ v.eval 0 ∧
        (3:ℤ)^(n+1) ∣ w.eval 0 ∧
        (3 * (3^n*s*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*t))) : False := by
  induction n generalizing s t u v w with
  | zero =>
    obtain ⟨_, _, h1, hu, hv, hw, eqn⟩ := h
    simp only [pow_zero, one_mul, one_pow] at eqn
    exact h1 ⟨_,eqn.symm⟩ (baseSlope s u v w t hu hv hw eqn)
  | succ k ih =>
    have nextStep : ∃ a b x y z : ℤ[X], (¬ 3 ∣ a.eval 0 ∧
        3 ∣ b.eval 0 ∧
        (3 ∣ b → ¬ 9 ∣ b.coeff 1) ∧
        (3:ℤ)^(k+1) ∣ x.eval 0 ∧
        (3:ℤ)^(k+1) ∣ y.eval 0 ∧
        (3:ℤ)^(k+1) ∣ z.eval 0 ∧
        (3 * (3^k*a*(x^2+y^2+z^2)+2*x*y*z) = (3^k)^3*b)) := by
      by_cases hu : 3 ∣ u
      · by_cases hv : 3 ∣ v
        · by_cases hw : 3 ∣ w
          · exact ⟨s, t, down h hu hv hw⟩
          · obtain ⟨hs, ht, h1, hu0, hv0, hw0, eqn⟩ := h
            exact ⟨s^2, s^3*t, primitiveDown ⟨hs, ht, h1, hw0, hu0, hv0, shapeRotate eqn⟩ hw⟩
        · obtain ⟨hs, ht, h1, hu0, hv0, hw0, eqn⟩ := h
          exact ⟨s^2, s^3*t, primitiveDown ⟨hs, ht, h1, hv0, hu0, hw0, shapeSwap eqn⟩ hv⟩
      · exact ⟨s^2, s^3*t, primitiveDown h hu⟩
    obtain ⟨a,b,x,y,z,hxyz⟩ := nextStep
    exact ih a b x y z hxyz

lemma slopeTarget (s : ℤ[X]) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c) :
    let t := 16*(3*X + 4) * C c^3 - s^3
    (3 : ℤ[X]) ∣ t → ¬ 9 ∣ t.coeff 1 := by
  intro t ht
  have ds : 3 ∣ (s - 4*C c)^3 := by
    obtain ⟨r, hr⟩ := ht
    dsimp [t] at hr
    refine ⟨16*X*C c^3 - r - 4*s^2*C c + 16*s*C c^2, ?_⟩
    linear_combination -hr
  have hs := (dvd3coeff _).mp (threePrime.dvd_of_dvd_pow ds) 1
  simp only [coeff_sub, coeffOne, show (4:ℤ[X]).coeff 1 = 0 by norm_num,
    coeff_C, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero] at hs
  have hc1 : t.coeff 1 = 48 * c^3 - 3 * (s.eval 0)^2 * s.coeff 1 := by
    dsimp [t]
    rw [coeff_sub, coeffCube, coeffOne, coeffCube, coeffOne, coeff_add, coeffOne]
    rw [coeff_C, if_neg one_ne_zero]
    norm_num
  rw [hc1]
  obtain ⟨b,hb⟩ := hs
  intro h
  apply unitCube c hc
  obtain ⟨k,hk⟩ := h
  rw [hb] at hk
  have he : 16*c^3 = 3*((s.eval 0)^2*b+k) := by linarith
  omega

lemma unitSum (n : ℕ) (s u v w : ℤ[X]) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (hs : (3:ℤ) ∣ s.eval 0 - 4*c)
    (hu : (3:ℤ)^(n+1) ∣ u.eval 0)
    (hv : (3:ℤ)^(n+1) ∣ v.eval 0)
    (hw : (3:ℤ)^(n+1) ∣ w.eval 0)
    (e : (3^n*s)^3 + 3*(3^n*s)*(u^2+v^2+w^2) + 6*u*v*w =
      16*(3*X+4)*(3^n*C c)^3) : False := by
  have hs0 : ¬ 3 ∣ s.eval 0 := by omega
  apply descent n s (16*(3*X + 4)*C c^3 - s^3) u v w
  refine ⟨hs0, ?_, slopeTarget s c hc, hu, hv, hw, ?_⟩
  · simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_ofNat]
    obtain ⟨k,hk⟩ := hs
    rw [show s.eval 0 = 4*c + 3*k by omega]
    refine ⟨-48*c^2*k - 36*c*k^2 - 9*k^3, ?_⟩
    ring
  · linear_combination e

-- Change variable to 3X and isolate the 3-part of a common denominator.
lemma clearOne (p : ℚ[X]) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ r : ℤ[X], r.map (Int.castRingHom ℚ) = C (m:ℚ)*p := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨a.den, a.den_ne_zero, C a.num * X^n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
        ← mul_assoc, ← C_mul, Rat.den_mul_eq_num, eq_intCast]
  | add p q hp hq =>
    obtain ⟨a, ha, r, hr⟩ := hp
    obtain ⟨b, hb, s, hs⟩ := hq
    refine ⟨a*b, mul_ne_zero ha hb, C (b:ℤ)*r + C (a:ℤ)*s, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hr, hs, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
    ring

lemma clearFour (f : Fin 4 → ℚ[X]) :
    ∃ n : ℕ, ∃ b : ℤ, ¬ (3:ℤ) ∣ b ∧ ∃ g : Fin 4 → ℤ[X], ∀ i,
      (g i).map (Int.castRingHom ℚ) = (3^n*C (b:ℚ))*f i := by
  classical
  choose m hm r hr using fun i => clearOne (f i)
  have hn : ∏ i, m i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hm i)
  obtain ⟨n,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by decide)
  refine ⟨n,b,by exact_mod_cast hb, ?_⟩
  have h : ∀ i, ∃ R : ℤ[X], R.map (Int.castRingHom ℚ) = (3^n*C (b:ℚ)) * f i := by
    intro i
    have hmi := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [he] at hmi
    obtain ⟨k, hk⟩ := hmi
    refine ⟨C (k:ℤ)*r i, ?_⟩
    rw [Polynomial.map_mul, map_C, hr]
    have heq : (3:ℚ)^n * b = m i * (k:ℚ) := by exact_mod_cast hk
    have heq' := congrArg (C : ℚ →+* ℚ[X]) heq
    rw [map_mul, map_pow, map_ofNat, map_mul] at heq'
    rw [heq', eq_intCast, Int.cast_natCast]
    ring
  choose g hg using h
  exact ⟨g, by simpa using hg⟩

lemma scaledIdentity (c : ℤ) (n : ℕ) (b : ℤ) (f : Fin 4 → ℚ[X]) (g : Fin 4 → ℤ[X])
    (eqn : ∑ i, (f i)^3 = X + 4)
    (hg : ∀ i, (g i).map (Int.castRingHom ℚ) = (3^n*C (b:ℚ))*
      (C (c:ℚ) * (f i).comp (3*X))) :
    ∑ i, (g i)^3 = (3*X+4)*(3^n*C (b*c))^3 := by
  have h := congrArg (fun p : ℚ[X] => p.comp (3*X)) eqn
  simp only [sum_comp, pow_comp, add_comp, X_comp, ofNat_comp] at h
  norm_num at h
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hbc : (C (b*c)).map (Int.castRingHom ℚ) = C (b:ℚ) * C (c:ℚ) := by
    rw [map_C, eq_intCast, Int.cast_mul, map_mul]
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, map_X, hbc,
    Polynomial.map_ofNat, hg]
  rw [← h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma scaledEval (c : ℤ) (n : ℕ) (b : ℤ) (f : ℚ[X]) (g : ℤ[X])
    (hg : g.map (Int.castRingHom ℚ) = (3^n*C (b:ℚ))*(C (c:ℚ) * f.comp (3*X)))
    (x a : ℤ) (ha : (c:ℚ)*f.eval (3*x:ℚ) = a) :
    g.eval x = 3^n * b * a := by
  apply Int.cast_injective (α := ℚ)
  have h := congrArg (eval ((Int.castRingHom ℚ) x)) hg
  rw [eval_map, eval₂_at_apply] at h
  simpa only [eval_mul, eval_pow, eval_C, eval_ofNat, eval_comp, eq_intCast, eval_X,
    ha, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h

lemma gridAdd {n : ℕ} {p q : ℤ[X]}
    (hp : (∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)))
    (hq : (∀ j : ℕ, ∃ val : ℤ, q.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ))) :
    (∀ j : ℕ, ∃ val : ℤ, (p+q).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) := by
  intro j
  obtain ⟨a,ha⟩ := hp j
  obtain ⟨b,hb⟩ := hq j
  exact ⟨a+b, by rw [eval₂_add, ha, hb, Int.cast_add, mul_add]⟩

lemma gridSub {n : ℕ} {p q : ℤ[X]}
    (hp : (∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)))
    (hq : (∀ j : ℕ, ∃ val : ℤ, q.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ))) :
    (∀ j : ℕ, ∃ val : ℤ, (p-q).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) := by
  intro j
  obtain ⟨a,ha⟩ := hp j
  obtain ⟨b,hb⟩ := hq j
  exact ⟨a-b, by rw [eval₂_sub, ha, hb, Int.cast_sub, mul_sub]⟩

lemma gridScale {m n : ℕ} {p : ℤ[X]}
    (h : (∀ j : ℕ, ∃ val : ℤ, (3^m*p).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+n) * (val:ℚ))) :
    (∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) := by
  intro j
  obtain ⟨a, ha⟩ := h j
  refine ⟨a, ?_⟩
  apply mul_left_cancel₀ (by positivity : (3:ℚ)^m ≠ 0)
  simpa only [eval₂_mul, eval₂_pow, eval₂_ofNat, pow_add, mul_assoc] using ha

-- A common denominator leaves all four constant coefficients congruent after scaling.
lemma initialData (f : Fin 4 → ℚ[X]) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (eqn : ∑ i, (f i)^3 = X + 4)
    (hv : ∀ i, ∀ j : ℕ, ∃ a : ℤ, (c:ℚ)*(f i).eval (j:ℚ) = a)
    (E : ∀ i, ∃ a : ℤ, (c:ℚ) * (f i).eval 0 = a ∧ (3:ℤ) ∣ a-c) :
    ∃ (n : ℕ) (d : ℤ) (s u v w : ℤ[X]), ¬ (3:ℤ) ∣ d ∧
      (3:ℤ)^(n+1) ∣ s.eval 0 - 4*3^n*d ∧ (3:ℤ)^(n+1) ∣ u.eval 0 ∧
      (3:ℤ)^(n+1) ∣ v.eval 0 ∧ (3:ℤ)^(n+1) ∣ w.eval 0 ∧
      (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
      s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^n*C d)^3 := by
  obtain ⟨n,b,hb,g,hg⟩ := clearFour (fun i => C (c:ℚ) * (f i).comp (3*X))
  have hg3 := scaledIdentity c n b f g eqn hg
  have gg (i : Fin 4) :
    (∀ j : ℕ, ∃ val : ℤ, (g i).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) := by
    intro j
    obtain ⟨a, ha⟩ := hv i j
    refine ⟨b*a, ?_⟩
    rw [← eval_map, hg]
    simp only [eval_mul, eval_pow, eval_C, eval_comp, eval_X, eval_ofNat,
      show (3:ℚ)*((j:ℚ)/3) = j by ring, ha, Int.cast_mul, mul_assoc]
  have E' : ∀ i, ∃ k : ℤ, (g i).eval 0 = 3^n*(b*c) + 3^(n+1)*k := by
    intro i
    obtain ⟨a, ha, j, hj⟩ := E i
    have hg0 := scaledEval c n b (f i) (g i) (hg i) 0 a (by simpa using ha)
    refine ⟨b*j, ?_⟩
    rw [hg0, pow_succ]
    linear_combination 3^n*b*hj
  choose k hk using E'
  refine ⟨n,b*c,g 0+g 1+g 2+g 3,g 0+g 1-g 2-g 3,g 0+g 2-g 1-g 3,g 0+g 3-g 1-g 2,
    fun h => (Int.prime_three.dvd_or_dvd h).elim hb hc,
    ⟨k 0+k 1+k 2+k 3, ?_⟩, ⟨k 0+k 1-k 2-k 3, ?_⟩, ⟨k 0+k 2-k 1-k 3, ?_⟩,
    ⟨k 0+k 3-k 1-k 2, ?_⟩,
    gridAdd (gridAdd (gridAdd (gg 0) (gg 1)) (gg 2)) (gg 3),
    gridSub (gridSub (gridAdd (gg 0) (gg 1)) (gg 2)) (gg 3),
    gridSub (gridSub (gridAdd (gg 0) (gg 2)) (gg 1)) (gg 3),
    gridSub (gridSub (gridAdd (gg 0) (gg 3)) (gg 1)) (gg 2), ?_⟩
  · simp only [eval_add,hk]; ring
  · simp only [eval_add,eval_sub,hk]; ring
  · simp only [eval_add,eval_sub,hk]; ring
  · simp only [eval_add,eval_sub,hk]; ring
  · rw [← contrasts]
    simp only [Fin.sum_univ_four] at hg3
    linear_combination 16*hg3

lemma sumDiv {m : ℕ} {c : ℤ} {s u v w : ℤ[X]} (e : ((3:ℤ)^((m+1)+1) ∣ s.eval 0 - 4*3^(m+1)*c ∧
        (3:ℤ)^((m+1)+1) ∣ u.eval 0 ∧
        (3:ℤ)^((m+1)+1) ∣ v.eval 0 ∧
        (3:ℤ)^((m+1)+1) ∣ w.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^(m+1)*C c)^3)) :
    3 ∣ s := by
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := e
  apply threePrime.dvd_of_dvd_pow (n := 3)
  refine ⟨16*(3*X+4)*9*(3^m*C c)^3-s*(u^2+v^2+w^2)-2*u*v*w, ?_⟩
  rw [pow_succ] at he
  linear_combination he

lemma lowerFrame {m : ℕ} {c : ℤ} {s u v w : ℤ[X]}
    (e : ((3:ℤ)^((m+1)+1) ∣ (3*s).eval 0 - 4*3^(m+1)*c ∧
        (3:ℤ)^((m+1)+1) ∣ (3*u).eval 0 ∧
        (3:ℤ)^((m+1)+1) ∣ (3*v).eval 0 ∧
        (3:ℤ)^((m+1)+1) ∣ (3*w).eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, (3*s).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, (3*u).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, (3*v).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, (3*w).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+1) * (val:ℚ)) ∧
        (3*s)^3 + 3*(3*s)*((3*u)^2+(3*v)^2+(3*w)^2) + 6*(3*u)*(3*v)*(3*w) = 16*(3*X+4)*(3^(m+1)*C c)^3)) : ((3:ℤ)^(m+1) ∣ s.eval 0 - 4*3^m*c ∧
        (3:ℤ)^(m+1) ∣ u.eval 0 ∧
        (3:ℤ)^(m+1) ∣ v.eval 0 ∧
        (3:ℤ)^(m+1) ∣ w.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^m*C c)^3) := by
  obtain ⟨hs, hu, hv, hw, gs, gu, gv, gw, he⟩ := e
  refine ⟨?_, scaleEval _ _ _ hu rfl, scaleEval _ _ _ hv rfl, scaleEval _ _ _ hw rfl,
    gridScale (m := 1) ?_, gridScale (m := 1) ?_, gridScale (m := 1) ?_,
      gridScale (m := 1) ?_, ?_⟩
  · apply (mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp
    rw [eval_mul, eval_ofNat, pow_succ' 3 (m+1), pow_succ' 3 m] at hs
    rw [show (3:ℤ) * (s.eval 0 - 4*3^m*c) = 3*s.eval 0 - 4*(3*3^m)*c by ring]
    simpa only [pow_succ' (3:ℤ) m] using hs
  · simpa only [Nat.add_comm 1 m, pow_one] using gs
  · simpa only [Nat.add_comm 1 m, pow_one] using gu
  · simpa only [Nat.add_comm 1 m, pow_one] using gv
  · simpa only [Nat.add_comm 1 m, pow_one] using gw
  · apply mul_left_cancel₀ (by norm_num : (27:ℤ[X]) ≠ 0)
    rw [pow_succ] at he
    linear_combination he

lemma primitiveFrame (m : ℕ) (c : ℤ) (hc : ¬ 3 ∣ c) (s u v w : ℤ[X])
    (e : ((3:ℤ)^(m+1) ∣ s.eval 0 - 4*3^m*c ∧
        (3:ℤ)^(m+1) ∣ u.eval 0 ∧
        (3:ℤ)^(m+1) ∣ v.eval 0 ∧
        (3:ℤ)^(m+1) ∣ w.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^m*C c)^3)) :
    ∃ (k : ℕ) (a b d f : ℤ[X]), ((3:ℤ)^(k+1) ∣ a.eval 0 - 4*3^k*c ∧
        (3:ℤ)^(k+1) ∣ b.eval 0 ∧
        (3:ℤ)^(k+1) ∣ d.eval 0 ∧
        (3:ℤ)^(k+1) ∣ f.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^k * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^k * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, d.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^k * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, f.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^k * (val:ℚ)) ∧
        a^3 + 3*a*(b^2+d^2+f^2) + 6*b*d*f = 16*(3*X+4)*(3^k*C c)^3) ∧ ¬ 3 ∣ b := by
  induction m generalizing s u v w with
  | zero =>
    obtain ⟨hs,hu,hv,hw,_,_,_,_,he⟩ := e
    exfalso
    apply unitSum 0 s u v w c hc _ hu hv hw
    · simpa using he
    · simpa using hs
  | succ m ih =>
    by_cases h : 3 ∣ u
    · by_cases h' : 3 ∣ v
      · by_cases h'' : 3 ∣ w
        · obtain ⟨a,rfl⟩ := sumDiv e
          obtain ⟨b,rfl⟩ := h
          obtain ⟨d,rfl⟩ := h'
          obtain ⟨f,rfl⟩ := h''
          exact ih a b d f (lowerFrame e)
        · obtain ⟨hs,hu,hv,hw,gs,gu,gv,gw,he⟩ := e
          refine ⟨_,s,w,u,v,⟨hs,hw,hu,hv,gs,gw,gu,gv,?_⟩,h''⟩
          linear_combination he
      · obtain ⟨hs,hu,hv,hw,gs,gu,gv,gw,he⟩ := e
        refine ⟨_,s,v,u,w,⟨hs,hv,hu,hw,gs,gv,gu,gw,?_⟩,h'⟩
        linear_combination he
    · exact ⟨_,s,u,v,w,e,h⟩

lemma peel (m : ℕ) (s : ℤ[X]) :
    ∃ (n p : ℕ) (a : ℤ[X]), m = n+p ∧ s = 3^n*a ∧ (p = 0 ∨ ¬ 3 ∣ a) := by
  induction m generalizing s with
  | zero => exact ⟨0,0,s,rfl,by simp,Or.inl rfl⟩
  | succ m ih =>
    by_cases h : 3 ∣ s
    · obtain ⟨t,rfl⟩ := h
      obtain ⟨n,p,a,hm,ht,ha⟩ := ih t
      exact ⟨n+1,p,a,by omega,by rw [ht,pow_succ',mul_assoc],ha⟩
    · exact ⟨0,m+1,s,by omega,by simp,Or.inr h⟩

lemma twoSqs {u v : ℤ[X]} (hu : ¬ 3 ∣ u) (h : 3 ∣ u^2+v^2) : False := by
  apply noTie 1 0 u v (by simp) (by simp) hu
  simpa using h

lemma primitiveProduct {k : ℕ} {s t u v w q : ℤ[X]} (hs : ¬ 3 ∣ s) (hu : ¬ 3 ∣ u)
    (he : (3 * (3^(k+1)*s*(u^2+v^2+w^2)+2*u*v*w) = (3^(k+1))^3*t)) (hq : v*w = 3^(k+1)*q) : ¬ 3 ∣ q := by
  intro h
  have d := divided he hq
  have d' := dvd_sub d (dvd_mul_of_dvd_right h (2*u))
  rw [add_sub_cancel_right] at d'
  have d'' := (threePrime.dvd_or_dvd d').resolve_left hs
  have hprod : (3:ℤ[X]) ∣ v*w := by rw [hq,pow_succ',mul_assoc]; exact dvd_mul_right _ _
  rcases threePrime.dvd_or_dvd hprod with hv | hw
  · apply twoSqs (v := w) hu
    convert dvd_sub d'' (dvd_pow hv (by decide : 2 ≠ 0)) using 1
    ring
  · apply twoSqs (v := v) hu
    rw [← add_sub_cancel_right (u^2+v^2) (w^2)]
    exact dvd_sub d'' (dvd_pow hw (by decide : 2 ≠ 0))

lemma primScale {n p : ℕ} {c : ℤ} {s u v w : ℤ[X]} (e : ((3:ℤ)^((n+p)+1) ∣ (3^n*s).eval 0 - 4*3^(n+p)*c ∧
        (3:ℤ)^((n+p)+1) ∣ u.eval 0 ∧
        (3:ℤ)^((n+p)+1) ∣ v.eval 0 ∧
        (3:ℤ)^((n+p)+1) ∣ w.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, (3^n*s).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (3^n*s)^3 + 3*(3^n*s)*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^(n+p)*C c)^3)) :
    (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c := by
  have h := e.1
  rw [eval_mul, eval_pow, eval_ofNat, Nat.add_assoc, pow_add, pow_add (3:ℤ) n p] at h
  apply (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^n ≠ 0)).mp
  rw [show (3:ℤ)^n * (s.eval 0 - 4*3^p*c) = 3^n*s.eval 0 - 4*(3^n*3^p)*c by ring]
  exact h

lemma primShape {n p : ℕ} {c : ℤ} {s u v w : ℤ[X]} (e : ((3:ℤ)^((n+p)+1) ∣ (3^n*s).eval 0 - 4*3^(n+p)*c ∧
        (3:ℤ)^((n+p)+1) ∣ u.eval 0 ∧
        (3:ℤ)^((n+p)+1) ∣ v.eval 0 ∧
        (3:ℤ)^((n+p)+1) ∣ w.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, (3^n*s).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (3^n*s)^3 + 3*(3^n*s)*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^(n+p)*C c)^3)) :
    (3 * (3^n*s*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*(16*(3*X+4)*(3^p*C c)^3 - s^3)) := by
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := e
  rw [pow_add] at he
  linear_combination he

-- The first descent forces a denominator for the total and a larger one for the differences.
lemma forcePositive (m : ℕ) (c : ℤ) (hc : ¬ 3 ∣ c) (a u v w : ℤ[X])
    (e : ((3:ℤ)^(m+1) ∣ a.eval 0 - 4*3^m*c ∧
        (3:ℤ)^(m+1) ∣ u.eval 0 ∧
        (3:ℤ)^(m+1) ∣ v.eval 0 ∧
        (3:ℤ)^(m+1) ∣ w.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        a^3 + 3*a*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^m*C c)^3)) :
    ∃ (n p : ℕ) (s : ℤ[X]), m = n+p ∧ a = 3^n*s ∧ ¬ 3 ∣ s ∧ 0 < n ∧ 0 < p := by
  obtain ⟨n,p,s,rfl,rfl,h⟩ := peel m a
  by_cases hp : p = 0
  · subst p
    have hs := primScale e
    obtain ⟨_,hu,hv,hw,_,_,_,_,he⟩ := e
    exact (unitSum n s u v w c hc (by simpa using hs) hu hv hw he).elim
  have hs := h.resolve_left hp
  refine ⟨n,p,s,rfl,rfl,hs,?_,by omega⟩
  by_contra hn
  have hz : n = 0 := by omega
  subst n
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  simp only [Nat.zero_add,pow_zero,one_mul] at e
  exact hs (sumDiv e)

lemma gridMul {n m : ℕ} {p q : ℤ[X]}
    (hp : (∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)))
    (hq : (∀ j : ℕ, ∃ val : ℤ, q.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ))) :
    (∀ j : ℕ, ∃ val : ℤ, (p*q).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+m) * (val:ℚ)) := by
  intro j
  obtain ⟨a,ha⟩ := hp j
  obtain ⟨b,hb⟩ := hq j
  refine ⟨a*b, ?_⟩
  rw [eval₂_mul, ha, hb, Int.cast_mul, pow_add]
  ring

lemma gridPow {p : ℕ} {s : ℤ[X]}
    (hs : (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (val:ℚ))) (e : ℕ) :
    (∀ j : ℕ, ∃ val : ℤ, (s^e).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(p*e) * (val:ℚ)) := by
  intro j
  obtain ⟨a,ha⟩ := hs j
  refine ⟨a^e, ?_⟩
  rw [eval₂_pow, ha, Int.cast_pow, pow_mul, mul_pow]

lemma gridDvd {p : ℕ} {s : ℤ[X]}
    (hs : (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (val:ℚ))) : (3:ℤ)^p ∣ s.eval 0 := by
  obtain ⟨a,ha⟩ := hs 0
  refine ⟨a, ?_⟩
  apply Int.cast_injective (α := ℚ)
  change (Int.castRingHom ℚ) (s.eval 0) = _
  rw [← eval₂_at_apply]
  simpa using ha

lemma sampleScale {a b : ℕ} {u : ℤ[X]}
    (h : ((∀ j : ℕ, ∃ val : ℤ, (3^a*u).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(a+b) * (val:ℚ)) ∧
          (3:ℤ)^((a+b)+1) ∣ (3^a*u).eval 0)) :
    ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^b * (val:ℚ)) ∧
          (3:ℤ)^(b+1) ∣ u.eval 0) := by
  refine ⟨gridScale h.1, ?_⟩
  have hu := h.2
  rw [eval_mul, eval_pow, eval_ofNat, Nat.add_assoc, pow_add] at hu
  exact (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^a ≠ 0)).mp hu

lemma sampleReduce {a : ℕ} {u : ℤ[X]}
    (h : ((∀ j : ℕ, ∃ val : ℤ, (3*u).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(a+1) * (val:ℚ)) ∧
          (3:ℤ)^((a+1)+1) ∣ (3*u).eval 0)) :
    ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^a * (val:ℚ)) ∧
          (3:ℤ)^(a+1) ∣ u.eval 0) :=
  sampleScale (a := 1) (by simpa only [Nat.add_comm 1 a, pow_one] using h)

lemma sampleMul {n m : ℕ} {p q : ℤ[X]}
    (hp : (∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)))
    (hq : ((∀ j : ℕ, ∃ val : ℤ, q.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
          (3:ℤ)^(m+1) ∣ q.eval 0)) :
    ((∀ j : ℕ, ∃ val : ℤ, (p*q).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+m) * (val:ℚ)) ∧
          (3:ℤ)^((n+m)+1) ∣ (p*q).eval 0) := by
  refine ⟨gridMul hp hq.1, ?_⟩
  rw [Nat.add_assoc, pow_add, eval_mul]
  exact mul_dvd_mul (gridDvd hp) hq.2

-- Track divisibility of values at every j/3 and the additional factor of 3 at zero.
lemma sampleFlip {n m : ℕ} {s u v w q : ℤ[X]}
    (hs : (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)))
    (hu : ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+m) * (val:ℚ)) ∧
          (3:ℤ)^((n+m)+1) ∣ u.eval 0))
    (hv : ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+m) * (val:ℚ)) ∧
          (3:ℤ)^((n+m)+1) ∣ v.eval 0))
    (hw : ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+m) * (val:ℚ)) ∧
          (3:ℤ)^((n+m)+1) ∣ w.eval 0))
    (hq : v*w = 3^n*q) :
    ((∀ j : ℕ, ∃ val : ℤ, (-(s*u)-2*q).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+(n+m)) * (val:ℚ)) ∧
          (3:ℤ)^((m+(n+m))+1) ∣ (-(s*u)-2*q).eval 0) := by
  have hu' := sampleMul hs hu
  have hq' : ((∀ j : ℕ, ∃ val : ℤ, q.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+(n+m)) * (val:ℚ)) ∧
          (3:ℤ)^((m+(n+m))+1) ∣ q.eval 0) := by
    apply sampleScale (a := n)
    rw [← hq, ← Nat.add_assoc]
    exact sampleMul hv.1 hw
  have ht : (∀ j : ℕ, ∃ val : ℤ, (0:ℤ[X]).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+(n+m)) * (val:ℚ)) := by
    intro j
    exact ⟨0, by simp⟩
  constructor
  · rw [show -(s*u)-2*q = (0-s*u)-(q+q) by ring]
    exact gridSub (gridSub ht hu'.1) (gridAdd hq'.1 hq'.1)
  · rw [eval_sub, eval_neg, show (2*q).eval 0 = (2:ℤ[X]).eval 0 * q.eval 0 from eval_mul]
    exact dvd_sub (dvd_neg.mpr hu'.2) (dvd_mul_of_dvd_right hq'.2 _)

lemma shapeDown {n : ℕ} {s t u v w : ℤ[X]} (h : (3 * (3^(n+1)*s*((3*u)^2+(3*v)^2+(3*w)^2)+2*(3*u)*(3*v)*(3*w)) = (3^(n+1))^3*t)) :
    (3 * (3^n*s*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*t) := by
  apply mul_left_cancel₀ (by norm_num : (27:ℤ[X]) ≠ 0)
  rw [pow_succ] at h
  linear_combination h

lemma orbitDown {n p k : ℕ} {s t u v w : ℤ[X]} (hk : (∃ i : ℕ, k+1 = 2^i))
    (hu : ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ u.eval 0))
    (hv : ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ v.eval 0))
    (hw : ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ w.eval 0))
    (h : (3 * (3^(n+1)*(s^(k+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^(n+1))^3*((s^k)^3*t)))
    (du : 3 ∣ u) (dv : 3 ∣ v) (dw : 3 ∣ w) : (∃ (k₀ : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k₀+1 = 2^i) ∧
        ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ u.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ w.eval 0) ∧
        (3 * (3^n*(s^(k₀+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*((s^k₀)^3*t))) := by
  obtain ⟨a,rfl⟩ := du
  obtain ⟨b,rfl⟩ := dv
  obtain ⟨d,rfl⟩ := dw
  rw [show n+1+p*(k+1) = n+p*(k+1)+1 by omega] at hu hv hw
  exact ⟨k,a,b,d,hk,sampleReduce hu,sampleReduce hv,sampleReduce hw,shapeDown h⟩

lemma orbitFlip {n p k : ℕ} {s t u v w : ℤ[X]}
    (hk : (∃ i : ℕ, k+1 = 2^i))
    (gs : (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (val:ℚ)))
    (hu : ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ u.eval 0))
    (hv : ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ v.eval 0))
    (hw : ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ w.eval 0))
    (h : (3 * (3^(n+1)*(s^(k+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^(n+1))^3*((s^k)^3*t)))
    (du : ¬ 3 ∣ u) (dv : 3 ∣ v) (dw : 3 ∣ w) : (∃ (k₀ : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k₀+1 = 2^i) ∧
        ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ u.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ w.eval 0) ∧
        (3 * (3^n*(s^(k₀+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*((s^k₀)^3*t))) := by
  obtain ⟨q,hq⟩ := factorVW h du
  have hs := gridPow gs (k+1)
  have ha := sampleFlip hs hu hv hw hq
  have hb := sampleMul hs hv
  have hc := sampleMul hs hw
  rw [show p*(k+1)+(n+1+p*(k+1)) = n+1+p*((k+1+k)+1) by ring] at ha hb hc
  obtain ⟨i,hi⟩ := hk
  have hk' : ∃ j : ℕ, k+1+k+1 = 2^j := ⟨i+1, by rw [pow_succ]; omega⟩
  apply orbitDown hk' ha hb hc _ (flipDiv h du dv dw hq) (dvd_mul_of_dvd_right dv _)
    (dvd_mul_of_dvd_right dw _)
  have he := shapeFlip h hq
  rw [show s^(k+1+k+1) = (s^(k+1))^2 by rw [← pow_mul]; congr 1; omega,
      show (s^(k+1+k))^3*t = (s^(k+1))^3*((s^k)^3*t) by rw [pow_add, mul_pow, mul_assoc]]
  exact he

lemma minPair {n p k : ℕ} {s t u v w : ℤ[X]}
    (hk : (∃ i : ℕ, k+1 = 2^i))
    (gs : (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (val:ℚ)))
    (hmin : ¬ (∃ (k₀ : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k₀+1 = 2^i) ∧
        ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ u.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ w.eval 0) ∧
        (3 * (3^n*(s^(k₀+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*((s^k₀)^3*t))))
    (hu : ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ u.eval 0))
    (hv : ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ v.eval 0))
    (hw : ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ w.eval 0))
    (h : (3 * (3^(n+1)*(s^(k+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^(n+1))^3*((s^k)^3*t))) :
    ∃ a b d, ((∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ a.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ b.eval 0) ∧
      ((∀ j : ℕ, ∃ val : ℤ, d.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ d.eval 0) ∧
        (3 * (3^(n+1)*(s^(k+1))*(a^2+b^2+d^2)+2*a*b*d) = (3^(n+1))^3*((s^k)^3*t)) ∧
      ¬ 3 ∣ a ∧ ¬ 3 ∣ b := by
  by_cases du : 3 ∣ u
  · by_cases dv : 3 ∣ v
    · exfalso
      by_cases dw : 3 ∣ w
      · exact hmin (orbitDown hk hu hv hw h du dv dw)
      · exact hmin (orbitFlip hk gs hw hu hv (shapeRotate h) dw du dv)
    · by_cases dw : 3 ∣ w
      · exact (hmin (orbitFlip hk gs hv hu hw (shapeSwap h) dv du dw)).elim
      · exact ⟨v,w,u,hv,hw,hu,shapeRotate (shapeRotate h),dv,dw⟩
  · by_cases dv : 3 ∣ v
    · by_cases dw : 3 ∣ w
      · exact (hmin (orbitFlip hk gs hu hv hw h du dv dw)).elim
      · exact ⟨w,u,v,hw,hu,hv,shapeRotate h,dw,du⟩
    · exact ⟨u,v,w,hu,hv,hw,h,du,dv⟩

-- Minimize the remaining denominator exponent over all iterates of the quadratic move.
lemma pairExists (p : ℕ) (s t : ℤ[X])
    (gs : (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (val:ℚ)))
    (hs : ¬ 3 ∣ s) (ht : ¬ 3 ∣ t) (ex : ∃ n, (∃ (k₀ : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k₀+1 = 2^i) ∧
        ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ u.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ w.eval 0) ∧
        (3 * (3^n*(s^(k₀+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*((s^k₀)^3*t)))) :
    ∃ (n k : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k+1 = 2^i) ∧
      ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ u.eval 0) ∧
      ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ w.eval 0) ∧
      (3 * (3^(n+1)*(s^(k+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^(n+1))^3*((s^k)^3*t)) ∧ ¬ 3 ∣ u ∧ ¬ 3 ∣ v := by
  classical
  have h := Nat.find_spec ex
  have min : ∀ {m}, m < Nat.find ex → ¬ (∃ (k₀ : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k₀+1 = 2^i) ∧
        ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((m+p*(k₀+1))+1) ∣ u.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((m+p*(k₀+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((m+p*(k₀+1))+1) ∣ w.eval 0) ∧
        (3 * (3^m*(s^(k₀+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^m)^3*((s^k₀)^3*t))) := fun hm => Nat.find_min ex hm
  generalize Nat.find ex = j at h min
  obtain ⟨k,u,v,w,hk,hu,hv,hw,he⟩ := h
  cases j with
  | zero =>
    simp only [pow_zero,one_mul,one_pow] at he
    have hd : 3 ∣ (s^k)^3*t := ⟨_,he.symm⟩
    rcases threePrime.dvd_or_dvd hd with hd | hd
    · exact (hs (threePrime.dvd_of_dvd_pow (threePrime.dvd_of_dvd_pow hd))).elim
    · exact (ht hd).elim
  | succ n =>
    obtain ⟨a,b,d,hpair⟩ := minPair hk gs (min (Nat.lt_succ_self n)) hu hv hw he
    exact ⟨n,k,a,b,d,hk,hpair⟩

lemma targetPrim (p : ℕ) (s : ℤ[X]) (c : ℤ) (hp : 0 < p) (hs : ¬ 3 ∣ s) :
    ¬ 3 ∣ (16*(3*X+4)*(3^p*C c)^3 - s^3) := by
  intro hd
  have d : (3:ℤ[X]) ∣ 3^p*C c :=
    dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne') _
  have d' := dvd_sub (dvd_mul_of_dvd_right (dvd_pow d (by decide : 3 ≠ 0)) (16*(3*X+4))) hd
  rw [sub_sub_cancel] at d'
  exact hs (threePrime.dvd_of_dvd_pow d')

lemma quadFromShape {n : ℕ} {s t u v w : ℤ[X]}
    (h : (3 * (3^(n+1)*s*(u^2+v^2+(3^(n+1)*w)^2)+2*u*v*(3^(n+1)*w)) = (3^(n+1))^3*t)) :
    s*(u^2+v^2)+2*u*v*w = 3^(2*n+1)*(t-3*s*w^2) := by
  apply mul_left_cancel₀ (pow_ne_zero (n+2) threePrime.ne_zero)
  rw [pow_succ] at h
  rw [pow_succ, pow_succ, pow_succ (3:ℤ[X]) (2*n), mul_comm 2 n, pow_mul]
  linear_combination h

lemma tied {p : ℕ} {s t : ℤ[X]} (gs : (∀ j : ℕ, ∃ val : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (val:ℚ)))
    (hs : ¬ 3 ∣ s) (ht : ¬ 3 ∣ t) (ex : ∃ n, (∃ (k₀ : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k₀+1 = 2^i) ∧
        ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ u.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p*(k₀+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+p*(k₀+1))+1) ∣ w.eval 0) ∧
        (3 * (3^n*(s^(k₀+1))*(u^2+v^2+w^2)+2*u*v*w) = (3^n)^3*((s^k₀)^3*t)))) :
    ∃ (n k : ℕ) (u v w : ℤ[X]), (∃ i : ℕ, k+1 = 2^i) ∧
      ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ u.eval 0) ∧
      ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((p*(k+1))+1) ∣ w.eval 0) ∧
      ¬ 3 ∣ u ∧ ¬ 3 ∣ v ∧ ¬ 3 ∣ w ∧
      s^(k+1)*(u^2+v^2)+2*u*v*w = 3^(2*n+1)*((s^k)^3*t-3*s^(k+1)*w^2) := by
  obtain ⟨n,k,u,v,d,hk,hu,hv,hd,h,du,dv⟩ := pairExists p s t gs hs ht ex
  obtain ⟨w,hw⟩ := threePrime.pow_dvd_of_dvd_mul_left _ dv (factorVW h du)
  have hq : v*d = 3^(n+1)*(v*w) := by rw [hw]; ring
  have dw : ¬ 3 ∣ w := by
    intro d3
    apply primitiveProduct (fun h3 => hs (threePrime.dvd_of_dvd_pow h3)) du h hq
    exact dvd_mul_of_dvd_right d3 _
  subst d
  exact ⟨n,k,u,v,w,hk,hu,hv,sampleScale hd,du,dv,dw,quadFromShape h⟩

-- Cubing acts as the identity on the residue field at each sampled integer.
lemma gridResidue {n p : ℕ} {c : ℤ} {s u v w : ℤ[X]}
    (e : ((3:ℤ)^((n+p)+1) ∣ (3^n*s).eval 0 - 4*3^(n+p)*c ∧
        (3:ℤ)^((n+p)+1) ∣ u.eval 0 ∧
        (3:ℤ)^((n+p)+1) ∣ v.eval 0 ∧
        (3:ℤ)^((n+p)+1) ∣ w.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, (3^n*s).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+p) * (val:ℚ)) ∧
        (3^n*s)^3 + 3*(3^n*s)*(u^2+v^2+w^2) + 6*u*v*w = 16*(3*X+4)*(3^(n+p)*C c)^3)) :
    (∀ j : ℕ, ∃ a : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (a:ℚ) ∧
      (3:ℤ) ∣ a - ((j:ℤ)+4)*c) := by
  intro j
  obtain ⟨_,_,_,_,gs,gu,gv,gw,he⟩ := e
  obtain ⟨a,ha⟩ := gs j
  obtain ⟨x,hx⟩ := gu j
  obtain ⟨y,hy⟩ := gv j
  obtain ⟨z,hz⟩ := gw j
  refine ⟨a, ?_, ?_⟩
  · apply mul_left_cancel₀ (by positivity : (3:ℚ)^n ≠ 0)
    simpa only [eval₂_mul,eval₂_pow,eval₂_ofNat,pow_add,mul_assoc] using ha
  have h := congrArg (fun P : ℤ[X] => P.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3)) he
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_ofNat,eval₂_C,eval₂_X,
    show (3:ℚ)*((j:ℚ)/3)=j by ring,hx,hy,hz] at h
  rw [eval₂_mul,eval₂_pow,eval₂_ofNat] at ha
  rw [ha,eq_intCast] at h
  have ht : (a:ℚ)^3 + 3*a*((x:ℚ)^2+(y:ℚ)^2+(z:ℚ)^2)+6*x*y*z =
      16*((j:ℚ)+4)*(c:ℚ)^3 := by
    apply mul_left_cancel₀ (by positivity : ((3:ℚ)^(n+p))^3 ≠ 0)
    linear_combination h
  have hi : a^3+3*a*(x^2+y^2+z^2)+6*x*y*z = 16*((j:ℤ)+4)*c^3 := by
    exact_mod_cast ht
  have hmod : ∀ b : ℤ, 3 ∣ b ↔ (b : ZMod 3) = 0 :=
    fun b => by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).symm
  have hr := congrArg (Int.castRingHom (ZMod 3)) hi
  have hcub : ∀ b : ZMod 3, b^3 = b := by decide
  rw [hmod]
  simp only [map_add,map_mul,map_pow,map_ofNat,eq_intCast,hcub,
    show (3:ZMod 3) = 0 by decide,show (6:ZMod 3) = 0 by decide,
    show (16:ZMod 3) = 1 by decide,one_mul,zero_mul,add_zero] at hr
  push_cast at hr ⊢
  exact sub_eq_zero.mpr hr

lemma generatePair (m : ℕ) (c : ℤ) (hc : ¬ 3 ∣ c) (a x y z : ℤ[X]) (e : ((3:ℤ)^(m+1) ∣ a.eval 0 - 4*3^m*c ∧
        (3:ℤ)^(m+1) ∣ x.eval 0 ∧
        (3:ℤ)^(m+1) ∣ y.eval 0 ∧
        (3:ℤ)^(m+1) ∣ z.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, x.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, y.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        a^3 + 3*a*(x^2+y^2+z^2) + 6*x*y*z = 16*(3*X+4)*(3^m*C c)^3)) :
    ∃ (p n k : ℕ) (s u v w : ℤ[X]), 0 < p ∧ ¬ 3 ∣ s ∧
      (∀ j : ℕ, ∃ a : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (a:ℚ) ∧
      (3:ℤ) ∣ a - ((j:ℤ)+4)*c) ∧
      (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c ∧ (∃ i : ℕ, k+1 = 2^i) ∧
      ((∀ j : ℕ, ∃ val : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ u.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, v.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ v.eval 0) ∧
        ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((p*(k+1))+1) ∣ w.eval 0) ∧
      ¬ 3 ∣ u ∧ ¬ 3 ∣ v ∧ ¬ 3 ∣ w ∧
      s^(k+1)*(u^2+v^2)+2*u*v*w =
        3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3 - s^3)-3*s^(k+1)*w^2) := by
  obtain ⟨j,b,r,l,f,h,_⟩ := primitiveFrame m c hc a x y z e
  obtain ⟨d,p,s,rfl,rfl,hs,_,hp⟩ := forcePositive j c hc b r l f h
  have h0 := primScale h
  have hres := gridResidue h
  have he := primShape h
  obtain ⟨_,hr,hl,hf,gs,gr,gl,gf,_⟩ := h
  have gs' := gridScale gs
  have hpair := tied gs' hs (targetPrim p s c hp hs)
    ⟨d,0,r,l,f,⟨0,rfl⟩,by simpa using (show
          ((∀ j : ℕ, ∃ val : ℤ, r.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(d+p) * (val:ℚ)) ∧
          (3:ℤ)^((d+p)+1) ∣ r.eval 0) from ⟨gr,hr⟩),
      by simpa using (show
          ((∀ j : ℕ, ∃ val : ℤ, l.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(d+p) * (val:ℚ)) ∧
          (3:ℤ)^((d+p)+1) ∣ l.eval 0) from ⟨gl,hl⟩),
      by simpa using (show
          ((∀ j : ℕ, ∃ val : ℤ, f.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(d+p) * (val:ℚ)) ∧
          (3:ℤ)^((d+p)+1) ∣ f.eval 0) from ⟨gf,hf⟩),
      by simpa using he⟩
  obtain ⟨n,k,u,v,w,H⟩ := hpair
  exact ⟨p,n,k,s,u,v,w,hp,hs,hres,h0,H⟩

-- Compare the powers of 3 in the two terms by cancelling factors of 9.
lemma diagChoice {n : ℕ} {f g a b t : ℤ[X]} (ha : ¬ 3 ∣ a) (hg : ¬ 3 ∣ g)
    (ht : ¬ 3 ∣ t) (h : f*a^2 + g*b^2 = 3^(2*n+1)*t) :
    (∃ (r l : ℕ) (d y : ℤ[X]), n = r+l ∧ f = 3^(2*r)*d ∧ b = 3^r*y ∧
      ¬ 3 ∣ d ∧ ¬ 3 ∣ y ∧ d*a^2 + g*y^2 = 3^(2*l+1)*t) ∨
    (∃ d y : ℤ[X], f = 3^(2*n+1)*d ∧ b = 3^(n+1)*y ∧ ¬ 3 ∣ d ∧
      d*a^2 + 3*g*y^2 = t) := by
  induction n using Nat.strong_induction_on generalizing f b with
  | h n ih =>
    by_cases db : 3 ∣ b
    · obtain ⟨y,rfl⟩ := db
      cases n with
      | zero =>
        right
        norm_num at h
        have df : (3:ℤ[X]) ∣ f := by
          apply (threePrime.dvd_or_dvd (b := a^2) _).resolve_right
            (fun e => ha (threePrime.dvd_of_dvd_pow e))
          refine ⟨t-3*g*y^2, ?_⟩
          linear_combination h
        obtain ⟨d,rfl⟩ := df
        have he : d*a^2 + 3*g*y^2 = t := by
          apply mul_left_cancel₀ threePrime.ne_zero
          linear_combination h
        refine ⟨d,y,by simp,by simp,?_,he⟩
        intro hd
        apply ht
        rw [← he]
        exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      | succ m =>
        rw [show 2*(m+1)+1 = 2+(2*m+1) by omega,pow_add] at h
        have df : (3:ℤ[X])^2 ∣ f := by
          apply threePrime.pow_dvd_of_dvd_mul_right 2 (b := a^2)
            (fun e => ha (threePrime.dvd_of_dvd_pow e))
          refine ⟨3^(2*m+1)*t-g*y^2, ?_⟩
          linear_combination h
        obtain ⟨d,rfl⟩ := df
        have he : d*a^2+g*y^2 = 3^(2*m+1)*t := by
          apply mul_left_cancel₀ (pow_ne_zero 2 threePrime.ne_zero)
          linear_combination h
        rcases ih m (Nat.lt_succ_self m) he with heven | hodd
        · obtain ⟨r,l,d',y',hm,hd,hy,H⟩ := heven
          left
          refine ⟨r+1,l,d',y',by omega,?_,?_,H⟩
          · rw [hd,show 2*(r+1) = 2+2*r by omega,pow_add,mul_assoc]
          · rw [hy,pow_succ',mul_assoc]
        · obtain ⟨d',y',hd,hy,H⟩ := hodd
          right
          refine ⟨d',y',?_,?_,H⟩
          · rw [hd,show 2*(m+1)+1 = 2+(2*m+1) by omega,pow_add (3:ℤ[X]) 2,mul_assoc]
          · rw [hy,pow_succ' (3:ℤ[X]) (m+1),mul_assoc]
    · left
      refine ⟨0,n,f,b,by omega,by simp,by simp,?_,db,h⟩
      intro df
      have h3 : (3:ℤ[X]) ∣ 3^(2*n+1)*t := by
        rw [pow_succ',mul_assoc]; exact dvd_mul_right _ _
      rw [← h] at h3
      have e := dvd_sub h3 (dvd_mul_of_dvd_left df (a^2))
      rw [add_sub_cancel_left] at e
      exact db (threePrime.dvd_of_dvd_pow ((threePrime.dvd_or_dvd e).resolve_left hg))

lemma sampleAdd {n : ℕ} {p q : ℤ[X]}
    (hp : ((∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ p.eval 0))
    (hq : ((∀ j : ℕ, ∃ val : ℤ, q.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ q.eval 0)) :
    ((∀ j : ℕ, ∃ val : ℤ, (p+q).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ (p+q).eval 0) := ⟨gridAdd hp.1 hq.1, by rw [eval_add]; exact dvd_add hp.2 hq.2⟩

lemma sampleSub {n : ℕ} {p q : ℤ[X]}
    (hp : ((∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ p.eval 0))
    (hq : ((∀ j : ℕ, ∃ val : ℤ, q.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ q.eval 0)) :
    ((∀ j : ℕ, ∃ val : ℤ, (p-q).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ (p-q).eval 0) := ⟨gridSub hp.1 hq.1, by rw [eval_sub]; exact dvd_sub hp.2 hq.2⟩

lemma sampleNeg {n : ℕ} {p : ℤ[X]}
    (hp : ((∀ j : ℕ, ∃ val : ℤ, p.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ p.eval 0)) :
    ((∀ j : ℕ, ∃ val : ℤ, (-p).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ (-p).eval 0) := by
  have h0 : ((∀ j : ℕ, ∃ val : ℤ, (0:ℤ[X]).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^n * (val:ℚ)) ∧
          (3:ℤ)^(n+1) ∣ (0:ℤ[X]).eval 0) := ⟨fun j => ⟨0, by simp⟩, by simp⟩
  simpa using sampleSub h0 hp

lemma sumOrDiff {u v : ℤ[X]} (hu : ¬ 3 ∣ u) : ¬ 3 ∣ u+v ∨ ¬ 3 ∣ u-v := by
  by_cases h : 3 ∣ u+v
  · right
    intro h'
    have hd : 3 ∣ 2*u := by
      rw [show 2*u = (u+v)+(u-v) by ring]
      exact dvd_add h h'
    exact (threePrime.dvd_or_dvd hd).elim ndThreeTwo hu
  · exact Or.inl h

lemma secondUnit {n : ℕ} {s w a b t : ℤ[X]}
    (hs : ¬ 3 ∣ s) (ha : ¬ 3 ∣ a)
    (h : (s+w)*a^2 + (s-w)*b^2 = 3^(2*n+1)*t) : ¬ 3 ∣ s-w := by
  intro hd
  have h3 : 3 ∣ (s+w)*a^2 + (s-w)*b^2 := by
    rw [h,pow_succ',mul_assoc]; exact dvd_mul_right _ _
  have de := dvd_sub h3 (dvd_mul_of_dvd_left hd (b^2))
  rw [add_sub_cancel_right] at de
  have h' := (threePrime.dvd_or_dvd de).resolve_right
    (fun e => ha (threePrime.dvd_of_dvd_pow e))
  exact (sumOrDiff (v := w) hs).elim (fun hh => hh h') (fun hh => hh hd)

lemma expBound (m e : ℕ) (z : ℤ) (hz : ¬ 3 ∣ z) (f : ℤ[X])
    (hf : (3:ℤ)^(m+1) ∣ (3^e*f).eval 0 - 3^m*z) : e ≤ m := by
  by_contra! h
  rw [eval_mul,eval_pow,eval_ofNat] at hf
  have ha := dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow (3:ℤ) h) (f.eval 0)) hf
  rw [sub_sub_cancel,pow_succ] at ha
  exact hz ((mul_dvd_mul_iff_left (by positivity : (3:ℤ)^m ≠ 0)).mp ha)

lemma powerResidue {p k : ℕ} {s : ℤ[X]} {c : ℤ}
    (h : (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c) :
    (3:ℤ)^(p*k+1) ∣ (s^k).eval 0 - 3^(p*k)*(4*c)^k := by
  obtain ⟨a,ha⟩ := h
  rw [pow_succ] at ha
  have he : s.eval 0 = 3^p*(4*c+3*a) := by linarith
  rw [eval_pow,he,mul_pow,← pow_mul,← mul_sub,pow_succ]
  apply mul_dvd_mul_left
  exact dvd_trans (by simp) (sub_dvd_pow_sub_pow (4*c+3*a) (4*c) k)

lemma diagonalEquation (p n k : ℕ) (c : ℤ) (s u v w : ℤ[X])
    (h : s^(k+1)*(u^2+v^2)+2*u*v*w =
      3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*s^(k+1)*w^2)) :
    (s^(k+1)+w)*(u+v)^2 + (s^(k+1)-w)*(u-v)^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3 - (s^(k+1)+w)^3 - (s^(k+1)-w)^3) := by
  rw [pow_succ s k] at h ⊢
  linear_combination 2*h

lemma diagonalPrimitive (p k : ℕ) (c : ℤ) (s w : ℤ[X]) (hp : 0 < p) (hs : ¬ 3 ∣ s) :
    ¬ 3 ∣ (32*(3*X+4)*(s^k*(3^p*C c))^3 - (s^(k+1)+w)^3 - (s^(k+1)-w)^3) := by
  intro h
  obtain ⟨q,hq⟩ := h
  obtain ⟨d,hd⟩ := dvd_pow_self (3:ℤ[X]) hp.ne'
  rw [hd] at hq
  have he : 3 ∣ 2*(s^(k+1))^3 := by
    refine ⟨32*(3*X+4)*9*(s^k*(d*C c))^3 - 2*s^(k+1)*w^2 - q, ?_⟩
    linear_combination -hq
  exact hs (threePrime.dvd_of_dvd_pow (threePrime.dvd_of_dvd_pow
    ((threePrime.dvd_or_dvd he).resolve_left ndThreeTwo)))

lemma scaleBound (p k e : ℕ) (c : ℤ) (s w f : ℤ[X]) (hc : ¬ (3:ℤ) ∣ c)
    (h0 : (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c)
    (hw : ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((p*(k+1))+1) ∣ w.eval 0))
    (hf : s^(k+1)+w = 3^e*f) : e ≤ p*(k+1) := by
  have hn : ¬ (3:ℤ) ∣ 4*c := by omega
  apply expBound (p*(k+1)) e ((4*c)^(k+1))
    (fun h => hn (Int.prime_three.dvd_of_dvd_pow h)) f
  rw [← hf, eval_add, add_sub_right_comm]
  exact dvd_add (powerResidue h0) hw.2

-- At a zero of g where f is a unit, the order of g is at least two and that of a at least three.
lemma squareCube (f a g : (ZMod 3)[X]) (hf : f.eval 0 ≠ 0) (hg : g.eval 0 = 0)
    (h : f*a^2+g^3=0) :
    ∃ b c, a = X^3*b ∧ g = X^2*c ∧ f*b^2+c^3=0 := by
  have div (r : (ZMod 3)[X]) (hr : r.eval 0 = 0) : X ∣ r :=
    X_dvd_iff.mpr ((coeff_zero_eq_eval_zero r).trans hr)
  have ev (r : (ZMod 3)[X]) (e : f.eval 0 * (r.eval 0)^2 = 0) : X ∣ r :=
    div r (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left hf))
  obtain ⟨v,rfl⟩ := div g hg
  obtain ⟨u,rfl⟩ := ev a (by simpa using congrArg (eval 0) h)
  have h' : f*u^2 + X*v^3 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod 3)))
    linear_combination h
  obtain ⟨w,rfl⟩ := ev u (by simpa using congrArg (eval 0) h')
  have h'' : X*f*w^2+v^3 = 0 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ZMod 3))
    linear_combination h'
  obtain ⟨c,rfl⟩ := div v (eq_zero_of_pow_eq_zero
    (show (v.eval 0)^3=0 by simpa using congrArg (eval 0) h''))
  have h''' : f*w^2 + X^2*c^3=0 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ZMod 3))
    linear_combination h''
  obtain ⟨b,rfl⟩ := ev w (by simpa using congrArg (eval 0) h''')
  refine ⟨b,c,by ring,by ring,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod 3)))
  linear_combination h'''

lemma redCoeff (p : ℤ[X]) (k : ℕ) :
    3 ∣ p.coeff k ↔ ((mapRingHom (Int.castRingHom (ZMod 3))) p).coeff k = 0 := by
  change _ ↔ (p.map (Int.castRingHom (ZMod 3))).coeff k = _
  rw [coeff_map, eq_intCast]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff k) 3).symm

lemma pairDvd (z u v : ℤ) (hz : ¬ 3 ∣ z) (h : 27 ∣ 9*z*(u^2+v^2)) :
    3 ∣ u ∧ 3 ∣ v := by
  have h' : (9:ℤ)*3 ∣ 9*(z*(u^2+v^2)) := by rw [← mul_assoc]; exact h
  have h'' := (Int.prime_three.dvd_or_dvd ((mul_dvd_mul_iff_left (by decide : (9:ℤ) ≠ 0)).mp h')).resolve_left hz
  have hu : ∀ a : ℤ, 3 ∣ a ↔ (a : ZMod 3) = 0 :=
    fun a => by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).symm
  rw [hu] at h''
  push_cast at h''
  exact ⟨(hu u).mpr (zeroSqs _ _ h'').1,(hu v).mpr (zeroSqs _ _ h'').2⟩

lemma lowMul (p q : ℤ[X]) (n : ℕ) :
    (p*q).coeff n = ∑ k ∈ Finset.range n.succ, p.coeff k * q.coeff (n-k) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j) n

-- In the first odd case, coefficients 2 and 4 constrain the square terms.
-- Coefficient 3 then forces the linear term to be divisible by too high a power of 3.
set_option maxHeartbeats 2800000 in
lemma oddSmall (c : ℤ) (f g a b : ℤ[X]) (hc : ¬ (3:ℤ) ∣ c)
    (hf : ¬ 3 ∣ f.coeff 0)
    (hg : 9 ∣ g.coeff 0 - 3*f.coeff 0)
    (ha : 27 ∣ a.coeff 0) (hb : 9 ∣ b.coeff 0)
    (e : f*a^2+3*g*b^2+27*f^3+g^3 = 864*(3*X+4)*C c^3) : False := by
  have d : 3 ∣ g.coeff 0 := by omega
  have red := congrArg (mapRingHom (Int.castRingHom (ZMod 3))) e
  simp only [map_add, map_pow, map_mul, map_ofNat] at red
  have r3 : (3:(ZMod 3)[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : (ZMod 3) →+* (ZMod 3)[X]) (by decide : (3:ZMod 3) = 0)
  have r27 : (27:(ZMod 3)[X]) = 0 := by rw [show (27:(ZMod 3)[X]) = 3*9 by ring,r3,zero_mul]
  have r864 : (864:(ZMod 3)[X]) = 0 := by rw [show (864:(ZMod 3)[X]) = 3*288 by ring,r3,zero_mul]
  rw [r3,r27,r864] at red
  simp only [zero_mul,add_zero] at red
  have hf' := mt (red0 f).mp (by rwa [← coeff_zero_eq_eval_zero] : ¬ 3 ∣ f.eval 0)
  obtain ⟨u,v,au,gv,hred⟩ := squareCube _ _ _ hf' ((red0 g).mpr (by rwa [← coeff_zero_eq_eval_zero])) red
  have da1 : 3 ∣ a.coeff 1 := by rw [redCoeff,au,coeff_X_pow_mul']; norm_num
  have da2 : 3 ∣ a.coeff 2 := by rw [redCoeff,au,coeff_X_pow_mul']; norm_num
  have dg1 : 3 ∣ g.coeff 1 := by rw [redCoeff,gv,coeff_X_pow_mul']; norm_num
  have rhs : (864:ℤ[X])*(3*X+4)*C c^3 = C (2592*c^3)*X + C (3456*c^3) := by
    rw [map_mul,map_mul,map_pow,map_ofNat,map_ofNat]
    ring
  rw [rhs] at e
  have h1 := congrArg (fun P : ℤ[X] => P.coeff 1) e
  have h2 := congrArg (fun P : ℤ[X] => P.coeff 2) e
  have h3 := congrArg (fun P : ℤ[X] => P.coeff 3) e
  have h4 := congrArg (fun P : ℤ[X] => P.coeff 4) e
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C] at h1 h2 h3 h4
  norm_num [pow_succ,lowMul,Finset.sum_range_succ] at h1 h2 h3 h4
  obtain ⟨A0,a0⟩ := ha
  obtain ⟨B0,b0⟩ := hb
  obtain ⟨q,hq⟩ := hg
  have g0 : g.coeff 0 = 3*f.coeff 0+9*q := by omega
  obtain ⟨u1,a1⟩ := da1
  obtain ⟨u2,a2⟩ := da2
  obtain ⟨v1,g1⟩ := dg1
  have j1 : (27:ℤ) ∣ 9*f.coeff 0*(u1^2+(b.coeff 1)^2) := by
    have h := h2
    rw [a0,b0,g0,a1,a2,g1] at h
    refine ⟨-6*A0*u2*(f.coeff 0) -6*B0*(b.coeff 2)*(f.coeff 0) -18*B0*(b.coeff 2)*q
      -3*(f.coeff 0)*(f.coeff 0)*(f.coeff 2) -1*(f.coeff 0)*(f.coeff 0)*(g.coeff 2)
      -6*(f.coeff 0)*(g.coeff 2)*q -9*(g.coeff 2)*q*q -1*(b.coeff 1)*(b.coeff 1)*q
      -3*(f.coeff 0)*(f.coeff 1)*(f.coeff 1) -3*(f.coeff 0)*v1*v1 -9*v1*v1*q -6*A0*u1*(f.coeff 1)
      -6*B0*(b.coeff 1)*v1 -27*A0*A0*(f.coeff 2) -9*B0*B0*(g.coeff 2), ?_⟩
    linear_combination h
  obtain ⟨⟨s1,hs1⟩,⟨t1,b1⟩⟩ := pairDvd _ _ _ hf j1
  have aa1 : a.coeff 1 = 9*s1 := by omega
  have j2 : (81:ℤ) ∣ 27*(f.coeff 0)^2*g.coeff 2 := by
    have h := h2
    rw [a0,b0,g0,aa1,a2,g1,b1] at h
    refine ⟨-2*A0*u2*(f.coeff 0) -2*B0*(b.coeff 2)*(f.coeff 0) -6*B0*(b.coeff 2)*q
      -1*(f.coeff 0)*(f.coeff 0)*(f.coeff 2) -2*(f.coeff 0)*(g.coeff 2)*q -3*(g.coeff 2)*q*q
      -1*s1*s1*(f.coeff 0) -1*t1*t1*(f.coeff 0) -3*t1*t1*q -1*(f.coeff 0)*(f.coeff 1)*(f.coeff 1)
      -1*(f.coeff 0)*v1*v1 -3*v1*v1*q -6*A0*s1*(f.coeff 1) -6*B0*t1*v1 -9*A0*A0*(f.coeff 2)
      -3*B0*B0*(g.coeff 2), ?_⟩
    linear_combination h
  have dg2 : (3:ℤ) ∣ g.coeff 2 := by
    have h : (27:ℤ)*3 ∣ 27*((f.coeff 0)^2*g.coeff 2) := by rw [← mul_assoc]; exact j2
    exact (Int.prime_three.dvd_or_dvd ((mul_dvd_mul_iff_left
      (by decide : (27:ℤ) ≠ 0)).mp h)).resolve_left (fun e => hf (Int.prime_three.dvd_of_dvd_pow e))
  have hv0 : v.eval 0 = 0 := by
    rw [redCoeff,gv,coeff_X_pow_mul'] at dg2
    simpa [coeff_zero_eq_eval_zero] using dg2
  obtain ⟨x,y,hx,hy,_⟩ := squareCube _ _ _ hf' hv0 hred
  have da3 : 3 ∣ a.coeff 3 := by rw [redCoeff,au,hx,coeff_X_pow_mul',coeff_X_pow_mul']; norm_num
  have dg3 : 3 ∣ g.coeff 3 := by rw [redCoeff,gv,hy,coeff_X_pow_mul',coeff_X_pow_mul']; norm_num
  obtain ⟨u3,a3⟩ := da3
  obtain ⟨v2,g2⟩ := dg2
  obtain ⟨v3,g3⟩ := dg3
  have j3 : (27:ℤ) ∣ 9*f.coeff 0*(u2^2+(b.coeff 2)^2) := by
    have h := h4
    rw [a0,b0,g0,aa1,a2,g1,b1,g2,a3] at h
    refine ⟨-2*A0*(a.coeff 4)*(f.coeff 0) -6*B0*(b.coeff 4)*(f.coeff 0) -18*B0*(b.coeff 4)*q
      -3*(f.coeff 0)*(f.coeff 0)*(f.coeff 4) -1*(f.coeff 0)*(f.coeff 0)*(g.coeff 4)
      -6*(f.coeff 0)*(g.coeff 4)*q -9*(g.coeff 4)*q*q -2*s1*u3*(f.coeff 0) -2*t1*(b.coeff 3)*(f.coeff 0)
      -6*t1*(b.coeff 3)*q -6*(f.coeff 0)*(f.coeff 1)*(f.coeff 3) -2*(f.coeff 0)*v1*(g.coeff 3)
      -6*v1*(g.coeff 3)*q -1*(b.coeff 2)*(b.coeff 2)*q -3*(f.coeff 0)*(f.coeff 2)*(f.coeff 2)
      -3*(f.coeff 0)*v2*v2 -9*v2*v2*q -6*A0*u3*(f.coeff 1) -6*B0*(b.coeff 3)*v1 -2*s1*u2*(f.coeff 1)
      -2*t1*(b.coeff 2)*v1 -3*(f.coeff 1)*(f.coeff 1)*(f.coeff 2) -3*v1*v1*v2 -6*A0*u2*(f.coeff 2)
      -6*B0*(b.coeff 2)*v2 -3*s1*s1*(f.coeff 2) -3*t1*t1*v2 -18*A0*s1*(f.coeff 3) -6*B0*t1*(g.coeff 3)
      -27*A0*A0*(f.coeff 4) -9*B0*B0*(g.coeff 4), ?_⟩
    linear_combination h
  obtain ⟨⟨s2,hs2⟩,⟨t2,b2⟩⟩ := pairDvd _ _ _ hf j3
  have aa2 : a.coeff 2 = 9*s2 := by omega
  have j4 : (81:ℤ) ∣ 27*(v1^3+(f.coeff 1)^3) := by
    have h := h3
    rw [a0,b0,g0,aa1,aa2,g1,b1,g2,a3,g3,b2] at h
    refine ⟨-2*A0*u3*(f.coeff 0) -2*B0*(b.coeff 3)*(f.coeff 0) -6*B0*(b.coeff 3)*q
      -1*(f.coeff 0)*(f.coeff 0)*(f.coeff 3) -1*(f.coeff 0)*(f.coeff 0)*v3 -6*(f.coeff 0)*v3*q -9*v3*q*q
      -2*s1*s2*(f.coeff 0) -2*t1*t2*(f.coeff 0) -6*t1*t2*q -2*(f.coeff 0)*(f.coeff 1)*(f.coeff 2)
      -2*(f.coeff 0)*v1*v2 -6*v1*v2*q -6*A0*s2*(f.coeff 1) -6*B0*t2*v1 -1*s1*s1*(f.coeff 1) -1*t1*t1*v1
      -6*A0*s1*(f.coeff 2) -6*B0*t1*v2 -9*A0*A0*(f.coeff 3) -9*B0*B0*v3, ?_⟩
    linear_combination h
  have dsum : (3:ℤ) ∣ v1 + f.coeff 1 := by
    have hj : (27:ℤ)*3 ∣ 27*(v1^3+(f.coeff 1)^3) := j4
    have he := (mul_dvd_mul_iff_left (by decide : (27:ℤ) ≠ 0)).mp hj
    apply Int.prime_three.dvd_of_dvd_pow (n := 3)
    obtain ⟨k,hk⟩ := he
    exact ⟨k+v1*(f.coeff 1)*(v1+f.coeff 1), by linear_combination hk⟩
  obtain ⟨t,ht⟩ := dsum
  have gg1 : g.coeff 1 = -3*f.coeff 1 + 9*t := by omega
  have j5 : (243:ℤ) ∣ -2592*c^3 := by
    have h := h1
    rw [a0,b0,g0,aa1,gg1,b1] at h
    refine ⟨-2*A0*s1*(f.coeff 0) -2*B0*t1*(f.coeff 0) -6*B0*t1*q -1*(f.coeff 0)*(f.coeff 0)*t
      +2*(f.coeff 0)*(f.coeff 1)*q -6*(f.coeff 0)*t*q +3*(f.coeff 1)*q*q -9*t*q*q -3*A0*A0*(f.coeff 1)
      +3*B0*B0*(f.coeff 1) -9*B0*B0*t, ?_⟩
    linear_combination h
  exact hc (Int.prime_three.dvd_of_dvd_pow (n := 3) (by omega))

lemma firstOdd (c : ℤ) (s w f a b : ℤ[X]) (hc : ¬ (3:ℤ) ∣ c)
    (h0 : (9:ℤ) ∣ s.eval 0 - 4*3*c)
    (hw : 9 ∣ w.eval 0) (ha : 27 ∣ a.eval 0) (hb : 9 ∣ b.eval 0)
    (hf : s+w = 3*f)
    (he : f*a^2 + 3*(s-w)*b^2 =
      32*(3*X+4)*(3*C c)^3 - (s+w)^3 - (s-w)^3) : False := by
  have h := congrArg (eval 0) hf
  rw [eval_add,eval_mul,eval_ofNat] at h
  apply oddSmall c f (s-w) a b hc
  · rw [coeff_zero_eq_eval_zero]
    omega
  · rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_sub]
    omega
  · rwa [coeff_zero_eq_eval_zero]
  · rwa [coeff_zero_eq_eval_zero]
  · rw [hf] at he
    linear_combination he

lemma excludeDiagonal (hev : H1) (hod : H2)
    (p k n : ℕ) (c : ℤ) (s w a b : ℤ[X])
    (hp : 0 < p) (hc : ¬ (3:ℤ) ∣ c) (hs : ¬ 3 ∣ s)
    (h0 : (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c)
    (hk : (∃ i : ℕ, k+1 = 2^i))
    (gs : (∀ j : ℕ, ∃ a : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (a:ℚ) ∧
      (3:ℤ) ∣ a - ((j:ℤ)+4)*c))
    (hw : ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((p*(k+1))+1) ∣ w.eval 0))
    (ga : ((∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ a.eval 0))
    (gb : ((∀ j : ℕ, ∃ val : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((n+1+p*(k+1))+1) ∣ b.eval 0))
    (ha : ¬ 3 ∣ a)
    (eqn : (s^(k+1)+w)*a^2 + (s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3 - (s^(k+1)+w)^3 - (s^(k+1)-w)^3)) :
    False := by
  have hg := secondUnit (fun h => hs (threePrime.dvd_of_dvd_pow h)) ha eqn
  rcases diagChoice ha hg (diagonalPrimitive p k c s w hp hs) eqn with hh|hh
  · obtain ⟨r,l,f,y,rfl,hf,rfl,df,dy,he⟩ := hh
    have heq : 3^(2*r)*f-s^(k+1) = w := by rw [← hf,add_sub_cancel_left]
    have hbound := scaleBound p k (2*r) c s w f hc h0 hw hf
    have hy : ((∀ j : ℕ, ∃ val : ℤ, y.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(l+1+p*(k+1)) * (val:ℚ)) ∧
          (3:ℤ)^((l+1+p*(k+1))+1) ∣ y.eval 0) := by
      apply sampleScale (a := r)
      rw [show r+(l+1+p*(k+1)) = r+l+1+p*(k+1) by omega]
      exact gb
    have h := hev p k r l c s f a y
    dsimp only at h
    rw [heq,← hf] at h
    exact h hp hbound hc hs df hg ha dy h0 hk gs hw ga hy he
  · obtain ⟨f,y,hf,rfl,df,he⟩ := hh
    have heq : 3^(2*n+1)*f-s^(k+1) = w := by rw [← hf,add_sub_cancel_left]
    have hbound := scaleBound p k (2*n+1) c s w f hc h0 hw hf
    have hy := sampleScale (a := n+1) (b := p*(k+1)) gb
    have hm : 2 ≤ p*(k+1) := by
      by_contra hlt
      have hpk : p*(k+1) = 1 := by omega
      have hp1 : p = 1 := by rw [Nat.mul_succ] at hpk; omega
      have hk0 : k = 0 := by rw [hp1,one_mul] at hpk; omega
      have hn0 : n = 0 := by omega
      subst p k n
      apply firstOdd c s w f a y hc
      · simpa using h0
      · simpa using hw.2
      · simpa using ga.2
      · simpa using hy.2
      · simpa using hf
      · simpa using he
    have h := hod p k n c s f a y
    dsimp only at h
    rw [heq,← hf] at h
    exact h hp hm hbound hc hs df hg ha h0 hk gs hw ga hy he

lemma excludeFrame (hev : H1) (hod : H2)
    (m : ℕ) (c : ℤ) (hc : ¬ 3 ∣ c) (a x y z : ℤ[X]) (e : ((3:ℤ)^(m+1) ∣ a.eval 0 - 4*3^m*c ∧
        (3:ℤ)^(m+1) ∣ x.eval 0 ∧
        (3:ℤ)^(m+1) ∣ y.eval 0 ∧
        (3:ℤ)^(m+1) ∣ z.eval 0 ∧
        (∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, x.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, y.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        (∀ j : ℕ, ∃ val : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
        a^3 + 3*a*(x^2+y^2+z^2) + 6*x*y*z = 16*(3*X+4)*(3^m*C c)^3)) : False := by
  obtain ⟨p,n,k,s,u,v,w,hp,hs,gs,h0,hk,hu,hv,hw,du,_,_,he⟩ :=
    generatePair m c hc a x y z e
  rcases sumOrDiff (v := v) du with h | h
  · exact excludeDiagonal hev hod p k n c s w (u+v) (u-v) hp hc hs h0 hk gs hw
      (sampleAdd hu hv) (sampleSub hu hv) h (diagonalEquation p n k c s u v w he)
  · apply excludeDiagonal hev hod p k n c s (-w) (u-v) (u+v) hp hc hs h0 hk gs (sampleNeg hw)
      (sampleSub hu hv) (sampleAdd hu hv) h
    have e' := diagonalEquation p n k c s u v w he
    linear_combination e'

-- Apply the congruence for four integer cubes from the parent reduction at the origin.
lemma atZero (c : ℤ) (hc : ¬ 3 ∣ c) (f : Fin 4 → ℚ[X])
    (eqn : ∑ i, (f i)^3 = X + 4)
    (hv : ∀ i, ∀ j : ℕ, ∃ a : ℤ, (c:ℚ)*(f i).eval (j:ℚ) = a) :
    ∀ i, ∃ a : ℤ, (c:ℚ)*(f i).eval 0 = a ∧ (3:ℤ) ∣ a-c := by
  choose a ha using fun i => hv i 0
  simp only [Nat.cast_zero] at ha
  have e := congrArg (eval 0) eqn
  simp only [eval_pow, eval_add, eval_X, eval_ofNat, zero_add, Fin.sum_univ_four] at e
  have e' : (a 0:ℚ)^3+(a 1:ℚ)^3+(a 2:ℚ)^3+(a 3:ℚ)^3 = 4*(c:ℚ)^3 := by
    simp only [← ha]
    linear_combination (c:ℚ)^3*e
  have ez : a 0^3+a 1^3+a 2^3+a 3^3 = 4*c^3 := by exact_mod_cast e'
  obtain ⟨h0,h1,h2,h3⟩ := OMA.R_mo_446494_R3_H2_R1.four_cubes (a 0) (a 1) (a 2) (a 3) c hc (by rw [ez]; simp)
  intro i
  exact ⟨a i,ha i,by fin_cases i <;> assumption⟩

theorem main : H1 → H2 → OMA.R_mo_446494_R3_H2_R1.H2 := by
  intro hev hod d hd f hf hmult
  obtain ⟨c,hc,hint⟩ := hmult
  by_contra h
  push Not at h
  have eqn := OMA.R_mo_446494_R3_H2_R1.poly_identity d (by omega) f hf h
  have hv := fun i => OMA.R_mo_446494_R3_H2_R1.int_ext d (f i) (hf i) c (hint i)
  obtain ⟨m,b,s,u,v,w,hb,he⟩ := initialData f c hc eqn hv (atZero c hc f eqn hv)
  exact excludeFrame hev hod m b hb s u v w he

end OMA.R_mo_446494_R3_H2_R1_H2_R1
