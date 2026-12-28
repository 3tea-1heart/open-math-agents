import OMAStatements.S_mo_513356

noncomputable section

namespace HalfWave

open Polynomial

variable {A : Type} [CommRing A]

def first (q f y : A) : A :=
  y * (q ^ 4 + 4 + (2 * q ^ 2 - 4) * f + f ^ 2 - (1 + y ^ 2) ^ 2)

def velocity (q f y : A) : A :=
  4 * (q ^ 2 - y ^ 2) + (1 - q ^ 2 + y ^ 2 - f) * (1 - q ^ 2 - 3 * y ^ 2 - f)

def second (q f y : A) : A :=
  velocity q f y * (q ^ 4 + 4 + (2 * q ^ 2 - 4) * f + f ^ 2 - (1 + y ^ 2) ^ 2
    - 4 * y ^ 2 * (1 + y ^ 2)) + 4 * y * (2 * q ^ 2 - 4 + 2 * f) * first q f y

lemma zeroImpossible [IsDomain A] [CharZero A] (q y : A) (h₁ : q ^ 4 + 4 ≠ 0)
    (h₂ : q ^ 2 + 1 ≠ 0) (h₃ : q ^ 4 + 3 ≠ 0)
    (he : first q 0 y = 0) (hd : second q 0 y = 0) : False := by
  unfold second at hd
  rw [he, mul_zero, add_zero] at hd
  by_cases hy : y = 0
  · subst y
    have hh : (q ^ 2 + 1) ^ 2 * (q ^ 4 + 3) = 0 := by
      unfold velocity at hd
      linear_combination hd
    exact (mul_ne_zero (pow_ne_zero _ h₂) h₃) hh
  have ht : q ^ 4 + 4 - (1 + y ^ 2) ^ 2 = 0 := by
    simpa using (mul_eq_zero.mp he).resolve_left hy
  have hu : 1 + y ^ 2 ≠ 0 := by
    intro h
    simp [h, h₁] at ht
  have hv : q ^ 2 - (1 + y ^ 2) ≠ 0 := by
    intro h
    have h4 : (4 : A) = 0 := by
      linear_combination ht - (q ^ 2 + (1 + y ^ 2)) * h
    norm_num at h4
  have hw : velocity q 0 y = 2 * (1 + y ^ 2) * (q ^ 2 - (1 + y ^ 2)) := by
    unfold velocity
    linear_combination ht
  rw [hw, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, ht,
    zero_sub] at hd
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu) hv)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) hu)) hd

variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma phaseIntegral {R : Type} [CommRing R] [IsDomain R] [Algebra R L]
    (q f k l : R) (y : L)
    (h : (first (algebraMap R L q) (algebraMap R L f) y) ^ 2 =
      (algebraMap R L f) ^ 3 * (algebraMap R L k - algebraMap R L l * algebraMap R L f)) :
    IsIntegral R y := by
  let b := q ^ 4 + 3 + (2 * q ^ 2 - 4) * f + f ^ 2
  let d := f ^ 3 * (k - l * f)
  let p : R[X] := X ^ 5 + (2 * X ^ 3 - C b * X)
  have hm : p.Monic := monic_X_pow_add (by compute_degree!)
  refine ⟨p ^ 2 - C d, (hm.pow 2).sub_of_left ?_, ?_⟩
  · have hd : p.degree = 5 := by unfold p; compute_degree!
    rw [degree_pow, hd]
    exact degree_C_le.trans_lt (by norm_num)
  · rw [← aeval_def]
    simp only [p, b, d, map_sub, map_pow, map_mul, aeval_C, aeval_X, map_add, map_ofNat]
    unfold first at h
    linear_combination h

lemma algebraicObstruction [CharZero K] (q k l : K) (f y : L)
    (hq : q ^ 4 + 4 ≠ 0) (hq' : q ^ 2 + 1 ≠ 0) (hq'' : q ^ 4 + 3 ≠ 0)
    (ht : Transcendental K f)
    (h : (first (algebraMap K L q) f y) ^ 2 =
      f ^ 3 * (algebraMap K L k - algebraMap K L l * f))
    (h' : second (algebraMap K L q) f y =
      2 * f ^ 2 * (3 * algebraMap K L k - 4 * algebraMap K L l * f)) : False := by
  let : Algebra K[X] L := (aeval f (R := K)).toRingHom.toAlgebra
  have hX : algebraMap K[X] L X = f := aeval_X f
  have hC (x : K) : algebraMap K[X] L (C x) = algebraMap K L x := aeval_C f x
  have hi : IsIntegral K[X] y := phaseIntegral (C q) X (C k) (C l) y
    (by rw [hX, hC, hC, hC]; exact h)
  let R := integralClosure K[X] L
  let i := algebraMap K[X] R
  let v : R := ⟨y, hi⟩
  have hsub : Function.Injective R.val := Subtype.val_injective
  have hX' : R.val (i X) = f := hX
  have hC' (x : K) : R.val (i (C x)) = algebraMap K L x := hC x
  have hv : R.val v = y := rfl
  have he : (first (i (C q)) (i X) v) ^ 2 =
      i X ^ 3 * (i (C k) - i (C l) * i X) := by
    apply hsub
    simp only [first, map_pow, map_mul, map_sub, map_add, map_one, map_ofNat, hX', hC', hv]
    exact h
  have hd : second (i (C q)) (i X) v = 2 * i X ^ 2 * (3 * i (C k) - 4 * i (C l) * i X) := by
    apply hsub
    simp only [second, first, velocity, map_pow, map_mul, map_sub, map_add, map_one,
      map_ofNat, hX', hC', hv]
    exact h'
  let P := RingHom.ker (evalRingHom (0 : K))
  have hm : Ideal.comap i ⊥ ≤ P := by
    intro x hx
    have hx' : i x = 0 := hx
    have hz : x = 0 := (transcendental_iff_injective.mp ht) (by
      rw [map_zero]
      change R.val (i x) = 0
      rw [hx', map_zero])
    rw [hz]
    exact P.zero_mem
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, _, hQ, hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal R) hm
  let j := Ideal.Quotient.mk Q
  let a := (j.comp i).comp C
  have : CharZero (R ⧸ Q) := (RingHom.charZero_iff a.injective).mp inferInstance
  have hj : j (i X) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hu]
    change eval (0 : K) X = 0
    exact eval_X
  have he' : (first (a q) 0 (j v)) ^ 2 = 0 := by
    have t := congrArg j he
    simp only [first, map_pow, map_mul, map_sub, map_add, map_one, map_ofNat, hj,
      zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] at t
    exact t
  refine zeroImpossible (a q) (j v) ?_ ?_ ?_ ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp he') ?_
  · simpa [map_ofNat] using (map_ne_zero_iff a a.injective).mpr hq
  · simpa [map_ofNat] using (map_ne_zero_iff a a.injective).mpr hq'
  · simpa [map_ofNat] using (map_ne_zero_iff a a.injective).mpr hq''
  · have t := congrArg j hd
    simp only [second, first, velocity, map_pow, map_mul, map_sub, map_add, map_one,
      map_ofNat, hj, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] at t
    simpa only [a, second, first, velocity, RingHom.comp_apply, zero_pow (by decide :
      (2 : ℕ) ≠ 0), mul_zero, zero_mul] using t

end HalfWave

noncomputable section

namespace HalfWave

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db71727b2c4e3af911597d09650842e49f664593/proofs/mo-304010.lean#L8553-L8796 (via LTS Wiki)

lemma derivation_pow_field {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a : F) (n : ℕ) :
    D (a ^ n) = (n : F) * a ^ (n - 1) * D a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, D.leibniz, ih]
    simp only [smul_eq_mul]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      ring

lemma derivation_aeval_of_vanish {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (D : Derivation R L L) (hK : ∀ c : K, D (algebraMap K L c) = 0)
    (P : Polynomial K) (a : L) :
    D (Polynomial.aeval a P) = Polynomial.aeval a P.derivative * D a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
    rw [D.leibniz, hK c, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, derivation_pow_field]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, map_mul, map_add, map_one,
        map_natCast, Nat.cast_add, Nat.cast_one]
      ring

lemma poly_derivative_ne_zero_of_natDegree_pos {K : Type*} [Field K] [CharZero K]
    {P : Polynomial K} (hdeg : 0 < P.natDegree) : P.derivative ≠ 0 := by
  intro hz
  have h := congr_arg (fun q : Polynomial K => q.coeff (P.natDegree - 1)) hz
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hdeg] at h
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hP0; simp [hP0] at hdeg)
  have hdeg_ne : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hcast : ((P.natDegree - 1 : ℕ) : K) + 1 = (P.natDegree : K) := by
    exact_mod_cast (Nat.sub_add_cancel hdeg)
  rw [hcast] at h
  exact (mul_eq_zero.mp h).elim hlead hdeg_ne

lemma derivation_eq_zero_of_isAlgebraic {R K L : Type*} [CommRing R] [Field K] [Field L]
    [CharZero K] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (D : Derivation R L L) (hK : ∀ c : K, D (algebraMap K L c) = 0)
    {a : L} (ha : IsAlgebraic K a) :
    D a = 0 := by
  have hint : IsIntegral K a := ha.isIntegral
  set P := minpoly K a
  have hP0 : Polynomial.aeval a P = 0 := minpoly.aeval K a
  have hD0 := derivation_aeval_of_vanish D hK P a
  rw [hP0, map_zero] at hD0
  have hderiv_ne : Polynomial.aeval a P.derivative ≠ 0 := by
    have hdeg : 0 < P.natDegree := minpoly.natDegree_pos hint
    have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero_of_natDegree_pos hdeg
    have hP'_lt : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt hdeg.ne'
    intro hzero
    have hdvd : P ∣ P.derivative := minpoly.dvd K a hzero
    exact absurd (Polynomial.natDegree_le_of_dvd hdvd hP'_ne) (not_le.mpr hP'_lt)
  exact (mul_eq_zero.mp hD0.symm).resolve_left hderiv_ne

variable {L : Type} [Field L] (D : Derivation ℤ L L)

def constants : Subfield L where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' {x y} hx hy := by
    show D (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    show D (-x) = 0
    rw [map_neg, hx, neg_zero]
  mul_mem' {x y} hx hy := by
    show D (x * y) = 0
    rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  inv_mem' {x} hx := by
    show D x⁻¹ = 0
    rw [D.leibniz_inv, hx, smul_zero]

lemma dnum (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : L) = 0 := D.map_natCast n

lemma second_identity (q f y : L) (hq : D q = 0)
    (hf : q * D f = first q f y) (hy : 4 * q * D y = velocity q f y) :
    4 * q ^ 2 * D (D f) = second q f y := by
  have h := congrArg D hf
  simp only [first, map_add, map_sub, Derivation.leibniz, derivation_pow_field, smul_eq_mul,
    dnum, hq, Derivation.map_one_eq_zero] at h
  norm_num at h
  unfold second
  rw [← hf, ← hy]
  linear_combination 4 * q * h

lemma phaseImpossible [CharZero L] (q T c f y : L)
    (hq : q ^ 4 + 4 ≠ 0) (hq' : q ^ 2 + 1 ≠ 0) (hq'' : q ^ 4 + 3 ≠ 0)
    (dq : D q = 0) (dc : D c = 0) (dt : D T = c) (hc : c ≠ 0)
    (ht : 1 + T ^ 2 ≠ 0) (hK : D ((1 + T ^ 2) * f) = 0)
    (hf : q * D f = first q f y) (hy : 4 * q * D y = velocity q f y) : False := by
  have h₂ := second_identity D q f y dq hf hy
  by_cases hf0 : f = 0
  · subst f
    exact zeroImpossible q y hq hq' hq'' (by simpa using hf.symm) (by simpa using h₂.symm)
  let C := constants D
  let Q : C := ⟨q, dq⟩
  let U : C := ⟨c, dc⟩
  let A : C := ⟨(1 + T ^ 2) * f, hK⟩
  let k := 4 * Q ^ 2 * U ^ 2 / A
  let l := k / A
  have hA : (1 + T ^ 2) * f ≠ 0 := mul_ne_zero ht hf0
  have hx : (1 + T ^ 2) * D f + 2 * T * c * f = 0 := by
    rw [D.leibniz, map_add, D.map_one_eq_zero, derivation_pow_field, dt] at hK
    norm_num at hK
    linear_combination hK
  have nd : D f ≠ 0 := by
    intro hn
    have nt : T ≠ 0 := by
      rintro rfl
      exact hc (dt.symm.trans (map_zero D))
    rw [hn, mul_zero, zero_add] at hx
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) hc) hf0 hx
  have tr : Transcendental C f := by
    intro ha
    exact nd (derivation_eq_zero_of_isAlgebraic D (fun z : C ↦ z.property) ha)
  have hQ : algebraMap C L Q = q := rfl
  have hqC : Q ^ 4 + 4 ≠ 0 := fun h ↦ hq (by
    simpa [hQ, map_ofNat] using congrArg (algebraMap C L) h)
  have hqC' : Q ^ 2 + 1 ≠ 0 := fun h ↦ hq' (by
    simpa [hQ] using congrArg (algebraMap C L) h)
  have hqC'' : Q ^ 4 + 3 ≠ 0 := fun h ↦ hq'' (by
    simpa [hQ, map_ofNat] using congrArg (algebraMap C L) h)
  have he : (q * D f) ^ 2 = f ^ 3 * (algebraMap C L k - algebraMap C L l * f) := by
    change (q * D f) ^ 2 = f ^ 3 * (4 * q ^ 2 * c ^ 2 / ((1 + T ^ 2) * f) -
      4 * q ^ 2 * c ^ 2 / ((1 + T ^ 2) * f) / ((1 + T ^ 2) * f) * f)
    have hh : D f = -(2 * T * c * f) / (1 + T ^ 2) := by
      rw [eq_div_iff ht]
      linear_combination hx
    rw [hh]
    field_simp
    ring
  apply algebraicObstruction Q k l f y hqC hqC' hqC'' tr
  · rw [hf] at he
    exact he
  · have hd := congrArg D he
    have hconst (a : C) : D (algebraMap C L a) = 0 := a.property
    simp only [derivation_pow_field, Derivation.leibniz, map_sub, smul_eq_mul, dq, hconst] at hd
    norm_num at hd
    change second q f y = _
    rw [← h₂]
    apply mul_left_cancel₀ nd
    linear_combination 2 * hd

end HalfWave

noncomputable section

namespace HalfWave

variable {L : Type} [Field L] (D : Derivation ℤ L L)

lemma ratioDerivs (u c l q b w : L) (hn : c ^ 2 + (u * l) ^ 2 ≠ 0)
    (du : D u = 1 - u ^ 2) (dc : D c = q * w * l) (dl : D l = -(q * w) * c)
    (h₁ : b * c + w * (u * l) = l) (h₂ : b * (u * l) - w * c = -(u * c)) :
    D b = -q * w * (1 + b ^ 2 - w ^ 2) - 2 * b * w ∧
    D w = 1 + b ^ 2 - w ^ 2 - 2 * q * b * w ^ 2 := by
  let a := -q * w * (1 + b ^ 2 - w ^ 2) - 2 * b * w
  let d := 1 + b ^ 2 - w ^ 2 - 2 * q * b * w ^ 2
  have e₁ := congrArg D h₁
  have e₂ := congrArg D h₂
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, dc, dl, du] at e₁ e₂
  have g₁ : (D b - a) * c + (D w - d) * (u * l) = 0 := by
    dsimp [a, d]
    linear_combination e₁ + (q * w * b + w + u) * h₁ + (q * w * w - b) * h₂
  have g₂ : (D b - a) * (u * l) - (D w - d) * c = 0 := by
    dsimp [a, d]
    linear_combination e₂ + (b - q * w * w) * h₁ + (q * w * b + w + u) * h₂
  constructor
  · change D b = a
    apply mul_left_cancel₀ hn
    linear_combination c * g₁ + (u * l) * g₂
  · change D w = d
    apply mul_left_cancel₀ hn
    linear_combination (u * l) * g₁ - c * g₂

lemma phaseODE (q b w f y : L) (dq : D q = 0)
    (db : D b = -q * w * (1 + b ^ 2 - w ^ 2) - 2 * b * w)
    (dw : D w = 1 + b ^ 2 - w ^ 2 - 2 * q * b * w ^ 2)
    (hf : f = 1 - 2 * q * b + (q * w) ^ 2 - q ^ 2)
    (hy : y = q * w) :
    q * D f = first q f y ∧ 4 * q * D y = velocity q f y := by
  subst f y
  simp only [first, velocity, Derivation.leibniz, derivation_pow_field, map_sub, map_add,
    dnum, Derivation.map_one_eq_zero, dq, db, dw, smul_eq_mul]
  norm_num
  constructor <;> ring

lemma phaseConservation (T m e c f N : L)
    (dt : D T = c) (dn : D N = 0) (hm : (1 + T ^ 2) * m = 1)
    (de : D e = -(c * T * m * e)) (hf : f = 2 * N * m - e ^ 2) :
    D ((1 + T ^ 2) * f) = 0 := by
  rw [hf, mul_sub, mul_left_comm, hm, mul_one]
  simp only [map_sub, Derivation.leibniz, derivation_pow_field, smul_eq_mul, de,
    dnum, dn, map_add, Derivation.map_one_eq_zero, dt]
  norm_num
  linear_combination 2 * c * T * e ^ 2 * hm

lemma phaseFactors (C S c l u h r : L) (hg : C * c - S * u * l = 0)
    (hh : h = S * c + C * u * l) (hr : r = C * l + S * u * c)
    (hθ : C ^ 2 + S ^ 2 = 1) (hη : c ^ 2 + l ^ 2 = 1) :
    C * h = u * l ∧ S * h = c ∧ h ^ 2 = c ^ 2 + (u * l) ^ 2 ∧ r * h = u := by
  have hc : C * h = u * l := by
    linear_combination C * hh + S * hg + u * l * hθ
  have hs : S * h = c := by
    linear_combination S * hh - C * hg + c * hθ
  refine ⟨hc, hs, ?_, ?_⟩
  · linear_combination h * hh + c * hs + (u * l) * hc
  · linear_combination h * hr + l * hc + u * c * hs + u * hη

lemma ratioEq (S c l u h r b w : L)
    (hn : h ≠ 0) (hh : h ^ 2 = c ^ 2 + (u * l) ^ 2)
    (hc : S * h = c) (hr : r * h = u) (hη : c ^ 2 + l ^ 2 = 1)
    (hb : b * h = (1 - u ^ 2) * S * l) (hw : w * h = r) :
    b * c + w * (u * l) = l ∧ b * (u * l) - w * c = -(u * c) := by
  have h1 : b * h ^ 2 = (1 - u ^ 2) * c * l := by
    linear_combination h * hb + (1 - u ^ 2) * l * hc
  have h2 : w * h ^ 2 = u := by linear_combination h * hw + hr
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    linear_combination c * h1 + u * l * h2 - l * hh - u ^ 2 * l * hη
  · apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    linear_combination u * l * h1 - c * h2 + u * c * hh + u * c * hη

lemma fieldObstruction [CharZero L] (q N T m e a P C S c l u h r : L)
    (hq : q ≠ 0) (hq₁ : q ^ 4 + 4 ≠ 0) (hq₂ : q ^ 2 + 1 ≠ 0)
    (hq₃ : q ^ 4 + 3 ≠ 0) (ha : a ≠ 0) (dq : D q = 0) (dn : D N = 0) (da : D a = 0)
    (hm : (1 + T ^ 2) * m = 1) (hp : P = q ^ 2 - 1 + 2 * N * m - e ^ 2)
    (hθ : C ^ 2 + S ^ 2 = 1) (hη : c ^ 2 + l ^ 2 = 1)
    (hh : h = S * c + C * u * l) (hr : r = C * l + S * u * c)
    (dT : D T = -q * h * a) (de : D e = q * h * (a * T * m * e))
    (dC : D C = S * (P * h + q * (1 - u ^ 2) * S * l))
    (dc : D c = -(q ^ 2 * r) * l) (dl : D l = q ^ 2 * r * c)
    (du : D u = -q * h * (1 - u ^ 2))
    (hg : C * c - S * u * l = 0)
    (dh : P * h ^ 2 + 2 * q * (1 - u ^ 2) * h * S * l - q ^ 2 * r ^ 2 = 0) :
    False := by
  obtain ⟨hc, hs, hh₂, hr'⟩ := phaseFactors C S c l u h r hg hh hr hθ hη
  have hn : h ≠ 0 := by
    intro hz
    have hu : u = 0 := by rw [← hr', hz, mul_zero]
    have hcz : c = 0 := by rw [← hs, hz, mul_zero]
    have hl : l ≠ 0 := by
      intro he
      simp [he, hcz] at hη
    have hR : r = 0 := by
      by_contra hn
      simp [hz, hq, hn] at dh
    have hC : C = 0 := by simpa [hu, hR, hl] using hr.symm
    have hS : S ≠ 0 := by
      intro he
      simp [he, hC] at hθ
    simp [hz, hu, hC, hq, hS, hl] at dC
  let w := r / h
  let b := (1 - u ^ 2) * S * l / h
  let d : Derivation ℤ L L := (-q * h)⁻¹ • D
  have hw : w * h = r := div_mul_cancel₀ _ hn
  have hb : b * h = (1 - u ^ 2) * S * l := div_mul_cancel₀ _ hn
  have dx (x v : L) (hx : D x = -q * h * v) : d x = v := by
    change (-q * h)⁻¹ * D x = v
    rw [hx, inv_mul_cancel_left₀ (mul_ne_zero (neg_ne_zero.mpr hq) hn)]
  obtain ⟨h1, h2⟩ := ratioEq S c l u h r b w hn hh₂ hs hr' hη hb hw
  obtain ⟨db, dw⟩ := ratioDerivs d u c l q b w (hh₂ ▸ pow_ne_zero 2 hn)
    (dx _ _ du) (dx _ _ (by rw [dc, ← hw]; ring)) (dx _ _ (by rw [dl, ← hw]; ring)) h1 h2
  let f := 2 * N * m - e ^ 2
  have hf : f = 1 - 2 * q * b + (q * w) ^ 2 - q ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    dsimp [f]
    rw [← hw, hp] at dh
    linear_combination dh + 2 * q * h * hb
  have hq' : d q = 0 := dx _ _ (by rw [dq, mul_zero])
  obtain ⟨h3, h4⟩ := phaseODE d q b w f (q * w) hq' db dw hf rfl
  have h5 := phaseConservation d T m e a f N (dx _ _ dT)
    (dx _ _ (by rw [dn, mul_zero])) hm (dx _ _ (by rw [de]; ring)) rfl
  exact phaseImpossible d q T a f (q * w) hq₁ hq₂ hq₃ hq' (dx _ _ (by rw [da, mul_zero]))
    (dx _ _ dT) ha (left_ne_zero_of_mul_eq_one hm) h5 h3 h4

end HalfWave

noncomputable section

namespace HalfWave

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9721a68742694927283d787ea7ebeca99bfae42/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R3.lean#L459-L498 (via LTS Wiki)
-- Credit: @jangsa

section Fractions

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] [IsDomain R]

lemma extendDerivation (D : Derivation K R R) (L : Type) [Field L]
    [Algebra R L] [IsFractionRing R L] :
    ∃ δ : Derivation ℤ L L, Function.Semiconj (algebraMap R L) D δ := by
  let i := algebraMap R L
  have inj : Function.Injective i := IsFractionRing.injective R L
  have rep (t : L) : ∃ a b : R, i b ≠ 0 ∧ i a = t * i b := by
    obtain ⟨a,b,hb,ht⟩ := IsFractionRing.div_surjective R t
    have hn := map_ne_zero_of_mem_nonZeroDivisors i inj hb
    exact ⟨a,b,hn,(div_eq_iff hn).mp ht⟩
  have ex (t : L) : ∃ u : L, ∀ a b : R, i b ≠ 0 → i a = t * i b →
      i b * u = i (D a) - t * i (D b) := by
    obtain ⟨x,y,hy,hx⟩ := rep t
    refine ⟨(i (D x) - t * i (D y)) / i y, ?_⟩
    intro a b _ ha
    have h : x*b = a*y := inj (by rw [map_mul, map_mul, hx, ha]; ring)
    have e := congrArg (fun z => i (D z)) h
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, ha] at e
    rw [← mul_div_assoc, div_eq_iff hy]
    linear_combination e
  choose δ hd using ex
  have add (t u : L) : δ (t+u) = δ t + δ u := by
    obtain ⟨x,y,hy,hx⟩ := rep t
    obtain ⟨a,b,hb,ha⟩ := rep u
    have e := hd (t+u) (x*b+a*y) (y*b) (by rw [map_mul]; exact mul_ne_zero hy hb)
      (by rw [map_add, map_mul, map_mul, map_mul, hx, ha]; ring)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, ha] at e
    apply mul_left_cancel₀ (mul_ne_zero hy hb)
    linear_combination e - i b * hd t x y hy hx - i y * hd u a b hb ha
  have mul (t u : L) : δ (t*u) = t * δ u + u * δ t := by
    obtain ⟨x,y,hy,hx⟩ := rep t
    obtain ⟨a,b,hb,ha⟩ := rep u
    have e := hd (t*u) (x*a) (y*b) (by rw [map_mul]; exact mul_ne_zero hy hb)
      (by rw [map_mul, map_mul, hx, ha]; ring)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, ha] at e
    apply mul_left_cancel₀ (mul_ne_zero hy hb)
    linear_combination e - u * i b * hd t x y hy hx - t * i y * hd u a b hb ha
  refine ⟨Derivation.mk' (AddMonoidHom.mk' δ add).toIntLinearMap mul, ?_⟩
  intro a
  change i (D a) = δ (i a)
  simpa [D.map_one_eq_zero] using (hd (i a) a 1 (by simp) (by simp)).symm

end Fractions

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9721a68742694927283d787ea7ebeca99bfae42/proofs/zariski-cancellation-affine-three-space.R1.H3.lean#L28-L73 (via LTS Wiki)
-- Credit: @GusEllerm

private lemma derivation_iterate_leibniz {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) :
    ∀ (n : ℕ) (x y : A),
      (⇑D)^[n] (x * y) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k] y)
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', derivation_iterate_leibniz D n x y, map_sum]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          D ((n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k] y)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k + 1] x * (⇑D)^[n - k] y) +
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k + 1] y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_nsmul, D.leibniz, smul_add]
      simp only [smul_eq_mul, Function.iterate_succ_apply']
      rw [mul_comm ((⇑D)^[n - k] y) (D ((⇑D)^[k] x)), add_comm]
    rw [hstep]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k + 1] x * (⇑D)^[n - k] y) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then 0 else n.choose (k - 1)) • ((⇑D)^[k] x * (⇑D)^[n + 1 - k] y) := by
      symm
      rw [Finset.sum_range_succ']
      simp [Nat.succ_sub_succ_eq_sub]
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k + 1] y) =
        ∑ k ∈ Finset.range (n + 2),
          (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n + 1 - k] y) := by
      symm
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_smul,
        add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.sub_add_comm hkn]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_succ_succ]

variable {R : Type} [CommRing R] (D : Derivation ℤ R R) (I : Ideal R)

def jetKernel : Ideal R where
  carrier := {x | ∀ n : ℕ, (⇑D)^[n] x ∈ I}
  zero_mem' n := by rw [Function.iterate_fixed (map_zero D)]; exact I.zero_mem
  add_mem' {x y} hx hy n := by
    rw [iterate_map_add]
    exact I.add_mem (hx n) (hy n)
  smul_mem' x y hy n := by
    rw [smul_eq_mul, derivation_iterate_leibniz]
    refine I.sum_mem fun k _ ↦ ?_
    exact I.nsmul_mem (I.mul_mem_left _ (hy (n - k))) _

lemma jetPrime [Algebra ℝ R] [I.IsPrime] : (jetKernel D I).IsPrime := by
  classical
  refine ⟨fun he ↦ ?_, ?_⟩
  · have h : (1 : R) ∈ jetKernel D I := he.symm ▸ Submodule.mem_top
    exact (Ideal.IsPrime.ne_top' (I := I)) (I.eq_top_iff_one.mpr (h 0))
  intro a b hab
  by_contra! hh
  obtain ⟨ha, hb⟩ := hh
  have h1 : ∃ n : ℕ, (⇑D)^[n] a ∉ I := not_forall.mp ha
  have h2 : ∃ n : ℕ, (⇑D)^[n] b ∉ I := not_forall.mp hb
  let i := Nat.find h1
  let j := Nat.find h2
  let π := Ideal.Quotient.mk I
  have : CharZero (R ⧸ I) :=
    (RingHom.charZero_iff (algebraMap ℝ (R ⧸ I)).injective).mp inferInstance
  have e : π ((⇑D)^[i + j] (a * b)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hab (i + j))
  rw [derivation_iterate_leibniz, map_sum, Finset.sum_eq_single_of_mem i
    (Finset.mem_range.mpr (by omega))] at e
  · have ai : π ((⇑D)^[i] a) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (Nat.find_spec h1)
    have bj : π ((⇑D)^[j] b) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (Nat.find_spec h2)
    rw [map_nsmul, nsmul_eq_mul, map_mul, Nat.add_sub_cancel_left] at e
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') (mul_ne_zero ai bj) e
  · intro k hmem hk
    have bound := Finset.mem_range.mp hmem
    rw [map_nsmul, map_mul]
    rcases lt_or_gt_of_ne hk with h | h
    · have hz : π ((⇑D)^[k] a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (not_not.mp (Nat.find_min h1 h))
      simp [hz]
    · have hz : π ((⇑D)^[i + j - k] b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (not_not.mp (Nat.find_min h2 (show i + j - k < j by omega)))
      simp [hz]

def jetIdeal (g : R) : Ideal R := Ideal.span (Set.range (fun n : ℕ ↦ (⇑D)^[n] g))

lemma jetTop [Algebra ℝ R] (g : R)
    (h : ∀ (L : Type) [Field L] [CharZero L] (φ : R →+* L) (d : Derivation ℤ L L),
      Function.Semiconj φ D d → φ g = 0 → False) : jetIdeal D g = ⊤ := by
  by_contra hn
  obtain ⟨P, hp, he⟩ := Ideal.exists_le_maximal (jetIdeal D g) hn
  let J := jetKernel D P
  have : J.IsPrime := jetPrime D P
  let π := Ideal.Quotient.mkₐ ℤ J
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective ℤ J
  have hd : ∀ x : R, π x = 0 → π (D x) = 0 := by
    intro x hx
    rw [show ⇑π = ⇑(Ideal.Quotient.mk J) from rfl, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    intro n
    exact hx (n + 1)
  let d := Derivation.liftOfSurjective hπ hd
  let L := FractionRing (R ⧸ J)
  let i := algebraMap (R ⧸ J) L
  have : CharZero L :=
    (RingHom.charZero_iff (i.comp (algebraMap ℝ (R ⧸ J))).injective).mp inferInstance
  obtain ⟨δ, hδ⟩ := extendDerivation d L
  refine h L (i.comp π.toRingHom) δ ?_ ?_
  · intro x
    change i (π (D x)) = δ (i (π x))
    rw [← Derivation.liftOfSurjective_apply hπ hd x]
    exact hδ (π x)
  · have hg : g ∈ J := fun n ↦ he (Ideal.subset_span ⟨n, rfl⟩)
    change i (Ideal.Quotient.mk J g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]

end HalfWave

noncomputable section

namespace HalfWave

variable {R : Type} [CommRing R] [Algebra ℝ R] (X : Derivation ℤ R R)

lemma modeTop (q N T m e a P C S c l u h r g : R)
    (hq : IsUnit q) (hq₁ : IsUnit (q ^ 4 + 4)) (hq₂ : IsUnit (q ^ 2 + 1))
    (hq₃ : IsUnit (q ^ 4 + 3)) (ha : IsUnit a) (dq : X q = 0) (dn : X N = 0) (da : X a = 0)
    (hm : (1 + T ^ 2) * m = 1) (hp : P = q ^ 2 - 1 + 2 * N * m - e ^ 2)
    (hθ : C ^ 2 + S ^ 2 = 1) (hη : c ^ 2 + l ^ 2 = 1)
    (hh : h = S * c + C * u * l) (hr : r = C * l + S * u * c)
    (dT : X T = -q * h * a) (de : X e = q * h * (a * T * m * e))
    (dC : X C = S * (P * h + q * (1 - u ^ 2) * S * l))
    (dc : X c = -(q ^ 2 * r) * l) (dl : X l = q ^ 2 * r * c)
    (du : X u = -q * h * (1 - u ^ 2))
    (hg : g = C * c - S * u * l)
    (dh : X g = P * h ^ 2 + 2 * q * (1 - u ^ 2) * h * S * l - q ^ 2 * r ^ 2) :
    jetIdeal X g = ⊤ := by
  apply jetTop
  intro L _ _ φ d hd hz
  have hD : ∀ x, φ (X x) = d (φ x) := hd
  have he : φ (X g) = 0 := by rw [hD, hz, map_zero]
  have h0 : φ (C * c - S * u * l) = 0 := hg ▸ hz
  have H₁ := (hq₁.map φ).ne_zero
  have H₂ := (hq₂.map φ).ne_zero
  have H₃ := (hq₃.map φ).ne_zero
  simp only [map_add, map_pow, map_one, map_ofNat] at H₁ H₂ H₃
  refine fieldObstruction d (φ q) (φ N) (φ T) (φ m) (φ e) (φ a) (φ P) (φ C) (φ S)
    (φ c) (φ l) (φ u) (φ h) (φ r) (hq.map φ).ne_zero H₁ H₂ H₃ (ha.map φ).ne_zero
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    first
    | rw [← hD]; simp only [dq, dn, da, dT, de, dC, dc, dl, du, map_zero, map_one,
        map_add, map_sub, map_mul, map_pow, map_neg]
    | simpa only [map_zero, map_one, map_add, map_sub, map_mul, map_pow, map_neg,
        map_ofNat] using congrArg φ hm
    | simpa only [map_zero, map_one, map_add, map_sub, map_mul, map_pow, map_neg,
        map_ofNat] using congrArg φ hp
    | simpa only [map_add, map_pow, map_one] using congrArg φ hθ
    | simpa only [map_add, map_pow, map_one] using congrArg φ hη
    | simpa only [map_add, map_mul] using congrArg φ hh
    | simpa only [map_add, map_mul] using congrArg φ hr
    | simpa only [map_sub, map_mul] using h0
    | simpa only [dh, map_one, map_add, map_sub, map_mul, map_pow, map_ofNat] using he

end HalfWave

noncomputable section

namespace HalfWave

variable {R : Type} [CommRing R] (D : Derivation ℤ R R)

-- Source: https://arxiv.org/abs/2610.25327v3, Lemma 3.4 (first-order real correction)
-- Credit: SirMacke for the first-order Lean argument in the problem notes

lemma jetStep (g : R) {x : R} (hx : x ∈ jetIdeal D g) : D x ∈ jetIdeal D g := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact (jetIdeal D g).zero_mem
  | add x y _ _ h k => rw [map_add]; exact (jetIdeal D g).add_mem h k
  | smul a x hx h =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact (jetIdeal D g).add_mem ((jetIdeal D g).mul_mem_left _ h)
      ((jetIdeal D g).mul_mem_right _ hx)
  | mem x h =>
    obtain ⟨n, rfl⟩ := h
    apply Ideal.subset_span
    exact ⟨n + 1, Function.iterate_succ_apply' D n g⟩

lemma perturbed (E : Derivation ℤ R R) (J : Ideal R) (g g₀ : R)
    (hD : ∀ x, E x - D x ∈ J) (hJ : ∀ x ∈ J, E x ∈ J) (hg : g₀ - g ∈ J)
    (h : jetIdeal E g₀ = ⊤) :
    ∃ t ∈ jetIdeal D g, 1 - t ∈ J := by
  let I := jetIdeal D g
  have hs : jetIdeal E g₀ ≤ I ⊔ J := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero =>
      exact Submodule.mem_sup.mpr ⟨g, Ideal.subset_span ⟨0, rfl⟩, g₀ - g, hg, by simp⟩
    | succ n ih =>
      change (⇑E)^[n + 1] g₀ ∈ I ⊔ J
      rw [Function.iterate_succ_apply']
      obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp ih
      change x + y = (⇑E)^[n] g₀ at he
      rw [← he, map_add]
      exact Submodule.mem_sup.mpr ⟨D x, jetStep D g hx, E x - D x + E y,
        J.add_mem (hD x) (hJ _ hy), by ring⟩
  rw [h, top_le_iff] at hs
  obtain ⟨t, ht, u, hu, he⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ I ⊔ J by rw [hs]; exact Submodule.mem_top)
  exact ⟨t, ht, by rw [← he, add_sub_cancel_left]; exact hu⟩

lemma jetCoeff (I : Ideal R) (hI : ∀ x ∈ I, D x ∈ I) (g x : R)
    (hx : x ∈ jetIdeal D g) :
    ∀ s ∈ I, ∃ b ∈ I, ∃ φ ∈ I, x * s + D φ = b * g := by
  induction hx using Submodule.span_induction with
  | zero =>
    intro s _
    exact ⟨0, I.zero_mem, 0, I.zero_mem, by simp⟩
  | add x y _ _ h k =>
    intro s hs
    obtain ⟨b, hb, Φ, hΦ, he⟩ := h s hs
    obtain ⟨c, hc, Ψ, hΨ, hf⟩ := k s hs
    refine ⟨b + c, I.add_mem hb hc, Φ + Ψ, I.add_mem hΦ hΨ, ?_⟩
    rw [map_add]
    linear_combination he + hf
  | smul a x _ h =>
    intro s hs
    obtain ⟨b, hb, Φ, hΦ, he⟩ := h (a * s) (I.mul_mem_left _ hs)
    refine ⟨b, hb, Φ, hΦ, ?_⟩
    rw [smul_eq_mul]
    linear_combination he
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    change ∀ s ∈ I, ∃ b ∈ I, ∃ φ ∈ I, (⇑D)^[n] g * s + D φ = b * g
    induction n with
    | zero =>
      intro s hs
      exact ⟨s, hs, 0, I.zero_mem, by simp [mul_comm]⟩
    | succ n ih =>
      intro s hs
      obtain ⟨b, hb, Φ, hΦ, he⟩ := ih _ (hI _ hs)
      refine ⟨-b, I.neg_mem hb, -((⇑D)^[n] g * s) - Φ,
        I.sub_mem (I.neg_mem (I.mul_mem_left _ hs)) hΦ, ?_⟩
      rw [Function.iterate_succ_apply', map_sub, map_neg, D.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination -he

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356
open scoped ContDiff

def seqAlg : Subalgebra ℝ (ℕ → E4 → ℝ) where
  carrier := {f | ∀ k, ContDiff ℝ ∞ (f k)}
  algebraMap_mem' _ _ := contDiff_const
  mul_mem' hf hg k := (hf k).mul (hg k)
  add_mem' hf hg k := (hf k).add (hg k)

abbrev SM := ↥seqAlg

def ev (k : ℕ) (p : E4) : SM →+* ℝ :=
  (Pi.evalRingHom _ p).comp ((Pi.evalRingHom _ k).comp seqAlg.val.toRingHom)

lemma same {f g : SM} (h : ∀ k p, ev k p f = ev k p g) : f = g :=
  Subtype.ext (funext fun k ↦ funext (h k))

lemma smooth (f : SM) (k : ℕ) : ContDiff ℝ ∞ (f.val k) := f.property k

lemma diff (f : SM) (k : ℕ) (p : E4) : DifferentiableAt ℝ (f.val k) p :=
  (smooth f k).differentiable (by simp) p

def diffA (i : Fin 4) : SM →+ SM where
  toFun f := ⟨fun k ↦ pderiv i (f.val k), fun k ↦
    ((smooth f k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_zero' := by
    apply same
    intro k p
    change fderiv ℝ (fun _ : E4 ↦ (0 : ℝ)) p _ = 0
    simp
  map_add' f g := by
    apply same
    intro k p
    change pderiv i (f.val k + g.val k) p = pderiv i (f.val k) p + pderiv i (g.val k) p
    rw [pderiv, fderiv_add (diff f k p) (diff g k p)]
    rfl

def d (i : Fin 4) : Derivation ℤ SM SM where
  toLinearMap := (diffA i).toIntLinearMap
  map_one_eq_zero' := by
    apply same
    intro k p
    change fderiv ℝ (fun _ : E4 ↦ (1 : ℝ)) p _ = 0
    simp
  leibniz' f g := by
    apply same
    intro k p
    change pderiv i (f.val k * g.val k) p =
      f.val k p * pderiv i (g.val k) p + g.val k p * pderiv i (f.val k) p
    rw [pderiv, fderiv_mul (diff f k p) (diff g k p)]
    rfl

lemma ev_d (i : Fin 4) (k : ℕ) (p : E4) (f : SM) :
    ev k p (d i f) = pderiv i (f.val k) p := rfl

def num (v : ℕ → ℝ) : SM := ⟨fun k _ ↦ v k, fun _ ↦ contDiff_const⟩

lemma d_num (i : Fin 4) (v : ℕ → ℝ) : d i (num v) = 0 := by
  apply same
  intro k p
  change fderiv ℝ (fun _ : E4 ↦ v k) p _ = 0
  simp

def liftFn (φ : ℝ → ℝ) (hf : ContDiff ℝ ∞ φ) (f : SM) : SM :=
  ⟨fun k ↦ φ ∘ f.val k, fun k ↦ hf.comp (smooth f k)⟩

lemma d_chain (i : Fin 4) (g f a : SM) (φ : ℝ → ℝ)
    (hg : ∀ k p, ev k p g = φ (ev k p f))
    (hφ : ∀ k p, HasDerivAt φ (ev k p a) (ev k p f)) :
    d i g = a * d i f := by
  apply same
  intro k p
  have h : g.val k = φ ∘ f.val k := funext (hg k)
  rw [ev_d, h, pderiv, ((hφ k p).comp_hasFDerivAt p (diff f k p).hasFDerivAt).fderiv]
  rfl

def wave (f : SM) : SM := d 0 (d 0 f) - d 1 (d 1 f) - d 2 (d 2 f) - d 3 (d 3 f)

def cross (f g : SM) : SM :=
  d 0 f * d 0 g - d 1 f * d 1 g - d 2 f * d 2 g - d 3 f * d 3 g

lemma wave_mul (f g : SM) : wave (f * g) = wave f * g + 2 * cross f g + f * wave g := by
  simp only [wave, cross, Derivation.leibniz, smul_eq_mul, map_add]
  ring

def ex (f : SM) := liftFn Real.exp Real.contDiff_exp f

lemma d_ex (i : Fin 4) (f : SM) : d i (ex f) = ex f * d i f :=
  d_chain i _ f _ Real.exp (fun _ _ ↦ rfl) fun _ _ ↦ Real.hasDerivAt_exp _

lemma wave_ex (f : SM) : wave (ex f) = ex f * (wave f + cross f f) := by
  simp only [wave, cross, d_ex, Derivation.leibniz, smul_eq_mul]
  ring

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356

abbrev Region := ℕ → E4 → Prop

def allP : Region := fun _ _ ↦ True

def scale (k : ℕ) : ℝ := 2 ^ k

lemma scale_one (k : ℕ) : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

lemma scale_succ (k : ℕ) : scale (k + 1) = 2 * scale k := by
  unfold scale
  rw [pow_succ, mul_comm]

def H (k : ℕ) (p : E4) := 1 + scale k + |p 0 + p 2| + |p 1|

lemma H1 (k : ℕ) (p : E4) : 1 ≤ H k p := by
  unfold H
  linarith [scale_one k, abs_nonneg (p 0 + p 2), abs_nonneg (p 1)]

lemma Hs (k : ℕ) (p : E4) : scale k ≤ H k p := by
  unfold H
  linarith [abs_nonneg (p 0 + p 2), abs_nonneg (p 1)]

lemma Hp (k : ℕ) (p : E4) : 0 < H k p := lt_of_lt_of_le zero_lt_one (H1 k p)

def Size (U : Region) (f : SM) : Prop :=
  ∃ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k p, U k p → |ev k p f| ≤ C * H k p ^ a

def Fast (U : Region) (f : SM) : Prop :=
  ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k p, U k p → |ev k p f| * H k p ^ a ≤ C

variable {U W : Region} {f g : SM}

lemma sizeC (C : ℝ) (h : ∀ k p, U k p → |ev k p f| ≤ C) : Size U f :=
  ⟨0, |C|, abs_nonneg _, fun k p u ↦ by simpa using (h k p u).trans (le_abs_self C)⟩

lemma sizeR (r : ℝ) : Size U (algebraMap ℝ SM r) := sizeC |r| fun _ _ _ ↦ le_rfl

lemma fast0 : Fast U 0 := fun _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

lemma Fast.size (h : Fast U f) : Size U f := by
  obtain ⟨C, _, hc⟩ := h 0
  exact sizeC C fun k p u ↦ by simpa using hc k p u

lemma Size.add (h : Size U f) (l : Size U g) : Size U (f + g) := by
  obtain ⟨a, A, hA, ha⟩ := h
  obtain ⟨b, B, hB, hb⟩ := l
  refine ⟨a + b, A + B, add_nonneg hA hB, fun k p u ↦ ?_⟩
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((ha k p u).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (H1 k p) (Nat.le_add_right a b)) hA))
    ((hb k p u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (H1 k p)
      (Nat.le_add_left b a)) hB)))

lemma Size.mul (h : Size U f) (l : Size U g) : Size U (f * g) := by
  obtain ⟨a, A, hA, ha⟩ := h
  obtain ⟨b, B, hB, hb⟩ := l
  refine ⟨a + b, A * B, mul_nonneg hA hB, fun k p u ↦ ?_⟩
  rw [map_mul, abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (ha k p u) (hb k p u) (abs_nonneg _) ((abs_nonneg _).trans (ha k p u))

lemma Fast.add (h : Fast U f) (l : Fast U g) : Fast U (f + g) := by
  intro a
  obtain ⟨A, hA, ha⟩ := h a
  obtain ⟨B, hB, hb⟩ := l a
  refine ⟨A + B, add_nonneg hA hB, fun k p u ↦ ?_⟩
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (Hp k p).le _)).trans ?_
  rw [add_mul]
  exact add_le_add (ha k p u) (hb k p u)

lemma Size.fast (h : Size U f) (l : Fast U g) : Fast U (f * g) := by
  intro b
  obtain ⟨a, A, hA, ha⟩ := h
  obtain ⟨B, hB, hb⟩ := l (a + b)
  refine ⟨A * B, mul_nonneg hA hB, fun k p u ↦ ?_⟩
  rw [map_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha k p u) (abs_nonneg _))
    (pow_nonneg (Hp k p).le _)).trans ?_
  convert mul_le_mul_of_nonneg_left (hb k p u) hA using 1
  rw [pow_add]
  ring

def upto (P : SM → Prop) : ℕ → SM → Prop
  | 0, f => P f
  | m + 1, f => P f ∧ ∀ i, upto P m (d i f)

def Good (U : Region) (f : SM) : Prop := ∀ m, upto (Size U) m f
def Tiny (U : Region) (f : SM) : Prop := ∀ m, upto (Fast U) m f

variable {m : ℕ}

lemma upto.mono {P Q : SM → Prop} (h : upto P m f) (e : ∀ x, P x → Q x) : upto Q m f := by
  induction m generalizing f with
  | zero => exact e f h
  | succ m ih => exact ⟨e f h.1, fun i ↦ ih (h.2 i)⟩

lemma upto.val {P : SM → Prop} (h : upto P m f) : P f := by
  cases m
  · exact h
  · exact h.1

lemma upto.drop {P : SM → Prop} (h : upto P (m + 1) f) : upto P m f := by
  induction m generalizing f with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, fun i ↦ ih (h.2 i)⟩

lemma upto.add {P : SM → Prop} (a : ∀ {x y}, P x → P y → P (x + y))
    (hf : upto P m f) (hg : upto P m g) : upto P m (f + g) := by
  induction m generalizing f g with
  | zero => exact a hf hg
  | succ m ih =>
    refine ⟨a hf.1 hg.1, fun i ↦ ?_⟩
    rw [map_add]
    exact ih (hf.2 i) (hg.2 i)

lemma upto.product {P : SM → Prop} (a : ∀ {x y}, P x → P y → P (x + y))
    (b : ∀ {x y}, Size U x → P y → P (x * y))
    (hf : upto (Size U) m f) (hg : upto P m g) : upto P m (f * g) := by
  induction m generalizing f g with
  | zero => exact b hf hg
  | succ m ih =>
    refine ⟨b hf.1 hg.1, fun i ↦ ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]
    exact upto.add a (ih hf.drop (hg.2 i)) (ih (hf.2 i) hg.drop)

lemma upto.mul (hf : upto (Size U) m f) (hg : upto (Size U) m g) :
    upto (Size U) m (f * g) := upto.product Size.add Size.mul hf hg

lemma Good.size (h : Good U f) : Size U f := h 0
lemma Tiny.fast (h : Tiny U f) : Fast U f := h 0
lemma Tiny.good (h : Tiny U f) : Good U f := fun m ↦ (h m).mono fun _ l ↦ l.size

lemma Good.step (h : Good U f) (i : Fin 4) : Good U (d i f) := fun m ↦ (h (m+1)).2 i
lemma Tiny.step (h : Tiny U f) (i : Fin 4) : Tiny U (d i f) := fun m ↦ (h (m+1)).2 i

lemma Good.add (hf : Good U f) (hg : Good U g) : Good U (f + g) :=
  fun m ↦ upto.add Size.add (hf m) (hg m)

lemma Good.mul (hf : Good U f) (hg : Good U g) : Good U (f * g) :=
  fun m ↦ (hf m).mul (hg m)

lemma Tiny.add (hf : Tiny U f) (hg : Tiny U g) : Tiny U (f + g) :=
  fun m ↦ upto.add Fast.add (hf m) (hg m)

lemma Good.tiny (hf : Good U f) (hg : Tiny U g) : Tiny U (f * g) :=
  fun m ↦ upto.product Fast.add Size.fast (hf m) (hg m)

lemma tiny0 : Tiny U 0 := by
  intro m
  induction m with
  | zero => exact fast0
  | succ m ih => exact ⟨fast0, fun i ↦ by rw [map_zero]; exact ih⟩

lemma mkGood (hf : Size U f) (hd : ∀ i, Good U (d i f)) : Good U f := by
  rintro (_ | m)
  · exact hf
  · exact ⟨hf, fun i ↦ hd i m⟩

lemma goodNum {v : ℕ → ℝ} (h : Size U (num v)) : Good U (num v) :=
  mkGood h fun i ↦ by rw [d_num]; exact tiny0.good

lemma goodR (r : ℝ) : Good U (algebraMap ℝ SM r) :=
  goodNum (v := fun _ ↦ r) (sizeR r)

def slow (U : Region) : Subalgebra ℝ SM where
  carrier := {f | Good U f}
  algebraMap_mem' := goodR
  mul_mem' := Good.mul
  add_mem' := Good.add

lemma Good.sub (hf : Good U f) (hg : Good U g) : Good U (f - g) := (slow U).sub_mem hf hg
lemma Good.neg (hf : Good U f) : Good U (-f) := (slow U).neg_mem hf
lemma Good.pow (hf : Good U f) (m : ℕ) : Good U (f ^ m) := (slow U).pow_mem hf m
lemma good1 : Good U 1 := (slow U).one_mem
lemma goodOfNat (n : ℕ) [n.AtLeastTwo] : Good U (ofNat(n) : SM) := by
  exact (slow U).natCast_mem n

lemma Tiny.neg (hf : Tiny U f) : Tiny U (-f) := by
  rw [show -f = (-1 : SM) * f by ring]
  exact (Good.neg good1).tiny hf

lemma Tiny.sub (hf : Tiny U f) (hg : Tiny U g) : Tiny U (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end HalfWave

noncomputable section

namespace HalfWave

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/proofs/mo-489396.lean#L731-L766 (via LTS Wiki)
open Set Filter Topology
private lemma smoothTransition_deriv_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |iteratedDeriv k Real.smoothTransition u| ≤ B := by
  have hcont : Continuous (iteratedDeriv k Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv k
      (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1 + 1, by positivity, fun u => ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have h1 : |iteratedDeriv k Real.smoothTransition u| ≤ M := by
      simpa [Real.norm_eq_abs] using hM u hu
    linarith [le_max_left M 1]
  · cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      rw [abs_of_nonneg h0]
      linarith [le_max_right M 1]
    | succ k =>
      have hzero : iteratedDeriv (k + 1) Real.smoothTransition u = 0 := by
        rcases not_and_or.mp hu with hlt | hgt
        · have hlt' : u < 0 := not_le.mp hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (Iio_mem_nhds hlt') fun x hx =>
              Real.smoothTransition.zero_of_nonpos hx.le
          rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
          simp
        · have hgt' : 1 < u := not_le.mp hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
            Filter.mem_of_superset (Ioi_mem_nhds hgt') fun x hx =>
              Real.smoothTransition.one_of_one_le hx.le
          rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
          simp
      rw [hzero, abs_zero]
      positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/proofs/mo-344831.lean#L8-L11 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/statements/mo-344831.lean
private theorem tanhDer (z : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  rw [show Real.tanh = (fun v : ℝ => Real.sinh v / Real.cosh v) from funext Real.tanh_eq_sinh_div_cosh]
  apply ((Real.hasDerivAt_sinh z).fun_div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne').congr_deriv
  field_simp [ne_of_gt (Real.cosh_pos z)]

open OMA.S_mo_513356
open scoped ContDiff

variable {U : Region} {f g : SM}

lemma upto.neg {m : ℕ} (h : upto (Size U) m f) : upto (Size U) m (-f) := by
  rw [show -f = (-1 : SM) * f by ring]
  exact (Good.neg good1 m).mul h

lemma upto.sub {m : ℕ} (h : upto (Size U) m f) (l : upto (Size U) m g) :
    upto (Size U) m (f - g) := by
  rw [sub_eq_add_neg]
  exact upto.add Size.add h l.neg

lemma upto.sq {m : ℕ} (h : upto (Size U) m f) : upto (Size U) m (f ^ 2) := by
  rw [_root_.sq]
  exact h.mul h

def Reg (f : SM) : Prop := ∀ k p, ev k p f ≠ 0

def reci (f : SM) (h : Reg f) : SM :=
  ⟨fun k ↦ (f.val k)⁻¹, fun k ↦ (smooth f k).inv (h k)⟩

lemma mul_rec (h : Reg f) : f * reci f h = 1 := by
  apply same
  intro k p
  rw [map_mul, map_one]
  exact mul_inv_cancel₀ (h k p)

lemma d_rec (h : Reg f) (i : Fin 4) : d i (reci f h) = -(reci f h ^ 2) * d i f := by
  have e := congrArg (d i) (mul_rec h)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at e
  linear_combination reci f h * e - d i (reci f h) * mul_rec h

lemma Good.recInv (hf : Good U f) (h : Reg f) (hr : Size U (reci f h)) :
    Good U (reci f h) := by
  intro m
  induction m with
  | zero => exact hr
  | succ m ih =>
    refine ⟨hr, fun i ↦ ?_⟩
    rw [d_rec]
    exact ih.sq.neg.mul (hf.step i m)

lemma Good.invBound (hf : Good U f) (h : Reg f) {r : ℝ} (hr : 0 < r)
    (hb : ∀ k p, U k p → r ≤ ev k p f) : Good U (reci f h) := by
  apply hf.recInv
  apply sizeC r⁻¹
  intro k p u
  change |(ev k p f)⁻¹| ≤ r⁻¹
  rw [abs_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hr ((hb k p u).trans (le_abs_self _))

def cs := liftFn Real.cos Real.contDiff_cos
def sn := liftFn Real.sin Real.contDiff_sin

lemma d_cs (i : Fin 4) (f : SM) : d i (cs f) = -sn f * d i f :=
  d_chain i _ f _ Real.cos (fun _ _ ↦ rfl) fun _ _ ↦ Real.hasDerivAt_cos _

lemma d_sn (i : Fin 4) (f : SM) : d i (sn f) = cs f * d i f :=
  d_chain i _ f _ Real.sin (fun _ _ ↦ rfl) fun _ _ ↦ Real.hasDerivAt_sin _

lemma circle (f : SM) : cs f ^ 2 + sn f ^ 2 = 1 := by
  apply same
  intro k p
  rw [map_add, map_pow, map_pow, map_one]
  exact Real.cos_sq_add_sin_sq _

def Mild (U : Region) (f : SM) : Prop := ∀ i, Good U (d i f)

lemma Good.mild (hf : Good U f) : Mild U f := hf.step

lemma Mild.trig (h : Mild U f) : Good U (cs f) ∧ Good U (sn f) := by
  have h1 : Size U (cs f) := sizeC 1 fun _ _ _ ↦ Real.abs_cos_le_one _
  have h2 : Size U (sn f) := sizeC 1 fun _ _ _ ↦ Real.abs_sin_le_one _
  suffices ∀ m, upto (Size U) m (cs f) ∧ upto (Size U) m (sn f) from
    ⟨fun m ↦ (this m).1, fun m ↦ (this m).2⟩
  intro m
  induction m with
  | zero => exact ⟨h1, h2⟩
  | succ m ih =>
    refine ⟨⟨h1, fun i ↦ ?_⟩, ⟨h2, fun i ↦ ?_⟩⟩
    · rw [d_cs]
      exact ih.2.neg.mul (h i m)
    · rw [d_sn]
      exact ih.1.mul (h i m)

def th := liftFn Real.tanh (by
  rw [show Real.tanh = (fun v ↦ Real.sinh v / Real.cosh v) from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne')

lemma d_th (i : Fin 4) (f : SM) : d i (th f) = (1 - th f ^ 2) * d i f :=
  d_chain i _ f _ Real.tanh (fun _ _ ↦ rfl) fun k p ↦ by
    rw [map_sub, map_one, map_pow]
    exact tanhDer _

lemma Mild.th (h : Mild U f) : Good U (HalfWave.th f) := by
  have h1 : Size U (HalfWave.th f) := sizeC 1 fun _ _ _ ↦ (Real.abs_tanh_lt_one _).le
  intro m
  induction m with
  | zero => exact h1
  | succ m ih =>
    refine ⟨h1, fun i ↦ ?_⟩
    rw [d_th]
    exact ((good1 m).sub ih.sq).mul (h i m)

lemma Mild.expFast (h : Mild U f) (hs : Fast U (ex f)) : Tiny U (ex f) := by
  intro m
  induction m with
  | zero => exact hs
  | succ m ih =>
    refine ⟨hs, fun i ↦ ?_⟩
    rw [d_ex, mul_comm]
    exact upto.product Fast.add Size.fast (h i m) ih

def gate := liftFn Real.smoothTransition Real.smoothTransition.contDiff

lemma Good.gate (hf : Good U f) : Good U (HalfWave.gate f) := by
  let ψ (j : ℕ) := iteratedDeriv j Real.smoothTransition
  have hs (j : ℕ) : ContDiff ℝ ∞ (ψ j) := by
    induction j with
    | zero => simpa [ψ] using (Real.smoothTransition.contDiff (n := ⊤))
    | succ j ih =>
      unfold ψ
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  let v (j : ℕ) := liftFn (ψ j) (hs j) f
  have hv (j : ℕ) : Size U (v j) := by
    obtain ⟨B, _, h⟩ := smoothTransition_deriv_bound j
    exact sizeC B fun _ _ _ ↦ h _
  have hd (j : ℕ) (i : Fin 4) : d i (v j) = v (j+1) * d i f := by
    apply d_chain i _ f _ (ψ j) (fun _ _ ↦ rfl)
    intro k p
    change HasDerivAt _ (iteratedDeriv (j + 1) _ _) _
    rw [iteratedDeriv_succ]
    exact ((contDiff_infty_iff_deriv.mp (hs j)).1 _).hasDerivAt
  have hh (m j : ℕ) : upto (Size U) m (v j) := by
    induction m generalizing j with
    | zero => exact hv j
    | succ m ih =>
      refine ⟨hv j, fun i ↦ ?_⟩
      rw [hd]
      exact (ih (j+1)).mul (hf.step i m)
  have e : HalfWave.gate f = v 0 := by
    apply same
    intro k p
    change Real.smoothTransition (ev k p f) = iteratedDeriv 0 Real.smoothTransition (ev k p f)
    rw [iteratedDeriv_zero]
  rw [e]
  exact fun m ↦ hh m 0

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356 Filter
open scoped Topology

variable {U W : Region} {f g : SM} {k : ℕ} {p : E4}

def Near (k : ℕ) (p : E4) (f g : SM) : Prop := f.val k =ᶠ[𝓝 p] g.val k

lemma Near.step (i : Fin 4) (h : Near k p f g) : Near k p (d i f) (d i g) := by
  unfold Near at *
  filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
  change pderiv i (f.val k) q = pderiv i (g.val k) q
  rw [pderiv, pderiv, hq]

lemma Near.wave (h : Near k p f g) : Near k p (HalfWave.wave f) (HalfWave.wave g) :=
  EventuallyEq.sub (EventuallyEq.sub (EventuallyEq.sub ((h.step 0).step 0)
    ((h.step 1).step 1)) ((h.step 2).step 2)) ((h.step 3).step 3)

lemma Near.val (h : Near k p f g) : ev k p f = ev k p g := EventuallyEq.eq_of_nhds h

def Off (U : Region) (f : SM) : Prop := ∀ k p, ¬U k p → Near k p f 0

lemma off0 : Off U 0 := fun _ _ _ ↦ EventuallyEq.rfl

lemma Off.step (hf : Off U f) (i : Fin 4) : Off U (d i f) := by
  intro k p u
  simpa only [map_zero] using (hf k p u).step i

lemma Off.add (hf : Off U f) (hg : Off U g) : Off U (f + g) := by
  intro k p u
  change (f.val k + g.val k) =ᶠ[𝓝 p] (0 : E4 → ℝ)
  simpa using EventuallyEq.add (hf k p u) (hg k p u)

lemma Off.mul (hf : Off U f) (g : SM) : Off U (g * f) := by
  intro k p u
  have h : f.val k =ᶠ[𝓝 p] (0 : E4 → ℝ) := hf k p u
  change g.val k * f.val k =ᶠ[𝓝 p] (0 : E4 → ℝ)
  simpa using (EventuallyEq.rfl (f := g.val k)).mul h

def suppI (U : Region) : Ideal SM where
  carrier := {f | Off U f}
  zero_mem' := off0
  add_mem' := Off.add
  smul_mem' := fun a _ h ↦ h.mul a

lemma Off.neg (hf : Off U f) : Off U (-f) := (suppI U).neg_mem hf
lemma Off.sub (hf : Off U f) (hg : Off U g) : Off U (f - g) := (suppI U).sub_mem hf hg

lemma Tiny.extend (ht : Tiny U f) (hf : Off U f) : Tiny allP f := by
  have aux (v : SM) (h : Tiny U v) (o : Off U v) : Fast allP v := by
    intro n
    obtain ⟨C, hC, hb⟩ := h.fast n
    refine ⟨C, hC, fun k p _ ↦ ?_⟩
    by_cases hu : U k p
    · exact hb k p hu
    · rw [(o k p hu).val, map_zero, abs_zero, zero_mul]
      exact hC
  intro m
  induction m generalizing f with
  | zero => exact aux f ht hf
  | succ m ih => exact ⟨aux f ht hf, fun i ↦ ih (ht.step i) (hf.step i)⟩

lemma Good.restrict (hf : Good U f) (h : ∀ k p, W k p → U k p) : Good W f := by
  intro m
  refine (hf m).mono ?_
  rintro x ⟨a, C, hC, ha⟩
  exact ⟨a, C, hC, fun k p u ↦ ha k p (h k p u)⟩

lemma Good.on (hf : Good allP f) : Good U f := hf.restrict fun _ _ _ ↦ trivial

lemma Mild.on (hf : Mild allP f) : Mild U f := fun i ↦ (hf i).on

lemma Tiny.wave (hf : Tiny U f) : Tiny U (HalfWave.wave f) :=
  ((((hf.step 0).step 0).sub ((hf.step 1).step 1)).sub ((hf.step 2).step 2)).sub
    ((hf.step 3).step 3)

lemma Off.wave (hf : Off U f) : Off U (HalfWave.wave f) :=
  ((((hf.step 0).step 0).sub ((hf.step 1).step 1)).sub ((hf.step 2).step 2)).sub
    ((hf.step 3).step 3)

lemma Mild.wave (hf : Mild U f) : Good U (HalfWave.wave f) :=
  ((((hf 0).step 0).sub ((hf 1).step 1)).sub ((hf 2).step 2)).sub ((hf 3).step 3)

lemma Mild.cross (hf : Mild U f) (hg : Mild U g) : Good U (HalfWave.cross f g) :=
  ((((hf 0).mul (hg 0)).sub ((hf 1).mul (hg 1))).sub ((hf 2).mul (hg 2))).sub
    ((hf 3).mul (hg 3))

lemma Tiny.cross (hg : Tiny U g) (hf : Mild U f) : Tiny U (HalfWave.cross f g) :=
  ((((hf 0).tiny (hg.step 0)).sub ((hf 1).tiny (hg.step 1))).sub
    ((hf 2).tiny (hg.step 2))).sub ((hf 3).tiny (hg.step 3))

lemma Off.cross (hg : Off U g) (f : SM) : Off U (HalfWave.cross f g) :=
  ((((hg.step 0).mul _).sub ((hg.step 1).mul _)).sub ((hg.step 2).mul _)).sub
    ((hg.step 3).mul _)

lemma cross_comm (f g : SM) : cross f g = cross g f := by unfold cross; ring

lemma cross_sub (f g v : SM) : cross (f - g) v = cross f v - cross g v := by
  simp only [cross, map_sub]
  ring

lemma cross_mul (f g v : SM) : cross f (g * v) = g * cross f v + v * cross f g := by
  simp only [cross, Derivation.leibniz, smul_eq_mul]
  ring

def J (U : Region) : Ideal (slow U) where
  carrier := {x | Tiny U x.val}
  zero_mem' := tiny0
  add_mem' := Tiny.add
  smul_mem' a _ h := Good.tiny a.property h

def I (U : Region) : Ideal (slow U) := J U ⊓ Ideal.comap (slow U).val.toRingHom (suppI U)

def xa (f : ↥(slow U)) : ↥(slow U) →+ ↥(slow U) where
  toFun v := ⟨cross f.val v.val, (Good.mild f.property).cross (Good.mild v.property)⟩
  map_zero' := by
    apply Subtype.ext
    change cross f.val 0 = 0
    simp [cross]
  map_add' x y := by
    apply Subtype.ext
    change cross f.val (x.val + y.val) = cross f.val x.val + cross f.val y.val
    simp only [cross, map_add]
    ring

abbrev DR (R : Type) [CommRing R] := Derivation ℤ R R

def mkDR {R : Type} [CommRing R] (a : R →+ R) (h : a 1 = 0)
    (e : ∀ x y, a (x * y) = x * a y + y * a x) : DR R where
  toLinearMap := a.toIntLinearMap
  map_one_eq_zero' := h
  leibniz' := e

def X (f : ↥(slow U)) : DR ↥(slow U) :=
  mkDR (R := ↥(slow U)) (xa f) (by
    apply Subtype.ext
    change cross f.val 1 = 0
    simp [cross]) fun x y ↦ Subtype.ext (cross_mul f.val x.val y.val)

lemma X_val (f g : ↥(slow U)) : (X f g).val = cross f.val g.val := rfl

lemma scaleK (k : ℕ) : (k : ℝ) ≤ scale k := by
  unfold scale
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

lemma Tiny.tailBound (h : Tiny U (1 - f)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ p, U k p → 1 / 2 ≤ ev k p f := by
  obtain ⟨C, _, hC⟩ := h.fast 1
  obtain ⟨K, hK⟩ := exists_nat_gt (2*C)
  refine ⟨K, fun k hk p u ↦ ?_⟩
  have hH := (Nat.cast_le.mpr hk : (K : ℝ) ≤ k).trans ((scaleK k).trans (Hs k p))
  have hB := hC k p u
  rw [map_sub, map_one, pow_one] at hB
  by_contra! hn
  have h1 : 1/2 < |1 - ev k p f| := lt_of_lt_of_le (by linarith) (le_abs_self _)
  nlinarith [mul_lt_mul_of_pos_right h1 (Hp k p)]

def den (f : SM) := f ^ 2 + gate (2 - 4 * f)

lemma denBound (f : SM) (k : ℕ) (p : E4) : 1/16 ≤ ev k p (den f) := by
  unfold den
  rw [map_add, map_pow]
  change _ + Real.smoothTransition (ev k p (2 - 4 * f)) ≥ _
  rw [map_sub, map_mul, map_ofNat, map_ofNat]
  by_cases h : ev k p f ≤ 1/4
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4 * ev k p f)]
    nlinarith [sq_nonneg (ev k p f)]
  · nlinarith [Real.smoothTransition.nonneg (2 - 4 * ev k p f)]

def damp (f : SM) := f * reci (den f) fun k p ↦
  (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/16) (denBound f k p)).ne'

lemma Good.damp (h : Good U f) : Good U (HalfWave.damp f) :=
  h.mul (((h.pow 2).add (((goodOfNat 2).sub ((goodOfNat 4).mul h)).gate)).invBound _
    (by norm_num : (0 : ℝ) < 1/16) fun k p _ ↦ denBound f k p)

lemma cancel_damp (hf : 1/2 ≤ ev k p f) : ev k p (f * damp f) = 1 := by
  unfold damp
  rw [map_mul, map_mul]
  change ev k p f * (ev k p f * (ev k p (den f))⁻¹) = 1
  unfold den
  rw [map_add, map_pow]
  change _ * (_ * (_ + Real.smoothTransition (ev k p (2 - 4 * f)))⁻¹) = 1
  rw [map_sub, map_mul, map_ofNat, map_ofNat, Real.smoothTransition.zero_of_nonpos
    (by linarith : 2 - 4 * ev k p f ≤ 0), add_zero, ← mul_assoc, ← sq]
  exact mul_inv_cancel₀ (pow_ne_zero 2 (by linarith))

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356

variable {U : Region} {f g : SM}

set_option maxHeartbeats 800000 in
lemma solveCoeff (g₀ g : ↥(slow U)) (r : SM)
    (h : jetIdeal (R := ↥(slow U)) (X g₀) g₀ = ⊤) (hg : Tiny U (g₀.val - g.val))
    (hr : Tiny U r) (ho : Off U r) :
    ∃ b ψ : SM, Tiny U b ∧ Off U b ∧ Tiny U ψ ∧ Off U ψ ∧
    ∃ K : ℕ, ∀ k ≥ K, ∀ p, U k p → ev k p (r + cross g.val ψ) = ev k p (b * g.val) := by
  have he (x : ↥(slow U)) : X g₀ x - X g x ∈ J U := by
    change Tiny U (cross g₀.val x.val - cross g.val x.val)
    rw [← cross_sub, cross_comm]
    exact hg.cross (Good.mild x.property)
  have hj (x : ↥(slow U)) (hx : x ∈ J U) : X g₀ x ∈ J U :=
    Tiny.cross hx (Good.mild g₀.property)
  obtain ⟨t, ht, h1⟩ := perturbed (R := ↥(slow U)) (X g) (X g₀) (J U) g g₀ he hj hg h
  obtain ⟨K, hK⟩ := Tiny.tailBound (f := t.val) (U := U) h1
  have hi (x : ↥(slow U)) (hx : x ∈ I U) : X g x ∈ I U :=
    ⟨Tiny.cross hx.1 (Good.mild g.property), Off.cross hx.2 g.val⟩
  have hd : Good U (damp t.val) := Good.damp t.property
  let s : ↥(slow U) := ⟨damp t.val * r, hd.mul hr.good⟩
  have hs : s ∈ I U := ⟨hd.tiny hr, ho.mul _⟩
  obtain ⟨b, hb, ψ, hψ, hE⟩ := jetCoeff (R := ↥(slow U)) (X g) (I U) hi g t ht s hs
  refine ⟨b.val, ψ.val, hb.1, hb.2, hψ.1, hψ.2, K, fun k hk p u ↦ ?_⟩
  have e : t.val * (damp t.val * r) + cross g.val ψ.val = b.val * g.val :=
    congrArg Subtype.val hE
  rw [← e, ← mul_assoc, map_add, map_add, map_mul, cancel_damp (hK k hk p u), one_mul]

def rc (r : ℝ) := num fun _ ↦ r

lemma ev_rc (r : ℝ) (k : ℕ) (p : E4) : ev k p (rc r) = r := rfl
lemma d_rc (i : Fin 4) (r : ℝ) : d i (rc r) = 0 := d_num _ _
lemma goodRC (r : ℝ) : Good U (rc r) := goodR _
lemma twice : 2 * rc (1/2) = 1 := by
  apply same
  intro k p
  rw [map_mul, map_ofNat, ev_rc, map_one]
  norm_num

def res (a g : SM) := wave g + 2 * cross a g + (wave a + cross a a) * g

lemma res_mul (a g : SM) : wave (ex a * g) = ex a * res a g := by
  rw [wave_mul, wave_ex]
  unfold res
  have h : cross (ex a) g = ex a * cross a g := by
    simp only [cross, d_ex]
    ring
  rw [h]
  ring

lemma res_sub (a f g : SM) : res a (f - g) = res a f - res a g := by
  unfold res wave cross
  simp only [map_sub]
  ring

lemma tiny_res (ha : Mild U f) (hg : Tiny U g) : Tiny U (res f g) :=
  (hg.wave.add ((goodOfNat 2).tiny (hg.cross ha))).add
    ((ha.wave.add (ha.cross ha)).tiny hg)

lemma ex_ne (a : SM) (k : ℕ) (p : E4) : ev k p (ex a) ≠ 0 := Real.exp_ne_zero _

lemma res_zero (a f : SM) (h : wave (ex a * f) = 0) : res a f = 0 := by
  rw [res_mul] at h
  apply same
  intro k p
  have e := congrArg (ev k p) h
  rw [map_mul, map_zero] at e
  rw [map_zero]
  exact (mul_eq_zero.mp e).resolve_left (ex_ne a k p)

def pot (a b φ : SM) := -b - 2 * cross a φ - wave φ - cross φ φ

lemma repair_id (a g b ψ : SM) (φ : SM) (hφ : φ = rc (1/2) * ψ) :
    wave (ex φ * (ex a * g)) + pot a b φ * (ex φ * (ex a * g)) =
      ex φ * ex a * (res a g + cross g ψ - b * g) := by
  have h : 2 * cross φ g = cross g ψ := by
    rw [hφ, cross_comm g ψ]
    simp only [cross, Derivation.leibniz, smul_eq_mul, d_rc, mul_zero, add_zero]
    linear_combination (d 0 ψ * d 0 g - d 1 ψ * d 1 g - d 2 ψ * d 2 g -
      d 3 ψ * d 3 g) * twice
  have h' (v : SM) : cross (ex v) g = ex v * cross v g := by
    simp only [cross, d_ex]
    ring
  have he : cross (ex φ) (ex a) = ex φ * ex a * cross a φ := by
    simp only [cross, d_ex]
    ring
  rw [wave_mul, res_mul, wave_ex, cross_mul, h', he, ← h]
  unfold pot
  ring

def Fixed (U : Region) (F : SM) : Prop :=
  ∃ φ V : SM, Tiny allP φ ∧ Tiny allP V ∧ Off U φ ∧ Off U V ∧
    ∃ K : ℕ, ∀ k ≥ K, ∀ p, U k p →
      ev k p (wave (ex φ * F) + V * (ex φ * F)) = 0

lemma repair (a g₀ g : SM) (ha : Mild U a) (h₀ : Good U g₀)
    (h : jetIdeal (R := ↥(slow U)) (X (U := U) ⟨g₀,h₀⟩) ⟨g₀,h₀⟩ = ⊤)
    (hg : Tiny U (g₀ - g)) (he : wave (ex a * g₀) = 0)
    (ho : Off U (res a g)) : Fixed U (ex a * g) := by
  have h1 : Good U g := by simpa only [sub_sub_cancel] using h₀.sub hg.good
  have hr : Tiny U (res a g) := by
    have e := tiny_res ha hg
    rw [res_sub, res_zero a g₀ he, zero_sub] at e
    simpa only [neg_neg] using e.neg
  obtain ⟨b, ψ, hb, hob, hψ, hoψ, K, hK⟩ := solveCoeff (U := U) ⟨g₀,h₀⟩ ⟨g,h1⟩
    (res a g) h hg hr ho
  let φ := rc (1/2) * ψ
  have hφ : Tiny U φ := (goodRC _).tiny hψ
  have oφ : Off U φ := hoψ.mul _
  have hV : Tiny U (pot a b φ) :=
    ((hb.neg.sub ((goodOfNat 2).tiny (hφ.cross ha))).sub hφ.wave).sub
      (hφ.cross hφ.good.mild)
  have oV : Off U (pot a b φ) :=
    ((hob.neg.sub ((oφ.cross a).mul _)).sub oφ.wave).sub (oφ.cross φ)
  refine ⟨φ, pot a b φ, hφ.extend oφ, hV.extend oV, oφ, oV, K, fun k hk p hp ↦ ?_⟩
  have e : ev k p (res a g + cross g ψ) = ev k p (b * g) := hK k hk p hp
  rw [repair_id a g b ψ φ rfl, map_mul, map_sub, e, sub_self, mul_zero]

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356
open scoped ContDiff

def co (j : Fin 4) : SM := ⟨fun _ p ↦ p j, fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff⟩

def M : SM := co 0 + co 2
def L : SM := co 0 - co 2
def x : SM := co 1
def z : SM := co 3

lemma ev_M (k : ℕ) (p : E4) : ev k p M = p 0 + p 2 := rfl
lemma ev_x (k : ℕ) (p : E4) : ev k p x = p 1 := rfl

lemma d_co (i j : Fin 4) : d i (co j) = if j = i then 1 else 0 := by
  apply same
  intro k p
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) p (EuclideanSpace.single i 1) = _
  rw [ContinuousLinearMap.fderiv]
  change EuclideanSpace.single i (1 : ℝ) j = _
  rw [PiLp.single_apply]
  split <;> simp

lemma comm_d (i j : Fin 4) (f : SM) : d i (d j f) = d j (d i f) := by
  apply same
  intro k p
  have h : DifferentiableAt ℝ (fderiv ℝ (f.val k)) p :=
    ((smooth f k).fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  have e (b : E4) : fderiv ℝ (fun y ↦ fderiv ℝ (f.val k) y b) p =
      (fderiv ℝ (fderiv ℝ (f.val k)) p).flip b := by
    rw [fderiv_clm_apply h (differentiableAt_const b)]
    simp
  change pderiv i (pderiv j (f.val k)) p = pderiv j (pderiv i (f.val k)) p
  unfold pderiv
  rw [e, e]
  exact (smooth f k).contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) _ _

lemma waveAlt (f : SM) : wave f =
    d 0 (d 0 f - d 2 f) + d 2 (d 0 f - d 2 f) - d 1 (d 1 f) - d 3 (d 3 f) := by
  rw [map_sub, map_sub, comm_d 2 0]
  unfold wave
  ring

lemma mildCo {U : Region} (j : Fin 4) : Mild U (co j) := by
  intro i
  rw [d_co]
  split
  · exact good1
  · exact tiny0.good

lemma goodM {U : Region} : Good U M := by
  refine mkGood ⟨1, 1, by norm_num, fun k p _ ↦ ?_⟩ fun i ↦ ?_
  · rw [ev_M, one_mul, pow_one]
    unfold H
    linarith [scale_one k, abs_nonneg (p 1)]
  · rw [M, map_add]
    exact (mildCo 0 i).add (mildCo 2 i)

lemma goodX {U : Region} : Good U x := by
  refine mkGood ⟨1, 1, by norm_num, fun k p _ ↦ ?_⟩ (mildCo 1)
  rw [ev_x, one_mul, pow_one]
  unfold H
  linarith [scale_one k, abs_nonneg (p 0 + p 2)]

def lg (f : SM) (h : Reg f) : SM :=
  ⟨fun k p ↦ Real.log (f.val k p), fun k ↦ (smooth f k).log (h k)⟩

lemma d_lg (f : SM) (h : Reg f) (i : Fin 4) :
    d i (lg f h) = reci f h * d i f :=
  d_chain i _ _ _ Real.log (fun _ _ ↦ rfl) fun k p ↦ Real.hasDerivAt_log (h k p)

def atn := liftFn Real.arctan Real.contDiff_arctan

lemma regSq (f : SM) : Reg (1 + f ^ 2) := by
  intro k p
  rw [map_add, map_one, map_pow]
  positivity

lemma d_atn (f : SM) (i : Fin 4) :
    d i (atn f) = reci (1 + f ^ 2) (regSq f) * d i f := by
  apply d_chain i _ _ _ Real.arctan (fun _ _ ↦ rfl)
  intro k p
  change HasDerivAt _ (ev k p (1 + f ^ 2))⁻¹ _
  rw [map_add, map_one, map_pow, ← one_div]
  exact Real.hasDerivAt_arctan _

def lc := liftFn (fun y ↦ Real.log (Real.cosh y))
  (Real.contDiff_cosh.log fun y ↦ (Real.cosh_pos y).ne')

lemma d_lc (f : SM) (i : Fin 4) : d i (lc f) = th f * d i f := by
  apply d_chain i _ _ _ (Real.log ∘ Real.cosh) (fun _ _ ↦ rfl)
  intro k p
  change HasDerivAt _ (Real.tanh (ev k p f)) _
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]
  exact (Real.hasDerivAt_log (Real.cosh_pos _).ne').comp _ (Real.hasDerivAt_cosh _)

lemma dsq (f : SM) (i : Fin 4) : d i (f ^ 2) = 2 * f * d i f := by
  rw [sq, Derivation.leibniz, smul_eq_mul, ← two_mul, mul_assoc]

structure Level where
  n : ℕ → ℝ
  lo : ∀ k, scale k ≤ n k
  hi : ∀ k, n k ≤ 2 * scale k

def low : Level := ⟨scale, fun _ ↦ le_rfl, fun k ↦ by linarith [scale_one k]⟩
def high : Level :=
  ⟨fun k ↦ 2 * scale k, fun k ↦ by linarith [scale_one k], fun _ ↦ le_rfl⟩

namespace Level

variable (v : Level) {U : Region}

lemma one (k : ℕ) : 1 ≤ v.n k := (scale_one k).trans (v.lo k)
lemma pos (k : ℕ) : 0 < v.n k := zero_lt_one.trans_le (v.one k)

def np (j : ℕ) := num fun k ↦ v.n k ^ j
def ni (j : ℕ) := num fun k ↦ (v.n k ^ j)⁻¹

lemma ev_np (j k : ℕ) (p : E4) : ev k p (v.np j) = v.n k ^ j := rfl
lemma ev_ni (j k : ℕ) (p : E4) : ev k p (v.ni j) = (v.n k ^ j)⁻¹ := rfl

lemma d_np (j : ℕ) (i : Fin 4) : d i (v.np j) = 0 := d_num _ _
lemma d_ni (j : ℕ) (i : Fin 4) : d i (v.ni j) = 0 := d_num _ _

lemma gnp (j : ℕ) : Good U (v.np j) := by
  apply goodNum
  refine ⟨j, 2 ^ j, by positivity, fun k p _ ↦ ?_⟩
  change |v.n k ^ j| ≤ _
  rw [abs_of_pos (pow_pos (v.pos k) j), ← mul_pow]
  exact pow_le_pow_left₀ (v.pos k).le ((v.hi k).trans
    (mul_le_mul_of_nonneg_left (Hs k p) (by norm_num))) j

lemma gni (j : ℕ) : Good U (v.ni j) := by
  apply goodNum
  apply sizeC 1
  intro k p _
  change |(v.n k ^ j)⁻¹| ≤ 1
  rw [abs_inv, abs_of_pos (pow_pos (v.pos k) j)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (v.one k))

def B := v.ni 2
def s := v.np 2
def N := v.np 6
def lmd := v.np 8
def q := 2 * v.np 10
def a := v.ni 4
def om := (v.q ^ 2 - 1) * rc (1/4) * v.ni 8
def T := v.B * M
def m := reci (1 + v.T ^ 2) (regSq _)
def ξ := x - v.ni 1
def e := 2 * v.N * v.ξ * v.m
def θ := v.lmd * L + v.om * M + rc (1/2) * atn v.T - v.N * v.ξ ^ 2 * v.T * v.m
def η := v.q * z
def A := z - rc (1/1000) * v.np 4 - rc (1/4) * lg (1 + v.T ^ 2) (regSq _) -
  v.N * v.ξ ^ 2 * v.m + lc (v.s * M)
def C := cs v.θ
def S := sn v.θ
def c := cs v.η
def l := sn v.η
def u := th (v.s * M)
def h := v.S * v.c + v.C * v.u * v.l
def r := v.C * v.l + v.S * v.u * v.c
def g := v.C * v.c - v.S * v.u * v.l
def F := ex v.A * v.g

lemma mb : (1 + v.T ^ 2) * v.m = 1 := mul_rec _
lemma lbs : v.lmd * v.B = v.N := by
  apply same
  intro k p
  unfold lmd B N
  rw [map_mul, ev_np, ev_ni, ev_np]
  have := v.pos k
  field_simp

lemma qs : 2 * v.lmd * v.s = v.q := by
  apply same
  intro k p
  unfold lmd q s
  simp only [map_mul, map_ofNat, ev_np]
  ring

lemma qa : v.q * v.a = 2 * v.N := by
  apply same
  intro k p
  unfold q a N
  simp only [map_mul, map_ofNat, ev_np, ev_ni]
  have := v.pos k
  field_simp

lemma lw : 4 * v.lmd * v.om = v.q ^ 2 - 1 := by
  apply same
  intro k p
  unfold om lmd
  simp only [map_mul, map_ofNat, ev_np, ev_ni, ev_rc]
  have := v.pos k
  field_simp

end Level
end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356
namespace Level

variable (v : Level) {U : Region}

def w := v.om + rc (1/2) * v.B * v.m - v.N * v.ξ ^ 2 * v.B * v.m * (1 - 2 * v.T ^ 2 * v.m)
def μ := v.s * v.u - rc (1/2) * v.B * v.T * v.m +
  2 * v.N * v.ξ ^ 2 * v.B * v.T * v.m ^ 2
def P := 4 * v.lmd * v.w - v.e ^ 2 * v.T ^ 2

lemma d_two (i : Fin 4) : d i 2 = 0 := by
  rw [show (2 : SM) = 1 + 1 by ring, map_add, Derivation.map_one_eq_zero, zero_add]

lemma dq (i : Fin 4) : d i v.q = 0 := by
  unfold q
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d_np, d_two]
  simp

lemma dom (i : Fin 4) : d i v.om = 0 := by
  simp only [om, Derivation.leibniz, smul_eq_mul, d_rc, d_ni, map_sub, dsq, dq,
    Derivation.map_one_eq_zero, mul_zero, sub_zero, add_zero]

lemma dT (i : Fin 4) : d i v.T = v.B * d i M := by
  rw [T, Derivation.leibniz, smul_eq_mul, smul_eq_mul, B, d_ni, mul_zero, add_zero]

lemma dm (i : Fin 4) : d i v.m = -2 * v.T * v.m ^ 2 * v.B * d i M := by
  unfold m
  rw [d_rec, map_add, dsq, dT, Derivation.map_one_eq_zero]
  ring

lemma dξ (i : Fin 4) : d i v.ξ = d i x := by rw [ξ, map_sub, d_ni, sub_zero]

lemma de (i : Fin 4) : d i v.e =
    2 * v.N * v.m * d i x - 2 * v.e * v.B * v.T * v.m * d i M := by
  unfold e N
  simp only [Derivation.leibniz, smul_eq_mul, d_np, dξ, dm, d_two]
  ring

lemma dθ (i : Fin 4) : d i v.θ =
    v.lmd * d i L + v.w * d i M - v.e * v.T * d i x := by
  unfold θ w e N lmd
  simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, d_np, dom, d_rc, d_atn,
    dT, dm, dsq, dξ]
  unfold m
  ring

lemma dη (i : Fin 4) : d i v.η = v.q * d i z := by
  rw [η, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dq, mul_zero, add_zero]

lemma du (i : Fin 4) : d i v.u = (1 - v.u ^ 2) * v.s * d i M := by
  unfold u s
  rw [d_th, Derivation.leibniz, smul_eq_mul, smul_eq_mul, d_np]
  ring

lemma dA (i : Fin 4) : d i v.A = d i z - v.e * d i x + v.μ * d i M := by
  have hh : 2 * rc (1/4) = rc (1/2) := by
    apply same
    intro k p
    rw [map_mul, map_ofNat, ev_rc, ev_rc]
    norm_num
  unfold A μ e u s N
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, d_rc, d_np, d_lg, d_lc,
    dsq, dT, dξ, dm, Derivation.map_one_eq_zero]
  rw [← hh]
  unfold m
  ring

lemma p_eq : v.P = v.q ^ 2 - 1 + 2 * v.N * v.m - v.e ^ 2 := by
  unfold P w e
  linear_combination v.lw + 2*v.B*v.lmd*v.m * twice +
    (2*v.m - 4*v.N*v.ξ^2*v.m*(1-2*v.T^2*v.m)) * v.lbs +
    (4*v.N^2*v.ξ^2*v.m) * v.mb

lemma mu_eq : 4 * v.lmd * v.μ =
    2 * v.q * v.u - 2 * v.N * v.m * v.T + 2 * v.e ^ 2 * v.T := by
  unfold μ e
  linear_combination 2*v.u * v.qs - 2*v.lmd*v.B*v.T*v.m * twice +
    (-2*v.m*v.T + 8*v.N*v.ξ^2*v.T*v.m^2) * v.lbs

lemma dg (i : Fin 4) : d i v.g =
    - v.h * d i v.θ - v.r * d i v.η - v.S * v.l * d i v.u := by
  unfold g h r C c S l
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, d_cs, d_sn]
  ring

lemma dh (i : Fin 4) : d i v.h =
    v.g * d i v.θ + (-v.S * v.l + v.C * v.u * v.c) * d i v.η + v.C * v.l * d i v.u := by
  unfold g h C c S l
  simp only [map_add, Derivation.leibniz, smul_eq_mul, d_cs, d_sn]
  ring

lemma dr (i : Fin 4) : d i v.r =
    v.g * d i v.η + (-v.S * v.l + v.C * v.u * v.c) * d i v.θ + v.S * v.c * d i v.u := by
  unfold g r C c S l
  simp only [map_add, Derivation.leibniz, smul_eq_mul, d_cs, d_sn]
  ring

lemma gT : Good U v.T := (v.gni 2).mul goodM
lemma gm : Good U v.m := by
  refine (good1.add (v.gT.pow 2)).invBound _ zero_lt_one ?_
  intro k p _
  rw [map_add, map_one, map_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma gξ : Good U v.ξ := goodX.sub (v.gni 1)
lemma ge : Good U v.e := (((goodOfNat 2).mul (v.gnp 6)).mul v.gξ).mul v.gm
lemma gq : Good U v.q := (goodOfNat 2).mul (v.gnp 10)
lemma gom : Good U v.om := (((v.gq.pow 2).sub good1).mul (goodRC _)).mul (v.gni 8)
lemma gu : Good U v.u := ((v.gnp 2).mul goodM).mild.th
lemma gw : Good U v.w :=
  (v.gom.add (((goodRC _).mul (v.gni 2)).mul v.gm)).sub
    (((((v.gnp 6).mul (v.gξ.pow 2)).mul (v.gni 2)).mul v.gm).mul
      (good1.sub (((goodOfNat 2).mul (v.gT.pow 2)).mul v.gm)))

lemma gμ : Good U v.μ :=
  (((v.gnp 2).mul v.gu).sub ((((goodRC _).mul (v.gni 2)).mul v.gT).mul v.gm)).add
    ((((((goodOfNat 2).mul (v.gnp 6)).mul (v.gξ.pow 2)).mul (v.gni 2)).mul v.gT).mul
      (v.gm.pow 2))

lemma mθ : Mild U v.θ := by
  intro i
  rw [dθ, L, map_sub]
  exact (((v.gnp 8).mul ((mildCo 0 i).sub (mildCo 2 i))).add (v.gw.mul (goodM.step i))).sub
    ((v.ge.mul v.gT).mul (goodX.step i))

lemma mη : Mild U v.η := by
  intro i
  rw [dη]
  exact v.gq.mul (mildCo 3 i)

lemma mA : Mild U v.A := by
  intro i
  rw [dA]
  exact ((mildCo 3 i).sub (v.ge.mul (goodX.step i))).add (v.gμ.mul (goodM.step i))

lemma gg : Good U v.g := (v.mθ.trig.1.mul v.mη.trig.1).sub
  ((v.mθ.trig.2.mul v.gu).mul v.mη.trig.2)

end Level
end HalfWave

noncomputable section

namespace HalfWave

lemma coords : d 0 M = 1 ∧
    d 1 M = 0 ∧
    d 2 M = 1 ∧
    d 3 M = 0 ∧
    d 0 L = 1 ∧
    d 1 L = 0 ∧
    d 2 L = -1 ∧
    d 3 L = 0 ∧
    d 0 x = 0 ∧
    d 1 x = 1 ∧
    d 2 x = 0 ∧
    d 3 x = 0 ∧
    d 0 z = 0 ∧
    d 1 z = 0 ∧
    d 2 z = 0 ∧
    d 3 z = 1 := by
  simp +decide [M, L, x, z, d_co]

namespace Level

variable (v : Level)

lemma gl : d 0 v.g - d 2 v.g = -2 * v.lmd * v.h := by
  simp only [dg, dθ, dη, du, coords]
  ring

lemma hm : d 0 v.h + d 2 v.h =
    2 * (v.g * v.w + v.C * v.l * (1 - v.u ^ 2) * v.s) := by
  simp only [dh, dθ, dη, du, coords]
  ring

lemma gx : d 1 v.g = v.e * v.T * v.h := by
  simp only [dg, dθ, dη, du, coords]
  ring

lemma gz : d 3 v.g = -v.q * v.r := by
  simp only [dg, dθ, dη, du, coords]
  ring

lemma gxx : d 1 (d 1 v.g) = 2 * v.N * v.m * v.T * v.h - v.e ^ 2 * v.T ^ 2 * v.g := by
  rw [gx]
  simp only [Derivation.leibniz, smul_eq_mul, de, dT, dh, dθ, dη, du, coords]
  ring

lemma gzz : d 3 (d 3 v.g) = -(v.q ^ 2 * v.g) := by
  rw [gz]
  simp only [Derivation.leibniz, smul_eq_mul, dr, dθ, dη, du, map_neg, dq, coords]
  ring

lemma wave_g : wave v.g =
    (-v.P + v.q ^ 2) * v.g - 2 * v.q * v.C * v.l * (1 - v.u ^ 2)
      - 2 * v.N * v.m * v.T * v.h := by
  rw [waveAlt, gl, gxx, gzz]
  simp only [Derivation.leibniz, smul_eq_mul, d_two, map_neg, lmd, d_np]
  unfold P lmd
  have hh := v.hm
  have hq := v.qs
  unfold lmd at hq
  linear_combination -2 * v.np 8 * hh - 2 * v.C * v.l * (1 - v.u ^ 2) * hq

lemma wave_A : wave v.A = 2 * v.N * v.m := by
  have ha : d 0 v.A - d 2 v.A = 0 := by simp only [dA, coords]; ring
  have hx : d 1 v.A = -v.e := by simp only [dA, coords]; ring
  have hz : d 3 v.A = 1 := by simp only [dA, coords]; ring
  rw [waveAlt, ha, hx, hz, map_neg, de]
  simp only [coords, Derivation.map_one_eq_zero, map_zero]
  ring

lemma norm_A : cross v.A v.A = -v.e ^ 2 - 1 := by
  simp only [cross, dA, coords]
  ring

lemma pairing (f : SM) : cross v.g f =
    -v.lmd * v.h * (d 0 f + d 2 f) -
    (v.w * v.h + v.S * v.l * (1 - v.u ^ 2) * v.s) * (d 0 f - d 2 f)
    - v.e * v.T * v.h * d 1 f + v.q * v.r * d 3 f := by
  unfold cross
  rw [gx, gz, dg, dg]
  simp only [dθ, dη, du, coords]
  ring

lemma ag : 2 * cross v.A v.g = -4 * v.lmd * v.h * v.μ +
    2 * v.e ^ 2 * v.T * v.h + 2 * v.q * v.r := by
  rw [cross_comm, pairing]
  simp only [dA, coords]
  ring

lemma free : wave v.F = 0 := by
  rw [F, res_mul]
  suffices res v.A v.g = 0 by rw [this, mul_zero]
  rw [res, wave_g, ag, wave_A, norm_A, p_eq]
  have hr : v.r - v.u * v.h = v.C * v.l * (1 - v.u ^ 2) := by unfold r h; ring
  linear_combination -v.h * v.mu_eq + 2 * v.q * hr

lemma ct : cross v.g v.T = -v.q * v.h * v.a := by
  rw [pairing]
  simp only [dT, coords]
  linear_combination -2*v.h*v.lbs + v.h*v.qa

lemma ce : cross v.g v.e = v.q * v.h * (v.a * v.T * v.m * v.e) := by
  rw [pairing]
  simp only [de, coords]
  linear_combination 4*v.e*v.h*v.T*v.m*v.lbs - v.h*v.e*v.T*v.m*v.qa

lemma cc : cross v.g v.C =
    v.S * (v.P * v.h + v.q * (1 - v.u ^ 2) * v.S * v.l) := by
  rw [pairing]
  unfold C P
  simp only [d_cs, dθ, coords]
  change -v.lmd * v.h * (-v.S * _ + -v.S * _) - _ * (-v.S * _ - -v.S * _) -
    _ * (-v.S * _) + _ * (-v.S * _) = _
  linear_combination v.S ^ 2 * v.l * (1 - v.u ^ 2) * v.qs

lemma cyc : cross v.g v.c = -(v.q ^ 2 * v.r) * v.l := by
  rw [pairing]
  unfold c l
  simp only [d_cs, dη, coords]
  ring

lemma cyl : cross v.g v.l = v.q ^ 2 * v.r * v.c := by
  rw [pairing]
  unfold c l
  simp only [d_sn, dη, coords]
  ring

lemma cu : cross v.g v.u = -v.q * v.h * (1 - v.u ^ 2) := by
  rw [pairing]
  simp only [du, coords]
  linear_combination -v.h * (1 - v.u ^ 2) * v.qs

lemma cg : cross v.g v.g =
    v.P * v.h ^ 2 + 2 * v.q * (1 - v.u ^ 2) * v.h * v.S * v.l - v.q ^ 2 * v.r ^ 2 := by
  rw [pairing, gx, gz, gl]
  have h : d 0 v.g + d 2 v.g =
      -2 * (v.w * v.h + v.S * v.l * (1 - v.u ^ 2) * v.s) := by
    simp only [dg, dθ, dη, du, coords]
    ring
  rw [h]
  unfold P
  linear_combination 2 * (1 - v.u ^ 2) * v.h * v.S * v.l * v.qs

end Level
end HalfWave

noncomputable section

namespace HalfWave

namespace Level

variable (v : Level) {U : Region}

lemma cnum (j : ℕ → ℝ) : cross v.g (num j) = 0 := by simp [cross, d_num]
lemma cq : cross v.g v.q = 0 := by simp [cross, dq]

lemma qa_unit : IsUnit (⟨v.a, v.gni 4⟩ : ↥(slow U)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨v.np 4, v.gnp 4⟩, ?_⟩
  apply Subtype.ext
  change v.ni 4 * v.np 4 = 1
  apply same
  intro k p
  rw [map_mul, map_one, ev_np, ev_ni, inv_mul_cancel₀ (pow_ne_zero 4 (v.pos k).ne')]

lemma unit_bound (f : ↥(slow U)) (h : ∀ k p, 1 ≤ ev k p f.val) : IsUnit f := by
  have he : Reg f.val := fun k p ↦ (zero_lt_one.trans_le (h k p)).ne'
  apply isUnit_iff_exists_inv.mpr
  exact ⟨⟨reci f.val he, Good.invBound f.property he zero_lt_one fun k p _ ↦ h k p⟩,
    Subtype.ext (mul_rec he)⟩

lemma q_one (k : ℕ) (p : OMA.S_mo_513356.E4) : 1 ≤ ev k p v.q := by
  rw [q, map_mul, map_ofNat, ev_np]
  linarith [one_le_pow₀ (v.one k) (n := 10)]

lemma q_unit : IsUnit (⟨v.q, v.gq⟩ : ↥(slow U)) := unit_bound _ v.q_one

lemma q1_unit : IsUnit ((⟨v.q, v.gq⟩ : ↥(slow U)) ^ 4 + 4) := by
  apply unit_bound
  intro k p
  change 1 ≤ ev k p (v.q ^ 4 + 4)
  rw [map_add, map_pow, map_ofNat]
  linarith [one_le_pow₀ (v.q_one k p) (n := 4)]

lemma q2_unit : IsUnit ((⟨v.q, v.gq⟩ : ↥(slow U)) ^ 2 + 1) := by
  apply unit_bound
  intro k p
  change 1 ≤ ev k p (v.q ^ 2 + 1)
  rw [map_add, map_pow, map_one]
  linarith [sq_nonneg (ev k p v.q)]

lemma q3_unit : IsUnit ((⟨v.q, v.gq⟩ : ↥(slow U)) ^ 4 + 3) := by
  apply unit_bound
  intro k p
  change 1 ≤ ev k p (v.q ^ 4 + 3)
  rw [map_add, map_pow, map_ofNat]
  linarith [one_le_pow₀ (v.q_one k p) (n := 4)]

lemma gp : Good U v.P := by
  rw [p_eq]
  exact (((v.gq.pow 2).sub good1).add (((goodOfNat 2).mul (v.gnp 6)).mul v.gm)).sub
    (v.ge.pow 2)

lemma gh : Good U v.h := (v.mθ.trig.2.mul v.mη.trig.1).add
  ((v.mθ.trig.1.mul v.gu).mul v.mη.trig.2)
lemma gr : Good U v.r := (v.mθ.trig.1.mul v.mη.trig.2).add
  ((v.mθ.trig.2.mul v.gu).mul v.mη.trig.1)

set_option maxHeartbeats 1200000 in
lemma top (U : Region) :
    jetIdeal (R := ↥(slow U)) (X (U := U) ⟨v.g,v.gg⟩) ⟨v.g,v.gg⟩ = ⊤ := by
  refine modeTop (R := ↥(slow U)) (X ⟨v.g,v.gg⟩)
    ⟨v.q,v.gq⟩ ⟨v.N,v.gnp 6⟩ ⟨v.T,v.gT⟩ ⟨v.m,v.gm⟩ ⟨v.e,v.ge⟩ ⟨v.a,v.gni 4⟩
    ⟨v.P,v.gp⟩ ⟨v.C,v.mθ.trig.1⟩ ⟨v.S,v.mθ.trig.2⟩ ⟨v.c,v.mη.trig.1⟩
    ⟨v.l,v.mη.trig.2⟩ ⟨v.u,v.gu⟩ ⟨v.h,v.gh⟩ ⟨v.r,v.gr⟩ ⟨v.g,v.gg⟩
    v.q_unit v.q1_unit v.q2_unit v.q3_unit v.qa_unit ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
  · exact Subtype.ext v.cq
  · exact Subtype.ext (v.cnum fun k ↦ v.n k ^ 6)
  · exact Subtype.ext (v.cnum fun k ↦ (v.n k ^ 4)⁻¹)
  · exact Subtype.ext v.mb
  · exact Subtype.ext v.p_eq
  · exact Subtype.ext (circle v.θ)
  · exact Subtype.ext (circle v.η)
  · exact Subtype.ext v.ct
  · exact Subtype.ext v.ce
  · exact Subtype.ext v.cc
  · exact Subtype.ext v.cyc
  · exact Subtype.ext v.cyl
  · exact Subtype.ext v.cu
  · exact Subtype.ext v.cg

end Level
end HalfWave

noncomputable section

namespace HalfWave

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/proofs/mo-225507.lean#L24-L28 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/statements/mo-225507.lean
private lemma cosh_le_exp_abs (w : ℝ) : Real.cosh w ≤ Real.exp |w| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp w ≤ Real.exp |w| := Real.exp_le_exp.mpr (le_abs_self w)
  have h2 : Real.exp (-w) ≤ Real.exp |w| := Real.exp_le_exp.mpr (neg_le_abs w)
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/proofs/mo-225507.lean#L31-L35 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/statements/mo-225507.lean
private lemma exp_abs_le_two_cosh (w : ℝ) : Real.exp |w| ≤ 2 * Real.cosh w := by
  rw [Real.cosh_eq]
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]; linarith [Real.exp_pos (-w)]
  · rw [abs_of_nonpos hw]; linarith [Real.exp_pos w]

open OMA.S_mo_513356

lemma logC (y : ℝ) : |y| - 1 ≤ Real.log (Real.cosh y) ∧ Real.log (Real.cosh y) ≤ |y| := by
  have hl := Real.log_le_log (Real.exp_pos _) (exp_abs_le_two_cosh y)
  have hu := Real.log_le_log (Real.cosh_pos _) (cosh_le_exp_abs y)
  rw [Real.log_exp, Real.log_mul (by norm_num) (Real.cosh_pos _).ne'] at hl
  rw [Real.log_exp] at hu
  exact ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)], hu⟩

lemma exponential {U : Region} {f : SM} (hf : Mild U f)
    (hb : ∀ k p, U k p → ∃ R : ℝ, 1 ≤ R ∧ H k p ≤ 100 * R ^ 2 ∧
      ev k p f ≤ 10 - R / 10000) : Tiny U (ex f) := by
  apply hf.expFast
  intro j
  refine ⟨Real.exp 10 * (100 * 10000^2)^j * ((2*j).factorial : ℝ), by positivity, ?_⟩
  intro k p u
  obtain ⟨R, h1, h2, h3⟩ := hb k p u
  let t := R / 10000
  have ht : 0 ≤ t := by unfold t; linarith
  have h4 : H k p ≤ (100 * 10000^2) * t^2 := by unfold t; linarith
  change |Real.exp (ev k p f)| * _ ≤ _
  rw [abs_of_pos (Real.exp_pos _)]
  have h5 : Real.exp (ev k p f) * Real.exp t ≤ Real.exp 10 := by
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold t
    linarith
  have h6 := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp t ht (2*j))
  calc
    _ ≤ Real.exp (ev k p f) * ((100 * 10000 ^ 2) * t ^ 2) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Hp k p).le h4 _) (Real.exp_pos _).le
    _ = Real.exp (ev k p f) * ((100 * 10000^2)^j * t^(2*j)) := by rw [mul_pow, pow_mul]
    _ ≤ Real.exp (ev k p f) * ((100 * 10000^2)^j * (Real.exp t * ((2*j).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)
    _ = Real.exp (ev k p f) * Real.exp t * (100 * 10000^2)^j * ((2*j).factorial : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (by positivity))
      (by positivity)

def amp (n y X Z : ℝ) :=
  Z - 1/1000 * n^4 - 1/4 * Real.log (1 + (y / n^2)^2) -
  n^6 * (X - n⁻¹)^2 / (1 + (y / n^2)^2) + Real.log (Real.cosh (n^2 * y))

lemma evA (v : Level) (k : ℕ) (p : E4) :
    ev k p v.A = amp (v.n k) (p 0 + p 2) (p 1) (p 3) := by
  unfold Level.A
  rw [map_add, map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, ev_rc, ev_rc,
    Level.ev_np]
  have et : ev k p v.T = (p 0 + p 2) / v.n k ^ 2 := by
    rw [Level.T, Level.B, map_mul, Level.ev_ni, ev_M, div_eq_inv_mul]
  have ee : ev k p (1 + v.T^2) = 1 + ((p 0 + p 2) / v.n k ^ 2)^2 := by
    rw [map_add, map_one, map_pow, et]
  change p 3 - _ - _ * Real.log (ev k p (1 + v.T^2)) -
    ev k p (v.N * v.ξ ^ 2) * (ev k p (1 + v.T^2))⁻¹ +
    Real.log (Real.cosh (ev k p (v.s * M))) = _
  unfold amp Level.N Level.s Level.ξ
  rw [ee, map_mul, map_pow, map_sub, ev_x, Level.ev_ni, pow_one, Level.ev_np,
    map_mul, Level.ev_np, ev_M, div_eq_mul_inv (v.n k ^ 6 * _)]

lemma free_bound (n y X Z : ℝ) (hn : 1 ≤ n) :
    ∃ R : ℝ, 1 ≤ R ∧ 1 + n + |y| + |X| ≤ 100 * R^2 ∧
    amp n y X Z - (Z + 1000 * y^2) ≤ 10 - R/10000 := by
  let t := y / n^2
  let b := (X - n⁻¹)^2 / (1 + t^2)
  have ht : t^2 ≤ y^2 := by
    unfold t
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hn))
  have hb : 0 ≤ b := by unfold b; positivity
  have h4 : n ≤ n^4 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ (4:ℕ))
  have hx : 2 * |X - n⁻¹| ≤ b + (1+t^2) := by
    rw [← sub_le_iff_le_add]
    apply (le_div_iff₀ (by positivity : 0 < 1 + t^2)).mpr
    nlinarith [sq_nonneg (|X-n⁻¹| - (1 + t^2)), sq_abs (X-n⁻¹)]
  have hu : |X| ≤ |X - n⁻¹| + 1 := by
    have h := abs_add_le (X - n⁻¹) n⁻¹
    rw [sub_add_cancel, abs_of_pos (by positivity : 0 < n⁻¹)] at h
    linarith [inv_le_one_of_one_le₀ hn]
  let R := n^4 + y^2 + b
  have hr : 1 ≤ R := by unfold R; nlinarith
  refine ⟨R, hr, ?_, ?_⟩
  · have hr' : R ≤ R^2 := by nlinarith
    unfold R at *
    nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  · have he : n^2 * |y| ≤ 1/2000 * n^4 + 500*y^2 := by
      nlinarith [sq_nonneg (n^2 - 1000*|y|), sq_abs y]
    have hc := (logC (n^2 * y)).2
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hc
    have h6 := mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n := 6)) hb
    have hl := Real.log_nonneg (le_add_of_nonneg_right (a := (1:ℝ)) (sq_nonneg t))
    unfold amp R
    rw [mul_div_assoc]
    change Z - _ - 1/4 * Real.log (1 + t^2) - n^6 * b + _ - _ ≤ _
    nlinarith

def weight := z + rc 1000 * M^2

lemma mildWeight {U : Region} : Mild U weight := by
  intro i
  rw [weight, map_add]
  exact (mildCo 3 i).add (((goodRC _).mul (goodM.pow 2)).step i)

lemma evWeight (k : ℕ) (p : E4) : ev k p weight = p 3 + 1000 * (p 0 + p 2)^2 := by
  rw [weight, map_add, map_mul, ev_rc, map_pow, ev_M]
  rfl

lemma Mild.sub {U : Region} {f g : SM} (h : Mild U f) (l : Mild U g) : Mild U (f - g) :=
  fun i ↦ by rw [map_sub]; exact (h i).sub (l i)

lemma Mild.neg {U : Region} {f : SM} (h : Mild U f) : Mild U (-f) :=
  fun i ↦ by rw [map_neg]; exact (h i).neg

lemma ex_add (f g : SM) : ex (f + g) = ex f * ex g := by
  apply same
  intro k p
  rw [map_mul]
  change Real.exp (ev k p (f + g)) = _
  rw [map_add, Real.exp_add]
  rfl

lemma ex_neg (f : SM) : ex (-f) * ex f = 1 := by
  rw [← ex_add, neg_add_cancel]
  apply same
  intro k p
  change Real.exp 0 = 1
  exact Real.exp_zero

lemma decay (v : Level) : Tiny allP (ex (-weight) * v.F) := by
  have h : Tiny allP (ex (v.A - weight)) := by
    apply exponential (v.mA.sub mildWeight)
    intro k p _
    rw [map_sub, evA, evWeight]
    obtain ⟨R, hR, he, hf⟩ := free_bound _ (v.one k) (y := p 0 + p 2)
      (X := p 1) (Z := p 3)
    exact ⟨R, hR, by unfold H; linarith [v.lo k], hf⟩
  rw [sub_eq_add_neg, ex_add] at h
  rw [Level.F, ← mul_assoc, mul_comm (ex (-weight)), mul_comm _ v.g]
  exact v.gg.tiny h

end HalfWave

noncomputable section

namespace HalfWave

def hei (t : ℝ) := Real.sqrt (t^2 + (3/50)^2)
def wid (t : ℝ) := Real.sqrt ((1 + t^2/16) * hei t)
def loc (n y X : ℝ) := (n * X - 1/2) / wid (y / n^2)
def gap (t j : ℝ) := 3*|t| - 15/1000 + (1/2 - j * wid t)^2 / (1 + t^2)
  - 64 * j^2 * hei t

lemma hei_sq (t : ℝ) : hei t ^ 2 = t^2 + (3/50)^2 := Real.sq_sqrt (by positivity)

lemma hei_le (t : ℝ) : hei t ≤ |t| + 3/50 := by
  nlinarith [hei_sq t, abs_nonneg t, sq_abs t]

lemma hei_ge (t : ℝ) : 3/50 ≤ hei t := by
  unfold hei
  exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))

lemma hei_abs (t : ℝ) : |t| ≤ hei t := by
  nlinarith [hei_sq t, hei_ge t, sq_abs t, abs_nonneg t]

lemma wid_sq (t : ℝ) : wid t ^ 2 = (1 + t^2/16) * hei t := by
  have hh : 0 ≤ hei t := by linarith [hei_ge t]
  exact Real.sq_sqrt (by positivity)

lemma wid_pos (t : ℝ) : 0 < wid t := by
  have hh : 0 < hei t := by linarith [hei_ge t]
  exact Real.sqrt_pos.2 (by positivity)

lemma wid_le (t : ℝ) : wid t ≤ (1 + |t|)^2 := by
  have h : (1 + t^2/16) ≤ (1 + |t|)^2 := by nlinarith [abs_nonneg t, sq_abs t]
  have g : hei t ≤ (1 + |t|)^2 := by nlinarith [hei_le t, abs_nonneg t]
  have hp : 0 < hei t := by linarith [hei_ge t]
  unfold wid
  apply (Real.sqrt_le_iff).2
  exact ⟨sq_nonneg _, by rw [sq ((1 + |t|) ^ 2)]; exact mul_le_mul h g hp.le (sq_nonneg _)⟩

lemma wid_mono {t u : ℝ} (h : t^2 ≤ u^2) : wid t ≤ wid u := by
  unfold wid
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
    (by linarith [hei_ge t]) (by positivity)

lemma loc_mul {n y X : ℝ} : loc n y X * wid (y / n^2) = n * X - 1/2 :=
  div_mul_cancel₀ _ (wid_pos _).ne'

lemma gap_low (t j : ℝ) (ha : 16/100 ≤ j) (hb : j ≤ 17/100) :
    (1 + |t|)/100 ≤ gap t j := by
  unfold gap
  have h : 64*j^2 * hei t ≤ 64*(17/100)^2*(|t| + 3/50) :=
    mul_le_mul (by nlinarith) (hei_le t) (by linarith [hei_ge t]) (by norm_num)
  rcases le_total (15/100 : ℝ) |t| with h1 | h1
  · linarith [show 0 ≤ (1/2 - j * wid t)^2 / (1 + t^2) by positivity]
  have h2 : t^2 ≤ (15/100)^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have h3 : wid t ≤ 46/100 := by
    have g := mul_le_mul (by linarith : 1+t^2/16 ≤ 1+(15/100)^2/16)
      ((hei_le t).trans (by linarith : |t|+3/50 ≤ 21/100))
      (by linarith [hei_ge t]) (by norm_num)
    nlinarith [wid_sq t]
  have h4 : 1/2 - j * wid t ≥ 42/100 := by
    nlinarith [mul_le_mul hb h3 (wid_pos t).le (by norm_num)]
  have h5 : (17/100 : ℝ) ≤ (1/2 - j * wid t)^2 / (1 + t^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 42/100) h4 2]
  linarith [abs_nonneg t]

lemma gap_high (t j : ℝ) (ha : 30/100 ≤ j) :
    gap t j ≤ -(1 + |t|)/100 := by
  have hh := hei_ge t
  have hg : 3 * |t| + 1/4 ≤ 52/10 * hei t := by
    have h : (3 * |t| + 1/4)^2 ≤ (52/10 * hei t)^2 := by
      nlinarith [sq_nonneg (3*(3/50) - 25/6 * |t|), hei_sq t, sq_abs t]
    nlinarith [abs_nonneg t]
  have he : (1/2 - j * wid t)^2 / (1 + t^2) ≤ 1/4 + j^2 * hei t := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h1 : 0 ≤ j * wid t := mul_nonneg (by linarith) (wid_pos t).le
    have h2 : 0 ≤ j^2 * (t^2 * hei t) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith [congrArg (fun y ↦ j ^ 2 * y) (wid_sq t) |>.trans rfl, sq_nonneg t]
  have hn := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 30/100) ha 2) (by linarith : 0 ≤ hei t)
  unfold gap
  linarith [hei_abs t]

lemma loc_size {n y X : ℝ} (hn : 1 ≤ n) (hj : 0 ≤ loc n y X) (hu : loc n y X ≤ 1) :
    1 + n + |y| + |X| ≤ 100 * (n^4 * (1 + |y/n^2|))^2 := by
  let t := y/n^2
  have h2 := one_le_pow₀ hn (n := 2)
  have h4 := one_le_pow₀ hn (n := 4)
  have h42 := pow_le_pow_right₀ hn (by decide : 2 ≤ (4:ℕ))
  have h41 : n ≤ n^4 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ (4:ℕ))
  have h : 1 + |t| ≤ n^4 * (1 + |t|) := le_mul_of_one_le_left (by positivity) h4
  have hy : |y| ≤ n^4 * (1 + |t|) := by
    have hy' : |y| = n^2 * |t| := by
      unfold t
      rw [abs_div, abs_of_nonneg (sq_nonneg n)]
      have hn' : 0 < n := by linarith
      field_simp
    rw [hy']
    exact mul_le_mul h42 (by linarith) (abs_nonneg _) (by positivity)
  have hx : |X| ≤ 1/2 + (n^4 * (1 + |t|))^2 := by
    have he : n * X = 1/2 + loc n y X * wid t := by unfold t; rw [loc_mul]; ring
    have hp : 0 ≤ loc n y X * wid t := mul_nonneg hj (wid_pos _).le
    have hh : loc n y X * wid t ≤ (n^4 * (1 + |t|))^2 :=
      (mul_le_of_le_one_left (wid_pos _).le hu).trans
        ((wid_le _).trans (pow_le_pow_left₀ (by positivity) h 2))
    have hl := le_mul_of_one_le_left (abs_nonneg X) hn
    rw [← abs_of_nonneg (show 0 ≤ n by linarith), ← abs_mul, he,
      abs_of_nonneg (by linarith : 0 ≤ 1/2 + loc n y X * wid t)] at hl
    linarith
  have h5 : n ≤ n^4 * (1 + |t|) := h41.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (abs_nonneg t)))
  change _ ≤ 100 * (n^4 * (1+|t|))^2
  nlinarith

end HalfWave

noncomputable section

namespace HalfWave

lemma lgDiff (t : ℝ) :
    0 ≤ Real.log (1 + t^2) - Real.log (1 + t^2/16) ∧
    Real.log (1 + t^2) - Real.log (1 + t^2/16) ≤ 15 := by
  have h0 : 0 < 1 + t^2 / 16 := by positivity
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log h0 (by nlinarith))
  have h := Real.log_le_log (by positivity : 0 < 1 + t^2)
    (show 1 + t^2 ≤ 16 * (1 + t^2 / 16) by linarith)
  rw [Real.log_mul (by norm_num) h0.ne'] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

lemma ampDiff (n y X Z : ℝ) (hn : 1 ≤ n) :
    let D := amp (2*n) y X Z - amp n y X Z
    let G := n^4 * gap (y/n^2) (loc n y X)
    G - 10 ≤ D ∧ D ≤ G + 10 := by
  have hp : 0 < n := by linarith
  let t := y/n^2
  let j := loc n y X
  have h1 : (y/(2*n)^2)^2 = t^2/16 := by unfold t; field_simp; ring
  have h2 : n^6 * (X - n⁻¹)^2 / (1+t^2) =
      n^4 * ((1/2 - j * wid t)^2 / (1+t^2)) := by
    have hj : j * wid t = n * X - 1/2 := loc_mul
    rw [hj, ← mul_div_assoc]
    congr 1
    field_simp
    ring
  have h3 : (2*n)^6 * (X - (2*n)⁻¹)^2 / (1+t^2/16) = n^4 * (64 * j^2 * hei t) := by
    apply (div_eq_iff (by positivity)).mpr
    calc
      _ = n^4 * 64 * (n*X - 1/2)^2 := by field_simp; ring
      _ = n^4 * 64 * (j * wid t)^2 := by rw [show j * wid t = _ from loc_mul]
      _ = _ := by rw [mul_pow, wid_sq]; ring
  have h4 : |n^2 * y| = n^4 * |t| := by
    unfold t
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg n)]
    field_simp
  have h5 : |(2*n)^2 * y| = 4*(n^4 * |t|) := by
    rw [← h4, abs_mul, abs_mul (n^2), abs_of_nonneg (sq_nonneg n),
      abs_of_nonneg (sq_nonneg (2*n))]
    ring
  have ha := logC (n^2*y)
  have hb := logC ((2*n)^2*y)
  rw [h4] at ha
  rw [h5] at hb
  dsimp only [amp, gap]
  rw [h1, h3, h2]
  constructor <;> linarith [lgDiff t]

open OMA.S_mo_513356

def left : Region := fun k p ↦
  16/100 ≤ loc (scale k) (p 0 + p 2) (p 1) ∧ loc (scale k) (p 0 + p 2) (p 1) ≤ 17/100
def right : Region := fun k p ↦
  30/100 ≤ loc (scale k) (p 0 + p 2) (p 1) ∧ loc (scale k) (p 0 + p 2) (p 1) ≤ 31/100

lemma ratio_min (k : ℕ) (p : E4) :
    let n := scale k
    let y := p 0 + p 2
    let j := loc n y (p 1)
    let R := n^4 * (1+|y/n^2|)
    1 ≤ R ∧ (0 ≤ j → j ≤ 1 → H k p ≤ 100 * R^2) ∧
    (left k p → ev k p (low.A - high.A) ≤ 10 - R/10000) ∧
    (right k p → ev k p (high.A - low.A) ≤ 10 - R/10000) := by
  intro n y j R
  have hn : 1 ≤ n := scale_one k
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn)
    (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨hR, loc_size hn, ?_, ?_⟩
  · rintro ⟨h1,h2⟩
    rw [map_sub, evA, evA]
    change amp n y (p 1) (p 3) - amp (2*n) y (p 1) (p 3) ≤ _
    have h := mul_le_mul_of_nonneg_left (gap_low (y/n^2) j h1 h2) (by positivity : 0 ≤ n^4)
    unfold R at *
    linarith [(ampDiff n y (p 1) (p 3) hn).1]
  · rintro ⟨h1,_⟩
    rw [map_sub, evA, evA]
    change amp (2*n) y (p 1) (p 3) - amp n y (p 1) (p 3) ≤ _
    have h := mul_le_mul_of_nonneg_left (gap_high (y/n^2) j h1) (by positivity : 0 ≤ n^4)
    unfold R at *
    linarith [(ampDiff n y (p 1) (p 3) hn).2]

lemma ratio_left : Tiny left (ex (low.A - high.A)) := by
  apply exponential (low.mA.sub high.mA)
  intro k p h
  obtain ⟨a,b,c,_⟩ := ratio_min k p
  exact ⟨_, a, b ((by norm_num : (0:ℝ) ≤ 16/100).trans h.1)
    (h.2.trans (by norm_num)), c h⟩

lemma ratio_right : Tiny right (ex (high.A - low.A)) := by
  apply exponential (high.mA.sub low.mA)
  intro k p h
  obtain ⟨a,b,_,c⟩ := ratio_min k p
  exact ⟨_, a, b ((by norm_num : (0:ℝ) ≤ 30/100).trans h.1)
    (h.2.trans (by norm_num)), c h⟩

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356 Filter
open scoped Topology

def Pos (f : SM) : Prop := ∀ k p, 0 < ev k p f
lemma Pos.reg {f : SM} (h : Pos f) : Reg f := fun k p ↦ (h k p).ne'

def rt (f : SM) (h : Pos f) : SM :=
  ⟨fun k p ↦ Real.sqrt (f.val k p), fun k ↦ (smooth f k).sqrt (h.reg k)⟩

lemma ev_rt {f : SM} (h : Pos f) (k : ℕ) (p : E4) :
    ev k p (rt f h) = Real.sqrt (ev k p f) := rfl

lemma good_rt {f : SM} (h : Pos f) (hg : Good allP f) {b : ℝ} (hb : 0 < b)
    (he : ∀ k p, b ≤ ev k p f) : Good allP (rt f h) := by
  have hs : (rt f h)^2 = f := by
    apply same
    intro k p
    rw [map_pow, ev_rt, Real.sq_sqrt (h k p).le]
  have hz := hg.invBound h.reg hb fun k p _ ↦ he k p
  have hd (i : Fin 4) : d i (rt f h) = rc (1/2) * reci f h.reg * d i f * rt f h := by
    have e := congrArg (d i) hs
    rw [dsq] at e
    rw [← e]
    linear_combination -(rt f h)^2 * reci f h.reg * d i (rt f h) * twice -
      reci f h.reg * d i (rt f h) * hs - d i (rt f h) * mul_rec h.reg
  have hu : Size allP (rt f h) := by
    obtain ⟨a, C, hC, hd'⟩ := (hg.add good1).size
    refine ⟨a, C, hC, fun k p u ↦ le_trans ?_ (hd' k p u)⟩
    rw [map_add, map_one, ev_rt, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by linarith [h k p] : 0 < ev k p f + 1)]
    nlinarith [Real.sq_sqrt (h k p).le, h k p]
  intro m
  induction m with
  | zero => exact hu
  | succ m ih =>
    refine ⟨hu, fun i ↦ ?_⟩
    rw [hd]
    exact ((((goodRC _).mul hz).mul (hg.step i)) m).mul ih

def ht0 := low.T ^ 2 + rc (3/50) ^ 2
lemma ht0_eval (k : ℕ) (p : E4) : ev k p ht0 = ((p 0+p 2)/(scale k)^2)^2 + (3/50)^2 := by
  simp only [ht0, Level.T, Level.B, map_add, map_pow, ev_rc, map_mul, Level.ev_ni, ev_M]
  rw [div_eq_inv_mul (p 0 + p 2)]
  rfl

lemma ht0_pos : Pos ht0 := by intro k p; rw [ht0_eval]; positivity

def wd0 := (1 + low.T^2 * rc (1/16)) * rt ht0 ht0_pos
lemma wd0_eval (k : ℕ) (p : E4) : ev k p wd0 =
    (1 + ((p 0+p 2)/(scale k)^2)^2 / 16) * hei ((p 0+p 2)/(scale k)^2) := by
  rw [wd0, map_mul, map_add, map_one, map_mul, map_pow, ev_rc, ev_rt, ht0_eval]
  have h : ev k p low.T = (p 0+p 2)/(scale k)^2 := by
    rw [Level.T, Level.B, map_mul, Level.ev_ni, ev_M, div_eq_inv_mul]
    rfl
  rw [h, ← div_eq_mul_one_div]
  rfl

lemma wd0_ge (k : ℕ) (p : E4) : 3/50 ≤ ev k p wd0 := by
  rw [wd0_eval]
  exact le_trans (hei_ge _) (le_mul_of_one_le_left (by linarith [hei_ge ((p 0+p 2)/(scale k)^2)])
    (le_add_of_nonneg_right (by positivity)))

lemma wd0_pos : Pos wd0 := fun k p ↦ lt_of_lt_of_le (by norm_num) (wd0_ge k p)
def wd := rt wd0 wd0_pos
lemma wd_eval (k : ℕ) (p : E4) : ev k p wd = wid ((p 0+p 2)/(scale k)^2) := by
  rw [wd, ev_rt, wd0_eval]
  rfl
lemma wd_pos : Pos wd := by intro k p; rw [wd_eval]; exact wid_pos _

def locF := (low.np 1 * x - rc (1/2)) * reci wd wd_pos.reg

def j (k : ℕ) (p : E4) := loc (scale k) (p 0 + p 2) (p 1)

lemma loc_eval (k : ℕ) (p : E4) : ev k p locF = j k p := by
  rw [locF, map_mul, map_sub, map_mul, Level.ev_np, pow_one, ev_rc, ev_x]
  change (scale k * p 1 - 1/2) * (ev k p wd)⁻¹ = _
  rw [wd_eval, ← div_eq_mul_inv]
  rfl

lemma cont_j (k : ℕ) : Continuous (j k) := by
  rw [show j k = locF.val k from funext fun p ↦ (loc_eval k p).symm]
  exact (smooth locF k).continuous

lemma loc_good : Good allP locF := by
  have h : Good allP ht0 := (low.gT.pow 2).add ((goodRC _).pow 2)
  have hh := good_rt ht0_pos h (by norm_num : (0:ℝ) < (3/50)^2)
    fun k p ↦ by rw [ht0_eval]; exact le_add_of_nonneg_left (sq_nonneg _)
  have w : Good allP wd0 := (good1.add ((low.gT.pow 2).mul (goodRC _))).mul hh
  have hw : Good allP wd := good_rt wd0_pos w (by norm_num : (0:ℝ) < 3/50) wd0_ge
  refine (((low.gnp 1).mul goodX).sub (goodRC _)).mul
    (hw.invBound _ (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3/50)) ?_)
  intro k p _
  exact Real.sqrt_le_sqrt (wd0_ge k p)

def cut (b : ℝ) := gate (rc 200 * (locF - rc (b + 1/400)))
def tau := cut (16/100)
def sig := cut (30/100)

lemma cut_good (b : ℝ) : Good allP (cut b) :=
  ((goodRC _).mul (loc_good.sub (goodRC _))).gate

lemma cut_eval (b : ℝ) (k : ℕ) (p : E4) :
    ev k p (cut b) = Real.smoothTransition (200 * (j k p - (b + 1/400))) := by
  change Real.smoothTransition (ev k p (rc 200 * (locF - rc (b + 1/400)))) = _
  rw [map_mul, map_sub, loc_eval, ev_rc, ev_rc]

lemma cut_lo {b : ℝ} {k : ℕ} {p : E4} (h : j k p ≤ b) : ev k p (cut b) = 0 := by
  rw [cut_eval]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cut_hi {b : ℝ} {k : ℕ} {p : E4} (h : b + 1/100 ≤ j k p) :
    ev k p (cut b) = 1 := by
  rw [cut_eval]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma near_lo {b : ℝ} {k : ℕ} {p : E4} (h : j k p < b) : Near k p (cut b) 0 := by
  filter_upwards [(cont_j k).continuousAt.eventually (gt_mem_nhds h)] with q he
  exact cut_lo (le_of_lt he)

lemma near_hi {b : ℝ} {k : ℕ} {p : E4} (h : b + 1/100 < j k p) :
    Near k p (cut b) 1 := by
  filter_upwards [(cont_j k).continuousAt.eventually (lt_mem_nhds h)] with q he
  exact cut_hi (le_of_lt he)

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356 Filter
open scoped Topology

variable {k : ℕ} {p : E4} {f g a b : SM} {U : Region}

lemma nearSame (f : SM) : Near k p f f := EventuallyEq.rfl

lemma Near.mul (h : Near k p f g) (l : Near k p a b) : Near k p (f * a) (g * b) :=
  EventuallyEq.mul h l
lemma Near.add (h : Near k p f g) (l : Near k p a b) : Near k p (f + a) (g + b) :=
  EventuallyEq.add h l
lemma Near.sub (h : Near k p f g) (l : Near k p a b) : Near k p (f - a) (g - b) :=
  EventuallyEq.sub h l
lemma Near.ex (h : Near k p f g) : Near k p (HalfWave.ex f) (HalfWave.ex g) :=
  (show f.val k =ᶠ[𝓝 p] g.val k from h).fun_comp Real.exp

lemma Near.symm (h : Near k p f g) : Near k p g f := EventuallyEq.symm h
lemma Near.trans (h : Near k p f g) (l : Near k p g b) : Near k p f b := EventuallyEq.trans h l

lemma wave_add (f g : SM) : wave (f + g) = wave f + wave g := by
  simp only [wave, map_add]
  ring

lemma wave_sub (f g : SM) : wave (f - g) = wave f - wave g := by
  simp only [wave, map_sub]
  ring

lemma offRes (h : Off U (wave (ex a * g))) : Off U (res a g) := by
  rw [res_mul] at h
  intro k p u
  filter_upwards [show (ex a * res a g).val k =ᶠ[𝓝 p] (0 : SM).val k from h k p u] with q he
  change ev k q (ex a * res a g) = 0 at he
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (ex_ne a k q)

lemma nearFree (h : Near k p a 0 ∨ Near k p a 1) (hf : wave f = 0) (hg : wave g = 0) :
    Near k p (wave (f + a * g)) 0 := by
  rcases h with h | h
  · have e := ((nearSame f).add (h.mul (nearSame g))).wave
    rw [zero_mul, add_zero, hf] at e
    exact e
  · have e := ((nearSame f).add (h.mul (nearSame g))).wave
    rw [one_mul, wave_add f g, hf, hg, add_zero] at e
    exact e

lemma mix (v w : Level) (c : SM) (hc : Good U c) (he : Tiny U (ex (w.A - v.A)))
    (ho : ∀ k p, ¬U k p → Near k p c 0 ∨ Near k p c 1) :
    Fixed U (v.F + c * w.F) := by
  let t := c * w.g * ex (w.A - v.A)
  have ht : Tiny U t := (hc.mul w.gg).tiny he
  have ht' : Tiny U (v.g - (v.g + t)) := by
    rw [show v.g - (v.g + t) = -t by ring]
    exact ht.neg
  have h : v.F + c * w.F = ex v.A * (v.g + t) := by
    have e : ex v.A * ex (w.A - v.A) = ex w.A := by
      rw [← ex_add, add_sub_cancel]
    unfold Level.F t
    linear_combination -(c * w.g) * e
  rw [h]
  apply repair v.A v.g _ v.mA v.gg (v.top U) ht' v.free
  apply offRes
  rw [← h]
  exact fun k p u ↦ nearFree (ho k p u) v.free w.free

def pair := tau * low.F + (1 - sig) * high.F

lemma fixedLeft : Fixed left (high.F + tau * low.F) := by
  apply mix high low tau (cut_good _).on ratio_left
  intro k p u
  change ¬(16/100 ≤ j k p ∧ j k p ≤ 17/100) at u
  rcases not_and_or.mp u with h | h
  · exact Or.inl (near_lo (lt_of_not_ge h))
  · exact Or.inr (near_hi (by linarith))

lemma fixedRight : Fixed right (low.F + (1 - sig) * high.F) := by
  apply mix low high _ (good1.sub (cut_good _).on) ratio_right
  intro k p u
  change ¬(30/100 ≤ j k p ∧ j k p ≤ 31/100) at u
  rcases not_and_or.mp u with h | h
  · have e := (nearSame 1).sub (near_lo (lt_of_not_ge h))
    rw [sub_zero] at e
    exact Or.inr e
  · have e := (nearSame 1).sub (near_hi (k := k) (p := p) (b := 30/100) (by linarith))
    rw [sub_self] at e
    exact Or.inl e

lemma fixL (h : left k p) : Near k p pair (high.F + tau * low.F) := by
  have hl : j k p ≤ 17/100 := h.2
  have he : Near k p sig 0 := near_lo (by linarith)
  have e := (nearSame (tau * low.F)).add (((nearSame 1).sub he).mul (nearSame high.F))
  rw [sub_zero, one_mul, add_comm _ high.F] at e
  exact e

lemma fixR (h : right k p) : Near k p pair (low.F + (1-sig) * high.F) := by
  have hl : 30/100 ≤ j k p := h.1
  have he : Near k p tau 1 := near_hi (by linarith)
  have e := (he.mul (nearSame low.F)).add (nearSame ((1 - sig) * high.F))
  rw [one_mul] at e
  exact e

def bands : Region := fun k p ↦ left k p ∨ right k p

lemma disj (h : left k p) (l : right k p) : False :=
  (show ¬ (30/100:ℝ) ≤ 17/100 by norm_num) (l.1.trans h.2)

lemma pairFree : Off bands (wave pair) := by
  intro k p hu
  have hl : ¬(16/100 ≤ j k p ∧ j k p ≤ 17/100) := fun h ↦ hu (.inl h)
  have hr : ¬(30/100 ≤ j k p ∧ j k p ≤ 31/100) := fun h ↦ hu (.inr h)
  have h1 : Near k p tau 0 ∨ Near k p tau 1 := by
    rcases not_and_or.mp hl with h | h
    · exact .inl (near_lo (lt_of_not_ge h))
    · exact .inr (near_hi (by linarith))
  have h2 : Near k p sig 0 ∨ Near k p sig 1 := by
    rcases not_and_or.mp hr with h | h
    · exact .inl (near_lo (lt_of_not_ge h))
    · exact .inr (near_hi (by linarith))
  have he : ∀ {a b : SM}, (Near k p a 0 ∨ Near k p a 1) → wave b = 0 →
      Near k p (wave (a*b)) 0 := by
    intro a b hh hw
    have e := nearFree hh (show wave 0 = 0 by simp [wave]) hw
    rw [zero_add] at e
    exact e
  have ht := he h1 low.free
  have hs := he h2 high.free
  have e := ht.add ((nearSame (wave high.F)).sub hs)
  rw [show pair = tau * low.F + (high.F - sig * high.F) by unfold pair; ring,
    wave_add, wave_sub]
  rw [high.free, sub_zero, add_zero] at e
  rw [high.free]
  exact e

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356

lemma ex_zero : ex 0 = 1 := by
  apply same
  intro k p
  exact Real.exp_zero

def holds (f V : SM) (k : ℕ) (p : E4) : Prop :=
  ev k p (wave f + V*f) = 0

lemma holdsNear {k : ℕ} {p : E4} {a b f g V W : SM}
    (ha : Near k p a b) (hf : Near k p f g) (hV : Near k p V W)
    (he : holds (ex b * g) W k p) : holds (ex a * f) V k p := by
  have hw := ha.ex.mul hf
  unfold holds
  rw [(hw.wave.add (hV.mul hw)).val]
  exact he

structure Patch where
  φ : SM
  V : SM
  K : ℕ
  hφ : Tiny allP φ
  hV : Tiny allP V
  oφ : Off bands φ
  oV : Off bands V
  he : ∀ k ≥ K, ∀ p, holds (ex φ * pair) V k p

lemma patched : Nonempty Patch := by
  obtain ⟨a, V, ha, hV, oa, oV, K, hK⟩ := fixedLeft
  obtain ⟨b, W, hb, hW, ob, oW, J, hJ⟩ := fixedRight
  have off {a b : SM} (h : Off left a) (l : Off right b) : Off bands (a+b) := by
    intro k p u
    have e := (h k p (fun w ↦ u (.inl w))).add (l k p (fun w ↦ u (.inr w)))
    rw [zero_add] at e
    exact e
  refine ⟨⟨a + b, V + W, max K J, ha.add hb, hV.add hW, off oa ob, off oV oW, ?_⟩⟩
  intro k hk p
  by_cases u : bands k p
  · rcases u with u | u
    · have l := (nearSame a).add (ob k p (disj u))
      have r := (nearSame V).add (oW k p (disj u))
      rw [add_zero] at l r
      exact holdsNear l (fixL u) r (hK k ((le_max_left _ _).trans hk) p u)
    · have l := (oa k p (fun h ↦ disj h u)).add (nearSame b)
      have r := (oV k p (fun h ↦ disj h u)).add (nearSame W)
      rw [zero_add] at l r
      exact holdsNear l (fixR u) r (hJ k ((le_max_right _ _).trans hk) p u)
  · apply holdsNear (off oa ob k p u) (nearSame pair) (off oV oW k p u)
    rw [holds, ex_zero, one_mul, zero_mul, add_zero, (pairFree k p u).val, map_zero]

lemma expGood {f : SM} (h : Tiny allP f) : Good allP (ex f) := by
  obtain ⟨C, _, hC⟩ := h.fast 0
  have he : Size allP (ex f) := by
    apply sizeC (Real.exp C)
    intro k p u
    change |Real.exp (ev k p f)| ≤ _
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    apply (le_abs_self _).trans
    simpa using hC k p u
  intro m
  induction m with
  | zero => exact he
  | succ m ih =>
    refine ⟨he, fun i ↦ ?_⟩
    rw [d_ex]
    exact ih.mul (h.good.step i m)

lemma tinyPair : Tiny allP (ex (-weight) * pair) := by
  rw [pair, mul_add, mul_left_comm (ex (-weight)) tau, mul_left_comm (ex (-weight)) (1 - sig)]
  exact ((cut_good _).tiny (decay low)).add ((good1.sub (cut_good _)).tiny (decay high))

namespace Patch

variable (w : Patch)

def sol := ex w.φ * pair
def inc := w.sol - low.F

lemma tinyInc : Tiny allP (ex (-weight) * w.inc) := by
  rw [inc, sol, mul_sub, mul_left_comm (ex (-weight)) (ex w.φ)]
  exact ((expGood w.hφ).tiny tinyPair).sub (decay low)

lemma suff {k : ℕ} {p : E4} (h : 31/100 < j k p) :
    ev k p w.sol = ev k p low.F ∧ ev k p w.V = 0 := by
  have u : ¬bands k p := by
    rintro (⟨_,hu⟩ | ⟨_,hu⟩)
    · exact not_lt.mpr (hu.trans (by norm_num)) h
    · exact not_lt.mpr hu h
  have e := ((w.oφ k p u).ex.mul (nearSame pair)).val
  rw [ex_zero, one_mul] at e
  refine ⟨e.trans ?_, (w.oV k p u).val⟩
  rw [pair, map_add, map_mul, map_mul, map_sub, map_one, tau, sig,
    cut_hi (by linarith : (16:ℝ)/100 + 1/100 ≤ j k p),
    cut_hi (by linarith : (30:ℝ)/100 + 1/100 ≤ j k p)]
  ring

lemma pref {k : ℕ} {p : E4} (h : j k p < 16/100) :
    ev k p w.sol = ev k p high.F ∧ ev k p w.V = 0 := by
  have u : ¬bands k p := by
    rintro (⟨hu,_⟩ | ⟨hu,_⟩)
    · exact not_lt.mpr hu h
    · exact not_lt.mpr (le_trans (by norm_num) hu) h
  have e := ((w.oφ k p u).ex.mul (nearSame pair)).val
  rw [ex_zero, one_mul] at e
  refine ⟨e.trans ?_, (w.oV k p u).val⟩
  rw [pair, map_add, map_mul, map_mul, map_sub, map_one, tau, sig, cut_lo h.le,
    cut_lo (by linarith : j k p ≤ 30/100)]
  ring

end Patch
end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356
open scoped ContDiff

lemma basisBound (c : E4 →L[ℝ] ℝ) :
    ‖c‖ ≤ ∑ i, ‖c (EuclideanSpace.single i 1)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have h : ∑ i, y i • EuclideanSpace.single i (1 : ℝ) = y := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
  conv_lhs => rw [← h, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _)

lemma partialBound (f : SM) (k m : ℕ) (p : E4) :
    ‖iteratedFDeriv ℝ (m+1) (f.val k) p‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ m ((d i f).val k) p‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro y
  rw [Finset.sum_mul]
  refine (basisBound _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let c := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1 : E4)
  have h := ((smooth f k).fderiv_right (m := ∞) (by simp)).contDiffAt (x := p)
  have e : (d i f).val k = c ∘ fderiv ℝ (f.val k) := rfl
  rw [e, c.iteratedFDeriv_comp_left h (by exact WithTop.coe_le_coe.mpr le_top : (m : WithTop ℕ∞) ≤ ∞)]
  exact (c.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ (f.val k)) p)).le_opNorm y

variable {f : SM}

lemma Tiny.it (hf : Tiny allP f) (m : ℕ) :
    ∃ C : ℝ, ∀ k p, ‖iteratedFDeriv ℝ m (f.val k) p‖ ≤ C / scale k := by
  induction m generalizing f with
  | zero =>
    obtain ⟨C, _, hC⟩ := hf.fast 1
    refine ⟨C, fun k p ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    apply (le_div_iff₀ (zero_lt_one.trans_le (scale_one k))).mpr
    have h := hC k p trivial
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_left (Hs k p) (abs_nonneg _)).trans h
  | succ m ih =>
    choose C hC using fun i ↦ ih (hf.step i)
    refine ⟨∑ i, C i, fun k p ↦ (partialBound _ _ _ _).trans ?_⟩
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ hC i k p

lemma sumScale (C : ℝ) (K : ℕ) : Summable fun i ↦ C / scale (K+i) := by
  have h := summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)
  have g := h.comp_injective (i := fun i ↦ K+i) (fun _ _ ↦ Nat.add_left_cancel)
  simpa only [Function.comp_def, inv_pow, scale, div_eq_mul_inv] using g.mul_left C

def tail (K : ℕ) (f : SM) (p : E4) := ∑' i, ev (K+i) p f

lemma Tiny.summable (hf : Tiny allP f) (K : ℕ) (p : E4) :
    Summable fun i ↦ ev (K+i) p f := by
  obtain ⟨C, h⟩ := hf.it 0
  apply (sumScale C K).of_norm_bounded
  intro i
  simp only [norm_iteratedFDeriv_zero] at h
  exact h _ _

lemma Tiny.series (hf : Tiny allP f) (K : ℕ) : ContDiff ℝ ∞ (tail K f) ∧
    ∀ m : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ m (tail K f) p‖ ≤ C := by
  choose C h using hf.it
  let v (m i : ℕ) := C m / scale (K+i)
  let g (i : ℕ) := f.val (K+i)
  have hs (i : ℕ) : ContDiff ℝ ∞ (g i) := smooth f _
  have hv (m : ℕ) (_ : (m : ℕ∞) ≤ ⊤) : Summable (v m) := sumScale _ _
  have hb (m i : ℕ) (p : E4) (_ : (m : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ m (g i) p‖ ≤ v m i := h m _ p
  refine ⟨contDiff_tsum hs hv hb, fun m ↦ ⟨∑' i, v m i, fun p ↦ ?_⟩⟩
  change ‖iteratedFDeriv ℝ m (fun y ↦ ∑' i, g i y) p‖ ≤ _
  rw [iteratedFDeriv_tsum hs hv hb le_top]
  have he := hv m le_top
  exact (he.of_norm_bounded (fun i ↦ hb m i p le_top)).hasSum.norm_le_of_bounded
    he.hasSum (fun i ↦ hb m i p le_top)

end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356 Filter
open scoped Topology ContDiff

lemma ev_cs (f : SM) (k : ℕ) (p : E4) : ev k p (cs f) = Real.cos (ev k p f) := rfl
lemma ev_sn (f : SM) (k : ℕ) (p : E4) : ev k p (sn f) = Real.sin (ev k p f) := rfl
lemma ev_th (f : SM) (k : ℕ) (p : E4) : ev k p (th f) = Real.tanh (ev k p f) := rfl
lemma ev_ex (f : SM) (k : ℕ) (p : E4) : ev k p (ex f) = Real.exp (ev k p f) := rfl
lemma ev_atn (f : SM) (k : ℕ) (p : E4) : ev k p (atn f) = Real.arctan (ev k p f) := rfl
lemma ev_rec {f : SM} (hf : Reg f) (k : ℕ) (p : E4) :
    ev k p (reci f hf) = (ev k p f)⁻¹ := rfl
lemma ev_z (k : ℕ) (p : E4) : ev k p z = p 3 := rfl
lemma ev_L (k : ℕ) (p : E4) : ev k p L = p 0 - p 2 := rfl

lemma shiftF (k : ℕ) (p : E4) : ev k p high.F = ev (k+1) p low.F := by
  have h : high.n k = low.n (k+1) := (scale_succ k).symm
  simp only [Level.F, map_mul, ev_ex, evA, Level.g, Level.C, Level.c, Level.S,
    Level.l, Level.u, Level.θ, Level.η, Level.om, Level.lmd, Level.T, Level.s,
    Level.q, Level.ξ, Level.N, Level.B, Level.m, map_add, map_sub, map_pow, map_one,
    map_ofNat, ev_cs, ev_sn, ev_th, ev_atn, ev_rec, Level.ev_np, Level.ev_ni, ev_M,
    ev_L, ev_z, ev_x, ev_rc, h]

lemma unweight (f : SM) (p : E4) (k : ℕ) :
    ev k p f = ev 0 p (ex weight) * ev k p (ex (-weight) * f) := by
  rw [map_mul, ev_ex, ev_ex, map_neg, evWeight, evWeight, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]

lemma sum_f {f : SM} (hf : Tiny allP (ex (-weight) * f)) (K : ℕ) (p : E4) :
    Summable fun i ↦ ev (K+i) p f := by
  have h := (hf.summable K p).mul_left (ev 0 p (ex weight))
  exact h.congr fun _ ↦ (unweight _ _ _).symm

lemma smooth_tail {f : SM} (hf : Tiny allP (ex (-weight) * f)) (K : ℕ) :
    ContDiff ℝ ∞ (tail K f) := by
  have he : tail K f = (ex weight).val 0 * tail K (ex (-weight) * f) := by
    funext p
    rw [Pi.mul_apply, tail, tail, ← tsum_mul_left]
    exact tsum_congr fun _ ↦ unweight _ _ _
  rw [he]
  exact (smooth _ _).mul (hf.series K).1

lemma splitTail {f : SM} {K : ℕ} {p : E4} (h : Summable fun i ↦ ev (K+i) p f) :
    tail K f p = ev K p f + tail (K+1) f p := by
  rw [tail, h.tsum_eq_zero_add, add_zero, tail]
  congr 1
  apply tsum_congr
  intro i
  rw [show K + (i + 1) = K + 1 + i by omega]

lemma jneg (k : ℕ) {p : E4} (h : p 1 ≤ 0) : j k p < 16/100 := by
  rw [j, loc, div_lt_iff₀ (wid_pos _)]
  have hs : 0 ≤ scale k := zero_le_one.trans (scale_one k)
  exact lt_of_lt_of_le (by linarith [mul_nonpos_of_nonneg_of_nonpos hs h])
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16/100) (wid_pos _).le)

lemma jstep {k : ℕ} {p : E4} (h : 16/100 ≤ j k p) : 31/100 < j (k+1) p := by
  rw [j, loc, le_div_iff₀ (wid_pos _)] at h
  rw [j, loc, scale_succ, lt_div_iff₀ (wid_pos _)]
  have hs : 0 < scale k := zero_lt_one.trans_le (scale_one k)
  have hw : wid ((p 0 + p 2) / (2*scale k)^2) ≤ wid ((p 0 + p 2) / scale k^2) := by
    apply wid_mono
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hs.le (by linarith) _) _)
  linarith [wid_pos ((p 0 + p 2)/scale k^2)]

lemma select (K : ℕ) {p : E4} (hp : 0 < p 1) :
    ∃ k ≥ K, 31/100 < j (k+1) p ∧ ∀ i ∈ Finset.Ico K k, j i p < 16/100 := by
  have h : ∃ k, K ≤ k ∧ 16/100 ≤ j k p := by
    obtain ⟨N,hN⟩ := exists_nat_gt ((1/2 + 16/100 * wid (p 0+p 2)) / p 1)
    let k := max K N
    refine ⟨k, le_max_left _ _, ?_⟩
    have hs := scale_one k
    have hk := (Nat.cast_le.mpr (le_max_right K N) : (N:ℝ) ≤ k).trans (scaleK k)
    have hw : wid ((p 0+p 2)/scale k^2) ≤ wid (p 0+p 2) := by
      apply wid_mono
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hs))
    rw [j, loc, le_div_iff₀ (wid_pos _)]
    linarith [(div_lt_iff₀ hp).mp (hN.trans_le hk)]
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, jstep (Nat.find_spec h).2, fun i hi ↦ ?_⟩
  exact lt_of_not_ge fun l ↦ Nat.find_min h (Finset.mem_Ico.mp hi).2
    ⟨(Finset.mem_Ico.mp hi).1,l⟩

namespace Patch

variable (w : Patch)

def global (K : ℕ) (p : E4) := ev K p low.F + tail K w.inc p

lemma sg (K : ℕ) : ContDiff ℝ ∞ (w.global K) :=
  (smooth low.F K).add (smooth_tail w.tinyInc K)

lemma shift {i : ℕ} {p : E4} (h : j i p < 16/100) :
    w.global i p = w.global (i+1) p ∧ tail i w.V p = tail (i+1) w.V p := by
  obtain ⟨hu,hv⟩ := w.pref h
  constructor
  · rw [global, global, splitTail (sum_f w.tinyInc i p), inc, map_sub, hu, shiftF]
    ring
  · rw [splitTail (w.hV.summable i p), hv, zero_add]

lemma tsum_zero_aux {g : ℕ → ℝ} (h : ∀ i, g i = 0) : ∑' i, g i = 0 := by
  rw [funext h]
  simp

lemma endpt {i : ℕ} {p : E4} (h : 31/100 < j i p) :
    tail i w.inc p = 0 ∧ tail i w.V p = 0 := by
  have h1 (l : ℕ) : 31/100 < j (i+l) p := by
    induction l with
    | zero => exact h
    | succ l ih => exact jstep (by linarith : 16/100 ≤ j (i+l) p)
  constructor
  · unfold tail
    apply tsum_zero_aux
    intro l
    rw [inc, map_sub, (w.suff (h1 l)).1, sub_self]
  · unfold tail
    exact tsum_zero_aux fun l ↦ (w.suff (h1 l)).2

lemma vanish (K : ℕ) (p : E4) (h : p 1 ≤ 0) : w.global K p = 0 := by
  have he : tail K w.inc p = tail (K+1) low.F p - tail K low.F p := by
    rw [tail, tail, tail, ← (sum_f (decay low) (K+1) p).tsum_sub (sum_f (decay low) K p)]
    apply tsum_congr
    intro l
    rw [inc, map_sub, (w.pref (jneg (K+l) h)).1, shiftF]
    rw [show K + l + 1 = K + 1 + l by omega]
  rw [global, he, splitTail (sum_f (decay low) K p)]
  ring

end Patch
end HalfWave

noncomputable section

namespace HalfWave

open OMA.S_mo_513356 Filter
open scoped Topology ContDiff

lemma wave_near {p : E4} {f g : E4 → ℝ} (h : f =ᶠ[𝓝 p] g) : waveOp f p = waveOp g p := by
  have e (i : Fin 4) : pderiv i f =ᶠ[𝓝 p] pderiv i g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
    rw [pderiv, pderiv, hq]
  have l (i : Fin 4) : pderiv i (pderiv i f) p = pderiv i (pderiv i g) p := by
    change fderiv ℝ (pderiv i f) p (EuclideanSpace.single i 1) =
      fderiv ℝ (pderiv i g) p (EuclideanSpace.single i 1)
    rw [(e i).fderiv_eq]
  unfold waveOp
  rw [l 0, l 1, l 2, l 3]

lemma cont_wave (f : E4 → ℝ) (h : ContDiff ℝ ∞ f) : Continuous (waveOp f) := by
  let F : SM := ⟨fun _ ↦ f, fun _ ↦ h⟩
  exact (smooth (wave F) 0).continuous

lemma vanishing_wave (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (h : ∀ p : E4, p 1 ≤ 0 → f p = 0) (p : E4) (hp : p 1 ≤ 0) : waveOp f p = 0 := by
  let πx := EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1
  have ho : IsOpenMap πx := by
    apply πx.isOpenMap
    intro y
    refine ⟨EuclideanSpace.single 1 y, ?_⟩
    change (EuclideanSpace.single 1 y : E4) 1 = y
    rw [PiLp.single_apply, if_pos rfl]
  have he : Set.EqOn (waveOp f) (fun _ ↦ 0) (πx ⁻¹' Set.Iio 0) := by
    intro q hq
    have hn : f =ᶠ[𝓝 q] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(πx.continuous.continuousAt (x := q)).eventually
        (gt_mem_nhds (show πx q < 0 from hq))] with r hr
      exact h r (le_of_lt hr)
    rw [wave_near hn]
    have e (i : Fin 4) : pderiv i (fun _ ↦ 0) = fun _ ↦ 0 := by
      funext y
      simp [pderiv]
    simp [waveOp, e]
  have hc := he.closure (cont_wave _ hf) continuous_const
  rw [← ho.preimage_closure_eq_closure_preimage πx.continuous, closure_Iio] at hc
  exact hc hp

lemma nonzero (k : ℕ) : ∃ p, 31/100 < j k p ∧ ev k p low.F ≠ 0 := by
  let p : E4 := EuclideanSpace.single 1 2
  have h0 : p 0 = 0 := by simp +decide [p]
  have h1 : p 1 = 2 := by simp [p]
  have h2 : p 2 = 0 := by simp +decide [p]
  have h3 : p 3 = 0 := by simp +decide [p]
  refine ⟨p, ?_, ?_⟩
  · rw [j, loc, h0, h1, h2, zero_add, zero_div, lt_div_iff₀ (wid_pos _)]
    have h := wid_le 0
    rw [abs_zero] at h
    linarith [scale_one k]
  · have h : ev k p low.θ = 0 := by
      simp only [Level.θ, Level.T, map_add, map_sub, map_mul, ev_atn, ev_L, ev_M,
        h0, h2, sub_zero, add_zero, mul_zero, zero_mul, Real.arctan_zero]
    have e : ev k p low.η = 0 := by rw [Level.η, map_mul, ev_z, h3, mul_zero]
    rw [Level.F, map_mul]
    apply mul_ne_zero (ex_ne _ _ _)
    simp only [Level.g, Level.C, Level.c, Level.S, Level.l, map_sub, map_mul,
      ev_sn, ev_cs, h, e, Real.cos_zero, Real.sin_zero, zero_mul, one_mul, sub_zero, ne_eq,
      one_ne_zero, not_false_eq_true]

namespace Patch
variable (w : Patch)

lemma local_point (K k : ℕ) (hk : K ≤ k) (p : E4)
    (hs : 31/100 < j (k+1) p) (hp : ∀ i ∈ Finset.Ico K k, j i p < 16/100) :
    w.global K p = ev k p w.sol ∧ tail K w.V p = ev k p w.V := by
  have h (l : ℕ) (hl : K ≤ l) (hl' : l ≤ k) :
      w.global K p = w.global l p ∧ tail K w.V p = tail l w.V p := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ l hl ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨c,e⟩ := w.shift (hp l (Finset.mem_Ico.mpr ⟨hl,hl'⟩))
      exact ⟨a.trans c, b.trans e⟩
  obtain ⟨a,b⟩ := h k hk le_rfl
  obtain ⟨c,e⟩ := w.endpt hs
  rw [a, b, global, splitTail (sum_f w.tinyInc k p), splitTail (w.hV.summable k p),
    c, e, inc, map_sub, add_zero, add_zero]
  exact ⟨by ring, rfl⟩

lemma equation (p : E4) : waveOp (w.global w.K) p + tail w.K w.V p * w.global w.K p = 0 := by
  rcases le_or_gt (p 1) 0 with hp | hp
  · rw [vanishing_wave _ (w.sg _) (w.vanish _) p hp, w.vanish _ p hp, mul_zero, add_zero]
  obtain ⟨k, hk, hs, he⟩ := select w.K hp
  have hl : ∀ᶠ q in 𝓝 p, ∀ i ∈ Finset.Ico w.K k, j i q < 16/100 :=
    (eventually_all_finset _).mpr fun i hi ↦ (cont_j i).continuousAt.eventually
      (gt_mem_nhds (he i hi))
  have hu : w.global w.K =ᶠ[𝓝 p] w.sol.val k := by
    filter_upwards [hl, (cont_j (k+1)).continuousAt.eventually (lt_mem_nhds hs)] with q h1 h2
    exact (w.local_point _ _ hk q h2 h1).1
  rw [wave_near hu, (w.local_point _ _ hk p hs he).2, hu.eq_of_nhds]
  exact w.he k hk p

include w in
lemma witness : ∃ V u : E4 → ℝ, ContDiff ℝ ∞ V ∧
    (∀ m : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ m V p‖ ≤ C) ∧
    ContDiff ℝ ∞ u ∧ (∀ p : E4, p 1 ≤ 0 → u p = 0) ∧
    (∀ p, waveOp u p + V p * u p = 0) ∧ ∃ p, u p ≠ 0 := by
  obtain ⟨p,hp,hn⟩ := nonzero w.K
  obtain ⟨hv,hb⟩ := w.hV.series w.K
  refine ⟨tail w.K w.V, w.global w.K, hv, hb, w.sg _, w.vanish _, w.equation, p, ?_⟩
  rw [global, (w.endpt hp).1, add_zero]
  exact hn

end Patch
end HalfWave

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513356.main) := by
  intro h
  obtain ⟨w⟩ := HalfWave.patched
  obtain ⟨V,u,hV,hb,hu,hz,he,p,hp⟩ := w.witness
  exact hp (h V u hV hb hu hz he p)
