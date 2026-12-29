import OMAStatements.S_oeis_a372527
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
open OMA.S_oeis_a372527 PowerSeries
open scoped Classical

-- A zero constant term lets us truncate substitution to a finite sum.
lemma comp {R : Type*} [CommRing R] {g : PowerSeries R}
    (h : constantCoeff g = 0) (f : PowerSeries R) (n : ℕ) :
    coeff n (subst g f) = ∑ k ∈ Finset.range (n+1), coeff k f * coeff n (g^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.coe_range,Set.mem_Iio]
  by_contra p
  exact hk (by rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h) k) n (by omega),mul_zero])

abbrev R := PowerSeries (ZMod 4)
noncomputable def S (f : R) := subst ((X*f)^2) f

-- As the argument has order at least two, agreement below degree n
-- gives agreement through degree n after substitution.
lemma improve {n : ℕ} (p : 0<n) {f g : R} (h : X^n ∣ f-g) :
    X^(n+1) ∣ S f - S g := by
  have t : X^(n+1) ∣ (X*f)^2 - (X*g)^2 := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ 2)
    rw [← mul_sub,pow_succ']
    exact mul_dvd_mul (dvd_refl _) h
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub,sub_eq_zero,S,S,comp (by simp),comp (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a := X_pow_dvd_iff.mp (t.trans (sub_dvd_pow_sub_pow _ _ j)) i hi
  rw [map_sub,sub_eq_zero] at a
  rw [a]
  by_cases b : j<n
  · rw [sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp h j b : coeff j f - coeff j g = 0)]
  rw [← pow_mul,mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero,mul_zero]

lemma unique {f g : R} (a : constantCoeff f = 1) (b : constantCoeff g = 1)
    (e : f*(S f-2*X)=1) (r : g*(S g-2*X)=1) : f=g := by
  have d (n : ℕ) : X^(n+1) ∣ f-g := by
    induction n with
    | zero => rw [pow_one,X_dvd_iff,map_sub,a,b,sub_self]
    | succ n ih =>
      rw [show f-g = -(f*g)*(S f-S g) by linear_combination g*e - f*r]
      exact dvd_mul_of_dvd_right (improve (by omega) ih) _
  ext n
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp (d n) n (by omega))

def dyadic (n : ℕ) := ∃ k : ℕ, n=2^k
noncomputable def D : R := mk fun n => if dyadic n then 1 else 0
noncomputable abbrev E := expand (R:=ZMod 4) 2 (by decide)
lemma recur : D = X + E D := by
  ext n
  rw [map_add,coeff_X,E,coeff_expand,D,coeff_mk,coeff_mk]
  have h : dyadic n ↔ n=1 ∨ 2∣n ∧ dyadic (n/2) := by
    constructor
    · rintro ⟨_|k,e⟩
      · exact .inl e
      rw [pow_succ] at e
      exact .inr ⟨by omega,k,by omega⟩
    rintro (e|⟨a,k,e⟩)
    · exact ⟨0,e⟩
    exact ⟨k+1,by rw [pow_succ]; omega⟩
  by_cases e : n = 1
  · subst n; simp [h]
  by_cases p : 2∣n <;> simp [h,e,p]

lemma four : (4:R) = 0 := by
  rw [show (4:R)=C 4 from rfl,show (4:ZMod 4)=0 by decide,map_zero]

lemma model : (1+2*D)*(S (1+2*D)-2*X)=1 := by
  have s : (1+2*D)^2=1 := by linear_combination (D+D^2)*four
  have u : S (1+2*D) = 1+2*E D := by
    rw [S,mul_pow,s,mul_one,← expand_apply 2 (by decide),map_add,map_one,map_mul,map_ofNat]
  rw [u]
  linear_combination 2*recur + (E D + D*(E D-X))*four

theorem OMA.solution : type_of% @OMA.S_oeis_a372527.main := by
  intro A z o e n hn
  have c : compPS A (A^2) = subst (A^2) A := by
    ext i
    rw [compPS,coeff_mk,comp (by simp [z])]
  rw [c] at e
  obtain ⟨u,rfl⟩ := X_dvd_iff.mpr z
  rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff] at o
  have h := HasSubst.of_constantCoeff_zero' (by simp : constantCoeff ((X*u)^2)=0)
  rw [subst_mul h,subst_X h] at e
  have eq : u * subst ((X*u)^2) u * (1-2*(X*u))=1 := by
    have un : u≠0 := by intro p; rw [p,map_zero] at o; exact zero_ne_one o
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) un : X^2*u≠0)
    linear_combination e
  let φ := Int.castRingHom (ZMod 4)
  let f := PowerSeries.map φ u
  have k : f*S f*(1-2*(X*f))=1 := by
    have v := congrArg (PowerSeries.map φ) eq
    have m : PowerSeries.map φ (subst ((X*u)^2) u) =
        subst (PowerSeries.map φ ((X*u)^2)) f := map_subst h u
    simpa only [map_mul,map_one,map_sub,map_ofNat,map_X,map_pow,m,f,S] using v
  have y : f = 1+2*D := by
    apply unique _ _ _ model
    · rw [← coeff_zero_eq_constantCoeff_apply]; simp [f,coeff_map,o]
    · have d : constantCoeff D = 0 := by
        have p : ¬ dyadic 0 := by rintro ⟨i,h⟩; have := Nat.two_pow_pos i; omega
        rw [D,constantCoeff_mk,if_neg p]
      simp [d]
    linear_combination (1+2*(X*f))*k + (X^2*f^3*S f)*four
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [coeff_succ_X_mul]
  change coeff m f = _
  rw [y,show (2:R)=C 2 from rfl,map_add,coeff_one,if_neg (by omega),zero_add,coeff_C_mul,D,coeff_mk]
  have q : (∃ i : ℕ, m+1=2^i+1) ↔ dyadic m := by simp [dyadic]
  by_cases h : dyadic m
  · rw [if_pos h,if_pos (q.mpr h),mul_one]
  rw [if_neg h,if_neg (mt q.mp h),mul_zero]
