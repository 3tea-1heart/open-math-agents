import OMAReductions.R_arxiv_1801_04770_R2
import Mathlib

/-!
# Exact ideal orders for even exponents on an odd twist

The second Chebyshev trace identity gives a common squarefree
part. On an odd twist with exponent e = 8, 10 or 12, a single
solution forces the class of (a,2+u√(-2d)) to have order 2e.
For an even twist the parity condition yields the normalized
equation at a coefficient congruent to 7 modulo 8.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383439
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383195
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26547 (by @yuka30240)
namespace OMA.R_arxiv_1801_04770_R2_H1_R3

open scoped nonZeroDivisors

section Ideals
open Ideal
variable {R : Type} [CommRing R]

lemma mem_first (a b : R) : a ∈ Ideal.span ({a,b} : Set R) :=
  Ideal.subset_span (by simp)

lemma mem_second (a b : R) : b ∈ Ideal.span ({a,b} : Set R) :=
  Ideal.subset_span (by simp)

lemma pair_upper (a b x : R) :
    Ideal.span {a,x} * Ideal.span {b,x} ≤ Ideal.span ({a*b,x} : Set R) := by
  rw [Ideal.mul_le]
  intro s hs t ht
  obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hs
  obtain ⟨m,n,rfl⟩ := Ideal.mem_span_pair.mp ht
  exact Ideal.mem_span_pair.mpr ⟨i*m,i*n*a+j*m*b+j*n*x,by ring⟩

lemma combine {J : Ideal R} {a b x : R} (hs : IsCoprime a b)
    (ha : a*x ∈ J) (hb : b*x ∈ J) : x ∈ J := by
  obtain ⟨i,j,h⟩ := hs
  have he := J.add_mem (J.mul_mem_left i ha) (J.mul_mem_left j hb)
  rwa [← mul_assoc,← mul_assoc,← add_mul,h,one_mul] at he

lemma odd_part {p : ℕ} {a x y : R} (h : IsCoprime a 2)
    (hs : x+y=4) (hn : x*y=2*a^p) (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ p) :
    (Ideal.span ({a,x} : Set R))^j = Ideal.span {a^j,x} := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj₀ : j = 0
    · simp [hj₀]
    rw [pow_succ,ih (by omega) (by omega),pow_succ]
    refine le_antisymm (pair_upper _ _ _) ?_
    rw [Ideal.span_insert,sup_le_iff]
    let J : Ideal R := Ideal.span {a^j,x} * Ideal.span {a,x}
    have ha : a^j*a ∈ J := Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)
    have hx : x*x ∈ J := Ideal.mul_mem_mul (mem_second _ _) (mem_second _ _)
    have hxa : a*x ∈ J := by
      rw [mul_comm]
      exact Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
    have hpow : a^p ∈ J := by
      obtain ⟨k,hk⟩ := pow_dvd_pow a hu
      rw [hk,pow_succ]
      exact J.mul_mem_right _ ha
    have h₄ : (4:R)*x ∈ J := by
      have hEq : (4:R)*x = x*x+2*a^p := by rw [← hn,← hs]; ring
      rw [hEq]
      exact J.add_mem hx (J.mul_mem_left 2 hpow)
    have hcop : IsCoprime a (4:R) := by
      convert (show IsCoprime a ((2:R)^2) from h.pow_right) using 1
      norm_num
    exact ⟨(Ideal.span_singleton_le_iff_mem J).mpr ha,
      (Ideal.span_singleton_le_iff_mem J).mpr (combine hcop hxa h₄)⟩


lemma above_two {a x y : R} (hc : IsCoprime a 2)
    (hs : x+y=4) (hn : x*y=2*a) :
    (Ideal.span ({2,x} : Set R))^2 = Ideal.span {2} := by
  let P : Ideal R := Ideal.span {2,x}
  have hx : x ∈ P := mem_second _ _
  have h2 : (2:R) ∈ P := mem_first _ _
  rw [sq]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro i hi j hj
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hi
    obtain ⟨t,u,rfl⟩ := Ideal.mem_span_pair.mp hj
    apply Ideal.mem_span_singleton.mpr
    have hx' : x*x=4*x-2*a := by rw [← hn,← hs];ring
    refine ⟨2*r*t+r*u*x+s*t*x+s*u*(2*x-a),?_⟩
    linear_combination (s*u)*hx'
  apply (Ideal.span_singleton_le_iff_mem (P*P)).mpr
  have hy : y ∈ P := by
    rw [show y=(2:R)*2-x by rw [show (2:R)*2=4 by norm_num,←hs];ring]
    exact P.sub_mem (P.mul_mem_left 2 h2) hx
  have ha : a*2 ∈ P*P := by
    rw [mul_comm a 2,← hn]
    exact Ideal.mul_mem_mul hx hy
  exact combine hc ha (Ideal.mul_mem_mul h2 h2)

lemma strand {a x y : R} (hc : IsCoprime a 2)
    (hn : x*y=2*a) :
    Ideal.span ({2,x} : Set R) * Ideal.span {a,x} = Ideal.span {x} := by
  let J : Ideal R := Ideal.span {2,x} * Ideal.span {a,x}
  refine le_antisymm ((pair_upper _ _ _).trans ?_) ?_
  · rw [(Ideal.span_pair_eq_span_right_iff_dvd).mpr (show x ∣ 2*a from ⟨y,hn.symm⟩)]
  apply (Ideal.span_singleton_le_iff_mem J).mpr
  have ha : a*x ∈ J := by
    rw [mul_comm]
    exact Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
  exact combine hc ha (Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _))

variable [IsDomain R]

lemma principal_cancel {I J : Ideal R} {x : R} (hx : x ≠ 0)
    (h : I*J = Ideal.span {x}) (hi : ∃ a, I = Ideal.span {a}) :
    ∃ b, J = Ideal.span {b} := by
  obtain ⟨a,rfl⟩ := hi
  have hm : x ∈ Ideal.span {a} * J := by rw [h]; exact Ideal.subset_span (by simp)
  obtain ⟨b,_,hb⟩ := Ideal.mem_span_singleton_mul.mp hm
  have ha : a ≠ 0 := fun e => hx (by rw [← hb,e,zero_mul])
  refine ⟨b,(Ideal.span_singleton_mul_right_inj ha).mp ?_⟩
  rw [h,Ideal.span_singleton_mul_span_singleton,hb]

lemma double_strand {P I : Ideal R} {x : R} {e : ℕ} (hx : x ≠ 0)
    (h2 : (2:R) ≠ 0) (hP : P^2 = Ideal.span {2}) (h : P*I^e = Ideal.span {x}) :
    ∃ z : R, z ≠ 0 ∧ I^(2*e) = Ideal.span {z} := by
  have hh : Ideal.span {2} * I^(2*e) = Ideal.span {x^2} := by
    rw [← hP,Nat.mul_comm 2 e,pow_mul,← mul_pow,h,Ideal.span_singleton_pow]
  have hm : x^2 ∈ Ideal.span {2} * I^(2*e) := by
    rw [hh]; exact Ideal.subset_span (by simp)
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hm
  refine ⟨z,fun e => (pow_ne_zero 2 hx) (by rw [← hz,e,mul_zero]),
    (Ideal.span_singleton_mul_right_inj h2).mp ?_⟩
  rw [hh,Ideal.span_singleton_mul_span_singleton,hz]

/-- The nonzero principal power supplies invertibility. -/
theorem order_witness {I : Ideal R} {n : ℕ} (hn : n ≠ 0)
    (hz : ∃ z : R, z ≠ 0 ∧ I^n = Ideal.span {z}) :
    ∃ g : ClassGroup R, orderOf g ∣ n ∧
      ∀ k : ℕ, orderOf g ∣ k ↔ ∃ b : R, b ≠ 0 ∧ I^k = Ideal.span {b} := by
  obtain ⟨z,hz,he⟩ := hz
  have hu : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    apply (isUnit_pow_iff hn).mp
    rw [← FractionalIdeal.coeIdeal_pow,he]
    exact IsUnit.of_mul_eq_one _ (FractionalIdeal.coe_ideal_span_singleton_mul_inv
      (FractionRing R) hz)
  let U := hu.unit
  have hU : (U : FractionalIdeal R⁰ (FractionRing R)) = I := hu.unit_spec
  let g := ClassGroup.mk (FractionRing R) U
  have h (k : ℕ) : orderOf g ∣ k ↔ ∃ b : R, b ≠ 0 ∧ I^k = Ideal.span {b} := by
    have hk : (↑(U^k) : FractionalIdeal R⁰ (FractionRing R)) = ↑(I^k) := by
      rw [Units.val_pow_eq_pow_val,hU,FractionalIdeal.coeIdeal_pow]
    unfold g
    rw [orderOf_dvd_iff_pow_eq_one,← map_pow]
    exact ClassGroup.mk_eq_one_of_coe_ideal hk
  exact ⟨g,(h n).mpr ⟨z,hz,he⟩,h⟩

/-- A principal power at exponent 2k with e=k(2m+1) makes
P I^k principal. This supplies an element root up to association. -/
lemma principal_descent {P I : Ideal R} {x : R} {k m e : ℕ} (hx : x ≠ 0)
    (hP : P^2 = Ideal.span {2}) (h : P*I^e = Ideal.span {x})
    (he : e=k*(2*m+1)) (hi : ∃ y, I^(2*k) = Ideal.span {y}) :
    ∃ b : R, Associated (b^(2*m+1)) (2^m*x) := by
  have ht : (I^(2*k))^m * (P*I^k) = Ideal.span {x} := by
    rw [← pow_mul,← h,he,show k*(2*m+1)=2*k*m+k by ring,pow_add]
    exact mul_left_comm _ _ _
  have hm : ∃ y, (I^(2*k))^m = Ideal.span {y} := by
    obtain ⟨y,hy⟩ := hi
    exact ⟨y^m,by rw [hy,Ideal.span_singleton_pow]⟩
  obtain ⟨b,hb⟩ := principal_cancel hx ht hm
  refine ⟨b,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow,← hb,mul_pow,← pow_mul,← he,pow_succ,
    pow_mul,hP,mul_assoc,h,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

end Ideals

section Roots
open Zsqrtd

lemma neg_domain {D : ℤ} (hD : D < 0) : IsDomain (Zsqrtd D) := by
  have : NoZeroDivisors (Zsqrtd D) := by
    constructor
    intro x y h
    have hn := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff hD,Zsqrtd.norm_eq_zero_iff hD] at hn
    exact hn
  exact NoZeroDivisors.to_isDomain _

lemma sign_unit {D : ℤ} (hD : D ≤ -2) (u : (Zsqrtd D)ˣ) :
    (u : Zsqrtd D) = 1 ∨ (u : Zsqrtd D) = -1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by omega : D ≤ 0) (u : Zsqrtd D)).mpr u.isUnit
  let w : Zsqrtd D := u
  change w.re*w.re-D*w.im*w.im = 1 at h
  have h0 : w.im = 0 := by
    by_contra hne
    have h1 : 1 ≤ w.im^2 := by have := sq_pos_of_ne_zero hne;omega
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg w.im),sq_nonneg w.re]
  rw [h0] at h
  have h2 : w.re^2 = 1^2 := by linarith
  change w=1 ∨ w = -1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hr|hr
  · left;ext <;> simp [hr,h0]
  · right;ext <;> simp [hr,h0]

lemma norm_pow_int {D : ℤ} (a : Zsqrtd D) (m : ℕ) : (a^m).norm = a.norm^m :=
  map_pow (Zsqrtd.normMonoidHom (d:=D)) a m

end Roots
section Normalize
open Zsqrtd

lemma im_dvd_pow {D : ℤ} (v : Zsqrtd D) {t : ℤ} (ht : t ∣ v.im) (n : ℕ) :
    t ∣ (v^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_left ih _)

/-- The real part of a root must be ±2. After dividing its square by
two, all imaginary parts of the new powers retain the needed factor. -/
lemma root_real {d a m y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (b : Zsqrtd (-(2*(d:ℤ))))
    (hb : b^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(y:ℤ)⟩)
    (hn : b.norm=2*(a:ℤ)) : b.re=2 ∨ b.re= -2 := by
  let D := -(2*(d:ℤ))
  have h2 : (2:ℤ) ∣ b.re := by
    have hh : (2:ℤ) ∣ b.re^2 := by
      refine ⟨(a:ℤ)-d*b.im*b.im,?_⟩
      rw [Zsqrtd.norm_def] at hn
      linarith only [hn]
    exact (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow hh
  obtain ⟨t,ht⟩ := h2
  let γ : Zsqrtd D := ⟨2*t^2-(d:ℤ)*b.im^2,2*t*b.im⟩
  let z : Zsqrtd D := ⟨2,(y:ℤ)⟩
  have hγ : b^2 = (2:Zsqrtd D)*γ := by
    ext <;> simp [sq,ht,γ,D] <;> ring
  have he : γ^m*b = z := by
    apply mul_left_cancel₀ (show (2:Zsqrtd D)^m ≠ 0 by
      apply pow_ne_zero
      intro h
      have hh := congrArg Zsqrtd.re h
      norm_num at hh)
    rw [pow_succ,pow_mul,hγ,mul_pow,Int.cast_pow] at hb
    rw [← mul_assoc]
    simpa only [Int.cast_ofNat] using hb
  have hd : t ∣ γ.im := dvd_mul_of_dvd_left (dvd_mul_left t 2) _
  obtain ⟨q,hq⟩ := im_dvd_pow γ hd m
  have hh := congrArg Zsqrtd.re he
  rw [Zsqrtd.re_mul,ht,hq] at hh
  have hu : t ∣ 1 := by
    refine ⟨(γ^m).re-(d:ℤ)*q*b.im,?_⟩
    change _ = (2:ℤ) at hh
    dsimp only [D] at hh
    linarith only [hh]
  rcases Int.isUnit_eq_one_or (isUnit_iff_dvd_one.mpr hu) with ht'|ht' <;> omega

end Normalize


section Expansion
open Finset Zsqrtd

lemma re_range {D : ℤ} (n : ℕ) (f : ℕ → Zsqrtd D) :
    (∑ j ∈ range n, f j).re = ∑ j ∈ range n, (f j).re := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,Zsqrtd.re_add,ih]

lemma just_odd (f : ℕ → ℤ) (m : ℕ) (hz : ∀ i ≤ m, f (2*i)=0) :
    (∑ i ∈ range (2*m+1+1), f i) = ∑ j ∈ range (m+1), f (2*j+1) := by
  induction m with
  | zero =>
    rw [sum_range_succ,sum_range_succ,hz 0 (by omega)]
    simp
  | succ m ih =>
    rw [show 2*(m+1)+1+1=2*m+1+1+1+1 by omega,sum_range_succ,
      sum_range_succ,ih (fun i hi => hz i (by omega)),sum_range_succ (fun j => f (2*j+1)) (m+1)]
    rw [show 2*m+1+1=2*(m+1) by omega,hz (m+1) le_rfl,add_zero]
    rw [show 2*(m+1)+1=2*m+3 by omega]

lemma imaginary_square {D : ℤ} (s : ℤ) (k : ℕ) :
    (⟨0,s⟩ : Zsqrtd D)^(2*k) = (((D*s^2)^k : ℤ) : Zsqrtd D) := by
  have h : (⟨0,s⟩ : Zsqrtd D)^2 = ((D*s^2:ℤ) : Zsqrtd D) := by
    ext <;> simp [sq]
    ring
  rw [pow_mul,h,Int.cast_pow]

lemma expansion (d : ℕ) (s : ℤ) (m : ℕ) :
    ((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re =
      (2:ℤ)^(m+1) * ∑ j ∈ range (m+1),
        ((2*m+1).choose (2*j+1):ℤ) * 2^j * (-(d:ℤ)*s^2)^(m-j) := by
  let D := -(2*(d:ℤ))
  let w : Zsqrtd D := ⟨0,s⟩
  let g := fun k : ℕ => (((2:ℤ):Zsqrtd D)^k * w^(2*m+1-k) *
    ((2*m+1).choose k:ℕ)).re
  have hz (i : ℕ) (hi : i ≤ m) : g (2*i) = 0 := by
    dsimp only [g,w]
    rw [show 2*m+1-2*i=2*(m-i)+1 by omega,pow_succ (⟨0,s⟩ : Zsqrtd D),
      imaginary_square,← Int.cast_pow]
    simp only [re_mul,im_mul,re_intCast,im_intCast,re_natCast,im_natCast]
    ring
  have first : (⟨2,s⟩ : Zsqrtd D) = ((2:ℤ):Zsqrtd D)+w := by ext <;> simp [w]
  change ((⟨2,s⟩ : Zsqrtd D)^(2*m+1)).re = _
  rw [first,add_pow,re_range]
  change ∑ i ∈ range (2*m+1+1), g i = _
  rw [just_odd g m hz,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  dsimp only [g,w]
  rw [show 2*m+1-(2*j+1)=2*(m-j) by omega,imaginary_square,← Int.cast_pow]
  simp only [re_mul,im_mul,re_intCast,im_intCast,re_natCast,im_natCast,
    zero_mul,mul_zero,add_zero]
  rw [show D*s^2=2*(-(d:ℤ)*s^2) by unfold D;ring,mul_pow]
  have h : (2:ℤ)^(2*j+1)*2^(m-j) = 2^(m+1)*2^j := by
    rw [← pow_add,← pow_add,show 2*j+1+(m-j)=m+1+j by omega]
  rw [← mul_assoc,h]
  ring

lemma normalized_sign {d m a y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (b : Zsqrtd (-(2*(d:ℤ))))
    (hb : b^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(y:ℤ)⟩)
    (hn : b.norm=2*(a:ℤ)) :
    let F := ∑ j ∈ range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    F=1 ∨ F= -1 := by
  have hr := root_real b hb hn
  have he : ∃ s : ℤ, (2:ℤ)-a = -(d:ℤ)*s^2 ∧
      (((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re = 2^(m+1) ∨
       ((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re = -(2^(m+1))) := by
    have h := congrArg Zsqrtd.re hb
    rw [Zsqrtd.re_smul] at h
    change (b^(2*m+1)).re = (2:ℤ)^m*2 at h
    rw [← pow_succ] at h
    rw [Zsqrtd.norm_def] at hn
    rcases hr with hr|hr
    · refine ⟨b.im,?_,Or.inl ?_⟩
      · rw [hr] at hn;linarith only [hn]
      · rw [show (⟨2,b.im⟩ : Zsqrtd (-(2*(d:ℤ))))=b by ext <;> simp [hr],h]
    · refine ⟨-b.im,?_,Or.inr ?_⟩
      · rw [hr] at hn;linarith only [hn]
      · rw [show (⟨2,-b.im⟩ : Zsqrtd (-(2*(d:ℤ))))= -b by ext <;> simp [hr],
          (odd_two_mul_add_one m).neg_pow,re_neg,h]
  obtain ⟨s,hs,he⟩ := he
  rw [expansion] at he
  dsimp only
  rw [hs]
  rcases he with he|he
  · left
    apply mul_left_cancel₀ (show (2:ℤ)^(m+1) ≠ 0 by positivity)
    rw [mul_one]
    exact he
  · right
    apply mul_left_cancel₀ (show (2:ℤ)^(m+1) ≠ 0 by positivity)
    rw [mul_neg_one]
    exact he

end Expansion


section Order
open Zsqrtd

lemma associated_sign {d a m y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d)
    (hα : (⟨2,(y:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*(a:ℤ)^(2*m+1))
    (hex : ∃ b : Zsqrtd (-(2*(d:ℤ))), Associated (b^(2*m+1)) (2^m*⟨2,(y:ℤ)⟩)) :
    let F := ∑ j ∈ Finset.range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    F=1 ∨ F= -1 := by
  let p := 2*m+1
  have hm : p=2*m+1 := rfl
  let D := -(2*(d:ℤ))
  let α : Zsqrtd D := ⟨2,y⟩
  have hD : D ≤ -2 := by unfold D;omega
  change α.norm=2*(a:ℤ)^p at hα
  let z : Zsqrtd D := 2^m*α
  have hzn : z.norm = (2*(a:ℤ))^p := by
    have h2 : (2:Zsqrtd D).norm=4 := by norm_num [Zsqrtd.norm_def]
    rw [show z=2^m*α from rfl,Zsqrtd.norm_mul,norm_pow_int,h2,hα,mul_pow]
    rw [show (4:ℤ)=2^2 by norm_num,← pow_mul,hm,pow_succ (2:ℤ)]
    ring
  change ∃ b : Zsqrtd D, Associated (b^p) z at hex
  obtain ⟨b,u,hu⟩ := hex
  have ho : Odd p := ⟨m,hm⟩
  have hn' : b.norm=2*(a:ℤ) := by
    apply (show Odd p from ho).pow_injective
    change b.norm^p = (2*(a:ℤ))^p
    rw [← norm_pow_int,← hzn]
    exact Zsqrtd.norm_eq_of_associated (by omega : D ≤ 0) ⟨u,hu⟩
  have he : ∃ v : Zsqrtd D, v^p=z ∧ v.norm=2*(a:ℤ) := by
    rcases sign_unit hD u with h|h
    · rw [h,mul_one] at hu
      exact ⟨b,hu,hn'⟩
    · rw [h,mul_neg_one] at hu
      exact ⟨-b,by rw [ho.neg_pow,hu],by rw [Zsqrtd.norm_neg,hn']⟩
  obtain ⟨v,hv,hv'⟩ := he
  refine normalized_sign (y:=y) v ?_ hv'
  change v^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd D)*α
  push_cast
  exact hv

/-- Neither a cube nor a fifth power can collapse at a large input. -/
lemma small_trace {a m : ℕ} (ha : 9 ≤ a) (hm : m=1 ∨ m=2) :
    let F := ∑ j ∈ Finset.range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    ¬ (F=1 ∨ F= -1) := by
  have h : (9:ℤ) ≤ a := by exact_mod_cast ha
  dsimp only
  intro hF
  rcases hm with rfl|rfl
  · norm_num [Finset.sum_range_succ,Nat.choose] at hF
    omega
  · norm_num [Finset.sum_range_succ,Nat.choose] at hF
    rcases hF with hf|hf <;> nlinarith [sq_nonneg ((a:ℤ)-9)]

lemma two_nonprincipal {d : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 1 < d) {P : Ideal (Zsqrtd (-(2*(d:ℤ))))}
    (hP : P^2 = Ideal.span {2}) :
    ¬ ∃ b, P = Ideal.span {b} := by
  rintro ⟨b,hb⟩
  rw [hb,Ideal.span_singleton_pow] at hP
  have h := Zsqrtd.norm_eq_of_associated (by omega : -(2*(d:ℤ)) ≤ 0)
    (Ideal.span_singleton_eq_span_singleton.mp hP)
  have h2 : (2:Zsqrtd (-(2*(d:ℤ)))).norm=4 := by norm_num [Zsqrtd.norm_def]
  rw [norm_pow_int,h2] at h
  have h' : b.norm^2 = 2^2 := by linarith
  have hn : b.norm = 2 := by
    have := Zsqrtd.norm_nonneg (by omega : -(2*(d:ℤ)) ≤ 0) b
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h|h <;> omega
  rw [Zsqrtd.norm_def] at hn
  by_cases hi : b.im = 0
  · rw [hi] at hn
    have hr : b.re ≤ -2 ∨ b.re = -1 ∨ b.re = 0 ∨ b.re = 1 ∨ 2 ≤ b.re := by omega
    rcases hr with h|h|h|h|h <;> nlinarith
  have hx : 1 ≤ b.im^2 := by have := sq_pos_of_ne_zero hi;omega
  have hy : 2 ≤ (d:ℤ) := by omega
  nlinarith only [hn,sq_nonneg b.re,mul_le_mul_of_nonneg_left hx (show 0 ≤ (d:ℤ) by omega),hy]

lemma no_loss {d a e u k m : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    {P I : Ideal (Zsqrtd (-(2*(d:ℤ))))} (hd : 0 < d) (ha : 2 < a)
    (hP : P^2 = Ideal.span {2})
    (hs : P*I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    (hα : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*(a:ℤ)^e)
    (hk : 2 ≤ k) (hm : m=1 ∨ m=2) (he : e=k*(2*m+1)) :
    ¬ ∃ y, I^(2*k) = Ideal.span {y} := by
  intro hi
  have hx : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    norm_num at this
  have hh := principal_descent hx hP hs he hi
  have hn : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*((a^k:ℕ):ℤ)^(2*m+1) := by
    rw [hα,he,pow_mul, Nat.cast_pow]
  have hbound : 9 ≤ a^k := by
    calc 9 = (3:ℕ)^2 := by norm_num
         _ ≤ a^2 := Nat.pow_le_pow_left ha _
         _ ≤ a^k := Nat.pow_le_pow_right (by omega) hk
  exact small_trace hbound hm (associated_sign hd hn hh)

/-- Every proper divisor of 2e is contained in one of the
maximal proper divisors listed below. -/
lemma drop_order {o e : ℕ} (he : e=8 ∨ e=10 ∨ e=12) (ho : o ∣ 2*e) (hne : o ≠ 2*e) :
    o ∣ e ∨ ∃ k m : ℕ, 2 ≤ k ∧ (m=1 ∨ m=2) ∧ e=k*(2*m+1) ∧ o ∣ 2*k := by
  have hl : o ≤ 2*e := Nat.le_of_dvd (by omega) ho
  have h : ∀ n : Fin 25,
      (↑n ∣ (16:ℕ) → n.val ≠ 16 → n.val ∣ 8) ∧
      (↑n ∣ (20:ℕ) → n.val ≠ 20 → n.val ∣ 10 ∨ n.val ∣ 4) ∧
      (↑n ∣ (24:ℕ) → n.val ≠ 24 → n.val ∣ 12 ∨ n.val ∣ 8) := by decide +kernel
  obtain ⟨h₈,h₁₀,h₁₂⟩ := h ⟨o,by omega⟩
  rcases he with rfl|rfl|rfl
  · exact .inl (h₈ ho hne)
  · rcases h₁₀ ho hne with h|h
    · exact .inl h
    exact .inr ⟨2,2,le_rfl,.inr rfl,rfl,h⟩
  · rcases h₁₂ ho hne with h|h
    · exact .inl h
    exact .inr ⟨4,1,by decide,.inl rfl,rfl,h⟩

/-- A single point forces an element of order 2e. The certificate
identifies it by its principal powers for future use. -/
theorem full_order {d a e u : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : d%8 = 7) (ha : 2 < a) (ho : Odd a)
    (he : e=8 ∨ e=10 ∨ e=12) (hs : d*u^2+2=a^e) :
    1 < d ∧ ∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g = 2*e ∧
      ∀ k : ℕ, orderOf g ∣ k ↔ ∃ b : Zsqrtd (-(2*(d:ℤ))), b ≠ 0 ∧
        (Ideal.span {(a:Zsqrtd (-(2*(d:ℤ)))),⟨2,(u:ℤ)⟩})^k = Ideal.span {b} := by
  let D := -(2*(d:ℤ))
  let α : Zsqrtd D := ⟨2,u⟩
  let I : Ideal (Zsqrtd D) := Ideal.span {(a:Zsqrtd D),α}
  let P : Ideal (Zsqrtd D) := Ideal.span {2,α}
  have hα : α.norm = 2*(a:ℤ)^e := by
    have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def,D]
    linarith only [h]
  have hco : IsCoprime (a : Zsqrtd D) 2 := by
    have h := (ho.coprime_two_right.isCoprime).map (Int.castRingHom (Zsqrtd D))
    simpa using h
  have hs' : α + star α = 4 := by ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Zsqrtd D)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have hP : P^2 = Ideal.span {2} := above_two hco.pow_left hs' hn
  have hI : P*I^e = Ideal.span {α} := by
    unfold I
    rw [odd_part hco hs' hn e (by omega) le_rfl]
    exact strand hco.pow_left hn
  have hx : α ≠ 0 := by intro h;have := congrArg Zsqrtd.re h;norm_num [α] at this
  have h₂ : (2:Zsqrtd D) ≠ 0 := by intro h;have := congrArg Zsqrtd.re h;norm_num at this
  have hd' : 1 < d := by omega
  obtain ⟨g,hg,hk⟩ := order_witness (by omega : 2*e ≠ 0) (double_strand hx h₂ hP hI)
  refine ⟨hd',g,?_,hk⟩
  by_contra hne
  rcases drop_order he hg hne with h|⟨k,m,hl,hm,he',h⟩
  · obtain ⟨b,_,hb⟩ := (hk e).mp h
    exact two_nonprincipal hd' hP (principal_cancel hx ((mul_comm (I^e) P).trans hI) ⟨b,hb⟩)
  · obtain ⟨b,_,hb⟩ := (hk (2*k)).mp h
    exact no_loss (by omega) ha hP hI hα hl hm he' ⟨b,hb⟩

theorem class_multiple {d a e u : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : d%8 = 7) (ha : 2 < a) (ho : Odd a)
    (he : e=8 ∨ e=10 ∨ e=12) (hs : d*u^2+2=a^e) :
    1 < d ∧ 2*e ∣ Nat.card (ClassGroup (Zsqrtd (-(2*(d:ℤ))))) := by
  obtain ⟨h,g,hg,_⟩ := full_order hd ha ho he hs
  exact ⟨h,hg ▸ orderOf_dvd_natCard g⟩

end Order

/-- The small odd-coefficient case can be settled by short
ideal representatives, with no bound on the base. -/
def H1 : Prop :=
  ∀ d e a u : ℕ, Squarefree d → d%8=7 → d≤300 → (e=8 ∨ e=10 ∨ e=12) →
    2<a → Odd a → d*u^2+2 ≠ a^e

/-- Only twists with genuine 16-, 20- or 24-torsion remain. -/
def H2 : Prop :=
  ∀ (d e a b u v : ℕ) [IsDomain (Zsqrtd (-(2*(d:ℤ))))],
    Squarefree d → d%8=7 → 300<d → (e=8 ∨ e=10 ∨ e=12) →
    (∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g=2*e) →
    2<a → 2<b → ¬ a.Coprime b → Odd a → Odd b → Odd u → Odd v →
    a.Coprime (d*u) → b.Coprime (d*v) →
    d*u^2+2=a^e → d*v^2+2=b^e → a=b

/-- The normalized complementary problem at an odd coefficient D. -/
def H3 : Prop :=
  ∀ D e A B u v : ℕ, Squarefree (2*D) → D%8=7 → (e=8 ∨ e=10 ∨ e=12) →
    1<A → 1<B → Odd u → Odd v → A.Coprime (D*u) → B.Coprime (D*v) →
    D*u^2+1=2^(e-1)*A^e → D*v^2+1=2^(e-1)*B^e → A=B

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2

/-- The two half-angle identities make the product a square even
if one of the indices is zero. -/
lemma trace_twist {s e i j a b : ℕ} (hs : 2 ≤ s) (he : 0 < e)
    (ha : 2<a) (hb : 2<b)
    (hi : (T ℤ (2*(i:ℤ)+1)).eval ((s:ℤ)^2-1)+1=(a:ℤ)^e)
    (hj : (T ℤ (2*(j:ℤ)+1)).eval ((s:ℤ)^2-1)+1=(b:ℤ)^e) :
    ∃ d u v : ℕ, Squarefree d ∧ d*u^2+2=a^e ∧ d*v^2+2=b^e := by
  let r := (s:ℤ)^2-1
  have hr : r-1 ≠ 0 := by
    have hs' : (2:ℤ) ≤ s := by omega
    dsimp [r]
    nlinarith [sq_nonneg ((s:ℤ)-2)]
  have hsq : IsSquare (((a:ℤ)^e-2)*((b:ℤ)^e-2)) := by
    change (T ℤ (2*(i:ℤ)+1)).eval r + 1 = (a:ℤ)^e at hi
    change (T ℤ (2*(j:ℤ)+1)).eval r + 1 = (b:ℤ)^e at hj
    apply rational_square hr (v := ((T ℤ ((i:ℤ)+1)).eval r - (T ℤ i).eval r) *
      ((T ℤ ((j:ℤ)+1)).eval r - (T ℤ j).eval r))
    rw [← hi,← hj,mul_pow,← (odd_trace_identities r (i:ℤ)).2,
      ← (odd_trace_identities r (j:ℤ)).2]
    ring
  obtain ⟨x,hx⟩ := hsq
  have hA := ha.trans_le (Nat.le_self_pow he.ne' a)
  have hB := hb.trans_le (Nat.le_self_pow he.ne' b)
  have ht : (a^e-2)*(b^e-2)=x.natAbs^2 := by
    zify [hA.le,hB.le]
    rw [sq_abs,sq]
    exact hx
  obtain ⟨d,u,v,hd,hu,hv⟩ := common_twist (by omega) ht
  exact ⟨d,u,v,hd,by omega,by omega⟩

lemma even_residues {d e a u : ℕ} (he : e=8 ∨ e=10 ∨ e=12) (ha : d*u^2+2=a^e) :
    Odd u ∧ ((d%8=7 ∧ Odd a) ∨ (d%16=14 ∧ a%2=0)) := by
  have h : (d:ZMod 16)*(u:ZMod 16)^2+2=(a:ZMod 16)^e := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:ZMod 16)) ha
  have tab : ∀ D U A : ZMod 16, ∀ E ∈ ([8,10,12] : List ℕ), D*U^2+2=A^E →
      U.val%2=1 ∧ ((D.val%8=7 ∧ A.val%2=1) ∨ (D.val=14 ∧ A.val%2=0)) := by
    decide +kernel
  have ht := tab d u a e (by simpa using he) h
  simp only [ZMod.val_natCast] at ht
  simp only [Nat.odd_iff]
  omega

lemma primitive_odd {d a e u : ℕ} (he : 0<e) (ho : Odd a)
    (h : d*u^2+2=a^e) : a.Coprime (d*u) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpu
  have hq : p ∣ a^e := hpa.trans (dvd_pow_self _ he.ne')
  have hm : p ∣ d*u^2 := by rw [sq,← mul_assoc]; exact dvd_mul_of_dvd_left hpu _
  rw [← h] at hq
  have h2 := (Nat.dvd_add_right hm).mp hq
  have hx := Nat.dvd_gcd hpa h2
  rw [ho.coprime_two_right.gcd_eq_one] at hx
  exact hp.ne_one (Nat.eq_one_of_dvd_one hx)

lemma halve {d e a u : ℕ} (he : 0<e) (hd : d%16=14) (ha : a%2=0)
    (h : d*u^2+2=a^e) :
    d/2*u^2+1=2^(e-1)*(a/2)^e ∧ (a/2).Coprime (d/2*u) := by
  have heq : d/2*u^2+1=2^(e-1)*(a/2)^e := by
    have h₁ : a=2*(a/2) := by omega
    have h₂ : d=2*(d/2) := by omega
    conv_rhs at h => rw [h₁,mul_pow]
    rw [h₂] at h
    have hpow : (2:ℕ)^e = 2^(e-1)*2 := by
      conv_lhs => rw [show e=e-1+1 by omega,pow_succ]
    rw [hpow] at h
    nlinarith only [h]
  refine ⟨heq,?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpa hpu
  have hm : p ∣ d/2*u^2 := by rw [sq,← mul_assoc];exact dvd_mul_of_dvd_left hpu _
  have hn : p ∣ 2^(e-1)*(a/2)^e :=
    dvd_mul_of_dvd_right (hpa.trans (dvd_pow_self _ he.ne')) _
  rw [← heq] at hn
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hm).mp hn))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R2.H1 := by
  intro small large evenCase s e i j a b hs he ha hb hcop hi hj
  have he' : 0<e := by omega
  obtain ⟨d,u,v,hd,hu,hv⟩ := trace_twist hs he' ha hb hi hj
  obtain ⟨hou,h₁⟩ := even_residues he hu
  obtain ⟨hov,h₂⟩ := even_residues he hv
  rcases h₁ with ⟨hd7,hao⟩|⟨hd14,hae⟩
  · have hbo : Odd b := by
      rcases h₂ with h|h
      · exact h.2
      · omega
    rcases le_or_gt d 300 with h|h
    · exact (small d e a u hd hd7 h he ha hao hu).elim
    have : IsDomain (Zsqrtd (-(2*(d:ℤ)))) := neg_domain (by omega)
    obtain ⟨_,g,hg,_⟩ := full_order hd7 ha hao he hu
    exact large d e a b u v hd hd7 h he ⟨g,hg⟩ ha hb hcop hao hbo hou hov
      (primitive_odd he' hao hu) (primitive_odd he' hbo hv) hu hv
  · have hbe : b%2=0 := by rcases h₂ with h|h <;> omega
    have hd' : Squarefree (2*(d/2)) := by rw [show 2*(d/2)=d by omega];exact hd
    obtain ⟨hu',hcu⟩ := halve he' hd14 hae hu
    obtain ⟨hv',hcv⟩ := halve he' hd14 hbe hv
    have h := evenCase (d/2) e (a/2) (b/2) u v hd' (by omega) he (by omega) (by omega)
      hou hov hcu hcv hu' hv'
    omega

end OMA.R_arxiv_1801_04770_R2_H1_R3
