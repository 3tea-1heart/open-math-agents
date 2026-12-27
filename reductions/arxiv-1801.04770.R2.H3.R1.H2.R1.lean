import OMAReductions.R_arxiv_1801_04770_R2_H3_R1
import Mathlib

/-!
# Even twists at odd primes: a trace form or a class-number bound

Sign the two companions independently to fix the prime P above two.
If the ideal (a,α) times the conjugate of (b,β) is principal, its
generator gives one binary form computed solely from the first point.
The other branch forces both p-torsion and a p-th root of [P].
This costs a factor p on top of the order of [P], even when p divides
that order. A nonreal generator of P^r gives the lower bound on r.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/120060 (by @Mob1K7105)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385626
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386024
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383020
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383439
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384412

namespace OMA.R_arxiv_1801_04770_R2_H3_R1_H2_R1
open QuadraticAlgebra

section Norm
variable {K : ℕ}

lemma tr_norm (x : (QuadraticAlgebra ℤ (-(K:ℤ)) 1)) :
    (2*x.re+x.im)^2+(4*(K:ℤ)-1)*x.im^2 = 4*x.norm := by
  rw [norm_def]; ring

lemma nonneg (hk : 2 ≤ K) (x : (QuadraticAlgebra ℤ (-(K:ℤ)) 1)) : 0 ≤ x.norm := by
  have hp : (0:ℤ) ≤ 4*(K:ℤ)-1 := by omega
  nlinarith only [tr_norm x,sq_nonneg (2*x.re+x.im),mul_nonneg hp (sq_nonneg x.im)]

lemma small_real (hk : 2 ≤ K) {x : (QuadraticAlgebra ℤ (-(K:ℤ)) 1)} (h : 4*x.norm < 4*(K:ℤ)-1) :
    x.im = 0 := by
  by_contra hx
  have h1 : 1 ≤ x.im^2 := by have := sq_pos_of_ne_zero hx;omega
  have hp : (0:ℤ) ≤ 4*(K:ℤ)-1 := by omega
  nlinarith only [tr_norm x,h,sq_nonneg (2*x.re+x.im),mul_le_mul_of_nonneg_left h1 hp]

lemma type_domain (hk : 2 ≤ K) : IsDomain ((QuadraticAlgebra ℤ (-(K:ℤ)) 1)) := by
  have hz (x : (QuadraticAlgebra ℤ (-(K:ℤ)) 1)) (hx : x.norm=0) : x=0 := by
    have hi := small_real hk (x:=x) (by omega)
    rw [norm_def,hi] at hx
    ext
    · change x.re=0
      nlinarith
    exact hi
  have : NoZeroDivisors ((QuadraticAlgebra ℤ (-(K:ℤ)) 1)) := by
    constructor
    intro x y h
    have hh := congrArg QuadraticAlgebra.norm h
    rw [map_mul,QuadraticAlgebra.norm_zero,mul_eq_zero] at hh
    exact Or.imp (hz x) (hz y) hh
  exact NoZeroDivisors.to_isDomain _

lemma signs (hk : 2 ≤ K) (u : ((QuadraticAlgebra ℤ (-(K:ℤ)) 1))ˣ) :
    (u:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)) = 1 ∨ (u:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)) = -1 := by
  let w : (QuadraticAlgebra ℤ (-(K:ℤ)) 1) := u
  have hunit : IsUnit w.norm := isUnit_iff_norm_isUnit.mp u.isUnit
  have hn : w.norm=1 := by
    rcases Int.isUnit_eq_one_or hunit with h|h
    · exact h
    have := nonneg hk w
    omega
  have hi := small_real hk (x:=w) (by omega)
  rw [norm_def,hi] at hn
  have hr : w.re^2=1^2 := by linarith
  change w=1 ∨ w= -1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he|he
  · left; ext <;> simp [hi,he]
  · right; ext <;> simp [hi,he]

lemma norm_cast (x : (QuadraticAlgebra ℤ (-(K:ℤ)) 1)) : (x.norm:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)) = x*star x := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star];rfl

end Norm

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



lemma same_line {x y a b : R} (h : x+y=1) (hd : a*b ∣ x*y) :
    Ideal.span {a,x} * Ideal.span {b,x} = Ideal.span ({a*b,x} : Set R) := by
  refine le_antisymm (pair_upper _ _ _) ?_
  let J := (Ideal.span ({a,x} : Set R)) * Ideal.span {b,x}
  have ha : a*b ∈ J := Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)
  have hx : x*x ∈ J := Ideal.mul_mem_mul (mem_second _ _) (mem_second _ _)
  obtain ⟨t,ht⟩ := hd
  have hy : x*y ∈ J := by rw [ht];exact J.mul_mem_right _ ha
  have hw := J.add_mem hx hy
  rw [← mul_add,h,mul_one] at hw
  rw [Ideal.span_insert,sup_le_iff]
  exact ⟨(Ideal.span_singleton_le_iff_mem J).mpr ha,(Ideal.span_singleton_le_iff_mem J).mpr hw⟩

lemma line_power {x y a : R} (n : ℕ) (h : x+y=1) (hd : a^n ∣ x*y) :
    (Ideal.span ({a,x} : Set R))^n = Ideal.span {a^n,x} := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.span_pair_eq_span_left_iff_dvd.mpr (one_dvd _)]
    simp
  | succ n ih =>
    have h' := (pow_dvd_pow a (Nat.le_succ n)).trans hd
    rw [pow_succ,ih h',pow_succ]
    exact same_line h (by rw [← pow_succ];exact hd)

lemma norm_pair {x y a : R} (h : x+y=1) (hd : a ∣ x*y) :
    Ideal.span {a,x} * Ideal.span {a,y} = Ideal.span ({a} : Set R) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro m hm n hn
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hm
    obtain ⟨t,u,rfl⟩ := Ideal.mem_span_pair.mp hn
    obtain ⟨v,hv⟩ := hd
    apply Ideal.mem_span_singleton.mpr
    refine ⟨r*t*a+r*u*y+s*t*x+s*u*v,?_⟩
    linear_combination (s*u)*hv
  let J := Ideal.span ({a,x} : Set R) * Ideal.span {a,y}
  have hx : x*a ∈ J := Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
  have hy : y*a ∈ J := by
    rw [mul_comm y a]
    exact Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _)
  have hw := J.add_mem hx hy
  rw [← add_mul,h,one_mul] at hw
  exact (Ideal.span_singleton_le_iff_mem J).mpr hw

lemma main_product {x y a : R} {e : ℕ} (h : x+y=1)
    (he : x*y=2^(e-3)*a^e) :
    Ideal.span ({2,x} : Set R)^(e-3) * Ideal.span {a,x}^e = Ideal.span {x} := by
  have ha : (2:R)^(e-3) ∣ x*y := by rw [he]; exact dvd_mul_right _ _
  have hb : a^e ∣ x*y := by rw [he]; exact dvd_mul_left _ _
  rw [line_power _ h ha,line_power _ h hb,
      same_line h (dvd_of_eq he.symm),← he,Ideal.span_pair_eq_span_right_iff_dvd.mpr
        (dvd_mul_right _ _)]

end Ideals


section Choose
variable {D K e a u : ℕ}

lemma split (hD : D%8=7) (hK : 4*K=D+1)
    (he : 3 ≤ e) (_ha : 1 < a) (hu : Odd u) (hs : D*u^2+1=2^(e-1)*a^e) :
    ∃ α : (QuadraticAlgebra ℤ (-(K:ℤ)) 1), α+star α=1 ∧ 2*α.re+α.im=1 ∧
      α.norm=2^(e-3)*(a:ℤ)^e ∧ Ideal.span {(2:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)),α} = Ideal.span {(2:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)),⟨0,1⟩} := by
  have hv : ∃ v t : ℤ, v=1+4*t ∧ v^2=(u:ℤ)^2 := by
    have h := Nat.odd_iff.mp hu
    by_cases ho : u%4=1
    · exact ⟨u,(u:ℤ)/4,by omega,rfl⟩
    exact ⟨-(u:ℤ),(-(u:ℤ)-1)/4,by omega,by ring⟩
  obtain ⟨v,t,hv,ht⟩ := hv
  let α : (QuadraticAlgebra ℤ (-(K:ℤ)) 1) := ⟨-2*t,v⟩
  have htr : 2*α.re+α.im=1 := by dsimp [α];omega
  refine ⟨α,?_,htr,?_,?_⟩
  · ext <;> simp [α];omega
  · have h₁ : (D:ℤ)*(u:ℤ)^2+1=2^(e-1)*(a:ℤ)^e := by exact_mod_cast hs
    have h₂ : (2:ℤ)^(e-1)=4*2^(e-3) := by
      rw [show e-1=2+(e-3) by omega,pow_add];ring
    have h₃ := tr_norm α
    rw [htr,show 4*(K:ℤ)-1=(D:ℤ) by omega,show α.im=v from rfl,ht] at h₃
    rw [h₂] at h₁
    linarith only [h₃,h₁]
  · have h₄ : α=(⟨0,1⟩ : (QuadraticAlgebra ℤ (-(K:ℤ)) 1))+2*⟨-t,2*t⟩ := by
      ext <;> simp [α,hv];ring
    rw [h₄,Ideal.span_pair_add_left_mul]

lemma split_pair (hk : K%2=0) : Ideal.span {(2:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)),⟨0,1⟩} * Ideal.span {(2:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)),⟨-1,1⟩} = Ideal.span {(2:(QuadraticAlgebra ℤ (-(K:ℤ)) 1))} := by
  let z : (QuadraticAlgebra ℤ (-(K:ℤ)) 1) := ⟨0,1⟩
  have hc : z + star z = 1 := by ext <;> norm_num [z]
  have hd : (2:(QuadraticAlgebra ℤ (-(K:ℤ)) 1)) ∣ z * star z := by
    rw [← norm_cast,show z.norm=(K:ℤ) by simp [z,norm_def]]
    obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero hk
    refine ⟨t,?_⟩
    rw [Int.cast_natCast]
    exact_mod_cast ht
  have hh := norm_pair hc hd
  rw [show star z = -(⟨-1,1⟩ : (QuadraticAlgebra ℤ (-(K:ℤ)) 1)) by ext <;> norm_num [z],Ideal.span_pair_neg] at hh
  exact hh

end Choose

open scoped nonZeroDivisors

section Classes
variable {R : Type} [CommRing R] [IsDomain R]

lemma principal_unit {z : R} (hz : z ≠ 0) :
    IsUnit ((Ideal.span {z} : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) :=
  IsUnit.of_mul_eq_one _ (FractionalIdeal.coe_ideal_span_singleton_mul_inv
    (FractionRing R) hz)

/-- A necessary relation for every exponent at least three. The ideal
above 2 has a class whose cube is an e-th power. -/
lemma class_cube {P Q I : Ideal R} {α : R} {e : ℕ} (he : 3≤e)
    (h2 : (2:R) ≠ 0) (hα : α ≠ 0)
    (hp : P*Q=Ideal.span {2}) (hi : P^(e-3)*I^e=Ideal.span {α}) :
    ∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (U : FractionalIdeal R⁰ (FractionRing R)) = P ∧
        ∃ g : ClassGroup R, g^e=ClassGroup.mk (FractionRing R) U ^ 3 := by
  have hP : IsUnit (P : FractionalIdeal R⁰ (FractionRing R)) := by
    have hw := principal_unit h2
    rw [← hp,FractionalIdeal.coeIdeal_mul] at hw
    exact isUnit_of_mul_isUnit_left hw
  have hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    have hw := principal_unit hα
    rw [← hi,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow,
        FractionalIdeal.coeIdeal_pow] at hw
    exact (isUnit_pow_iff (by omega : e ≠ 0)).mp (isUnit_of_mul_isUnit_right hw)
  let U := hP.unit
  let V := hI.unit
  have hU : (U : FractionalIdeal R⁰ (FractionRing R)) = P := hP.unit_spec
  have hV : (V : FractionalIdeal R⁰ (FractionRing R)) = I := hI.unit_spec
  have hf : (↑(U^(e-3)*V^e) : FractionalIdeal R⁰ (FractionRing R)) = ↑(P^(e-3)*I^e) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hU,hV,
        FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow,FractionalIdeal.coeIdeal_pow]
  let F := ClassGroup.mk (R:=R) (FractionRing R)
  have hh : F U^(e-3)*F V^e=1 := by
    rw [← map_pow,← map_pow,← map_mul]
    exact (ClassGroup.mk_eq_one_of_coe_ideal hf).mpr ⟨α,hα,hi⟩
  refine ⟨U,hU,F U*F V,?_⟩
  change (F U*F V)^e=F U^3
  rw [mul_pow,show F U^e = F U^3*F U^(e-3) by rw [← pow_add,show 3+(e-3)=e by omega],
    mul_assoc,hh,mul_one]

lemma coprime_root {G : Type} [CommGroup G] {g y : G} {r e : ℕ}
    (h : y^e=g^3) (hr : r ∣ e) (hc : Nat.Coprime 3 r) : ∃ t : G, t^r=g := by
  obtain ⟨m,hm⟩ := hr
  let z := y^m
  have hz : z^r=g^3 := by unfold z;rw [← pow_mul,Nat.mul_comm m,← hm,h]
  obtain ⟨u,v,huv⟩ := (show IsCoprime (3:ℤ) (r:ℤ) by simpa using hc.isCoprime)
  refine ⟨z^u*g^v,?_⟩
  have hzr : (z^u)^r=(g^3)^u := by
    rw [← hz,← zpow_natCast,← zpow_natCast,zpow_comm]
  have hgr : (g^v)^r=(g^r)^v := by
    rw [← zpow_natCast,← zpow_natCast,zpow_comm]
  rw [mul_pow,hzr,hgr,← zpow_natCast g 3,← zpow_natCast g r,← zpow_mul,← zpow_mul,← zpow_add]
  rw [show (↑(3:ℕ):ℤ)*u+(r:ℤ)*v=1 by push_cast;linear_combination huv,zpow_one]

lemma ideal_class {J : Ideal R} {p : ℕ} (hp : p.Prime)
    {Z : R} (hz : Z ≠ 0) (hJ : J^p=Ideal.span {Z}) (h : ¬ ∃ x, J=Ideal.span {x}) :
    ∃ W : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (W : FractionalIdeal R⁰ (FractionRing R))=J ∧
      orderOf (ClassGroup.mk (FractionRing R) W)=p := by
  have hu : IsUnit (J : FractionalIdeal R⁰ (FractionRing R)) := by
    apply (isUnit_pow_iff hp.ne_zero).mp
    rw [← FractionalIdeal.coeIdeal_pow,hJ]
    exact IsUnit.of_mul_eq_one _ (FractionalIdeal.coe_ideal_span_singleton_mul_inv
      (FractionRing R) hz)
  have : Fact p.Prime := ⟨hp⟩
  let W := hu.unit
  have hw : (W : FractionalIdeal R⁰ (FractionRing R))=J := hu.unit_spec
  refine ⟨W,hw,orderOf_eq_prime ?_ ?_⟩
  · have hm : (↑(W^p) : FractionalIdeal R⁰ (FractionRing R))=↑(J^p) := by
      rw [Units.val_pow_eq_pow_val,hw,FractionalIdeal.coeIdeal_pow]
    rw [← map_pow]
    exact (ClassGroup.mk_eq_one_of_coe_ideal hm).mpr ⟨Z,hz,hJ⟩
  intro h1
  obtain ⟨x,_,hx⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hw).mp h1
  exact h ⟨x,hx⟩

end Classes

lemma fixed_index {G : Type*} [CommGroup G] {g t z : G} {p : ℕ}
    (hp : p.Prime) (ht : t^p=g) (hz : orderOf z=p) :
    p * orderOf g ∣ Nat.card G := by
  by_cases hd : p ∣ orderOf t
  · rw [← ht,orderOf_pow_of_dvd hp.ne_zero hd,Nat.mul_div_cancel' hd]
    exact orderOf_dvd_natCard _
  have hc := hp.coprime_iff_not_dvd.mpr hd
  rw [← ht,hc.symm.orderOf_pow]
  exact hc.mul_dvd_of_dvd_of_dvd (hz ▸ orderOf_dvd_natCard z) (orderOf_dvd_natCard t)

section Cross
variable {R : Type} [CommRing R] [IsDomain R]

lemma clear_factor {c z : R} (hz : z ≠ 0) {M : Ideal R} {p : ℕ}
    (h : Ideal.span {c} * M^p=Ideal.span {z}) :
    ∃ w : R, w ≠ 0 ∧ M^p=Ideal.span {w} := by
  have hm : z ∈ Ideal.span {c} * M^p := by rw [h];exact Ideal.subset_span (by simp)
  obtain ⟨w,_,hw⟩ := Ideal.mem_span_singleton_mul.mp hm
  have hc : c ≠ 0 := fun h₀ => hz (by rw [← hw,h₀,zero_mul])
  refine ⟨w,fun h₀ => hz (by rw [← hw,h₀,mul_zero]),
    (Ideal.span_singleton_mul_right_inj hc).mp ?_⟩
  rw [h,Ideal.span_singleton_mul_span_singleton,hw]

lemma cross_dichotomy {P Q I J : Ideal R} {α β : R} {p : ℕ}
    (hp : p.Prime) (h : P*Q=Ideal.span {2})
    (ha : P^(p-3)*I^p=Ideal.span {α})
    (hb : Q^(p-3)*J^p=Ideal.span {β}) (hz : α*β ≠ 0) :
    (∃ w : R, Associated (2^(p-3)*w^p) (α*β)) ∨
    (∃ z : ClassGroup R, orderOf z=p) := by
  have hc : Ideal.span {(2:R)^(p-3)} * (I*J)^p=Ideal.span {α*β} := by
    rw [← Ideal.span_singleton_pow,← h,mul_pow,mul_pow,mul_mul_mul_comm,ha,hb,
      Ideal.span_singleton_mul_span_singleton]
  by_cases hh : ∃ w, I*J=Ideal.span {w}
  · obtain ⟨w,hw⟩ := hh
    rw [hw,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton] at hc
    exact .inl ⟨w,Ideal.span_singleton_eq_span_singleton.mp hc⟩
  obtain ⟨w,hw,hJ⟩ := clear_factor hz hc
  obtain ⟨U,_,hu⟩ := ideal_class hp hw hJ hh
  exact .inr ⟨_,hu⟩
end Cross

section Prime
variable {K : ℕ}

lemma prime_data (hk : K%2=0) :
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
    let Q : Ideal R := Ideal.span {(2:R),⟨-1,1⟩}
    P ⊔ Q = ⊤ ∧ Ideal.map (starRingEnd R) P=Q ∧ P*Q=Ideal.span {2} := by
  intro R P Q
  let z : R := ⟨0,1⟩
  have hz : star z = -(⟨-1,1⟩:R) := by ext <;> norm_num [z,R]
  have h₁ : z+star z=1 := by ext <;> norm_num [z,R]
  refine ⟨?_,?_,split_pair hk⟩
  · rw [Ideal.eq_top_iff_one,Submodule.mem_sup]
    refine ⟨z,mem_second _ _,star z,?_,h₁⟩
    rw [hz]
    exact Q.neg_mem (mem_second _ _)
  unfold P Q
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_ofNat,
    starRingEnd_apply,show star (⟨0,1⟩:R) = -(⟨-1,1⟩:R) from hz,Ideal.span_pair_neg]

lemma class_lower {D r : ℕ} (hK : 4*K=D+1) (hk : 2 ≤ K) (hk2 : K%2=0)
    [IsDomain (QuadraticAlgebra ℤ (-(K:ℤ)) 1)] (hr : 0 < r) :
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
    ∀ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (U : FractionalIdeal R⁰ (FractionRing R))=P →
      ClassGroup.mk (FractionRing R) U ^ r=1 → D < 4*2^r := by
  intro R P U hu he
  let Q : Ideal R := Ideal.span {(2:R),⟨-1,1⟩}
  have hu' : (↑(U^r) : FractionalIdeal R⁰ (FractionRing R))=↑(P^r) := by
    rw [Units.val_pow_eq_pow_val,hu,FractionalIdeal.coeIdeal_pow]
  rw [← map_pow] at he
  obtain ⟨w,_,hw⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hu').mp he
  obtain ⟨hcop,hcon,hpair⟩ := prime_data hk2
  change P ⊔ Q=⊤ at hcop
  change Ideal.map (starRingEnd R) P=Q at hcon
  change P*Q=Ideal.span {2} at hpair
  have hw' : Q^r=Ideal.span {star w} := by
    have h := congrArg (Ideal.map (starRingEnd R)) hw
    rw [Ideal.map_pow,hcon,Ideal.map_span,Set.image_singleton,starRingEnd_apply] at h
    exact h
  have hN : Ideal.span {(w.norm:R)}=Ideal.span {(2:R)^r} := by
    rw [norm_cast,← Ideal.span_singleton_mul_span_singleton,← hw,← hw',
       ← mul_pow,hpair,Ideal.span_singleton_pow]
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hN
  have h₀ : (2:R)^r=(((2:ℤ)^r:ℤ):R) := by rw [Int.cast_pow,Int.cast_ofNat]
  have hn : w.norm=(2:ℤ)^r := by
    rw [h₀] at hv
    have hx := nonneg hk w
    rcases signs hk v with h|h
    · rw [h,mul_one] at hv
      have hr' := congrArg QuadraticAlgebra.re hv
      simpa only [R,re_intCast,Int.cast_id] using hr'
    rw [h,mul_neg_one] at hv
    have hr' := congrArg QuadraticAlgebra.re hv
    simp only [R,re_neg,re_intCast,Int.cast_id] at hr'
    have hh : (0:ℤ) < 2^r := by positivity
    omega
  have hnot : w.im ≠ 0 := by
    intro hz
    have hs : star w=w := by ext <;> simp [R,hz]
    have ht : P^r ⊔ Q^r=⊤ := Ideal.pow_sup_pow_eq_top hcop
    rw [hw,hw',hs,sup_idem,Ideal.span_singleton_eq_top] at ht
    have hh := isUnit_iff_norm_isUnit.mp ht
    have hg : (1:ℤ) < 2^r := one_lt_pow₀ (by decide) hr.ne'
    rcases Int.isUnit_eq_one_or hh with h|h <;> omega
  have hbound : ¬ (4:ℤ)*w.norm < 4*(K:ℤ)-1 :=
    fun h => hnot (small_real hk h)
  have hx : (2:ℤ)^r=((2^r:ℕ):ℤ) := by push_cast;rfl
  rw [hn,hx] at hbound
  omega

end Prime


section Trace
variable {D K p a b : ℕ}

lemma cross_element (hk : 2 ≤ K) (ho : Odd p)
    {α β : QuadraticAlgebra ℤ (-(K:ℤ)) 1}
    (hn : α.norm=2^(p-3)*(a:ℤ)^p)
    (h : ∃ w, Associated (2^(p-3)*w^p) (α*star β)) :
    ∃ w, α*w^p=(a:QuadraticAlgebra ℤ (-(K:ℤ)) 1)^p*β := by
  let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
  have : IsDomain R := type_domain hk
  obtain ⟨w,u,hu⟩ := h
  have hv : ∃ v : R, 2^(p-3)*v^p=α*star β := by
    rcases signs hk u with he|he
    · rw [he,mul_one] at hu
      exact ⟨w,hu⟩
    rw [he,mul_neg_one] at hu
    exact ⟨-w,by rw [ho.neg_pow,mul_neg,hu]⟩
  obtain ⟨v,he⟩ := hv
  have he' := congrArg star he
  rw [star_mul,star_pow,star_pow,star_ofNat,star_mul,star_star] at he'
  have ht : (2:R) ≠ 0 := by
    intro h0
    have hh := congrArg QuadraticAlgebra.re h0
    norm_num [R] at hh
  refine ⟨star v,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (p-3) ht)
  have hnn : α*star α = 2^(p-3)*(a:R)^p := by
    rw [← norm_cast,hn];push_cast;rfl
  calc
    _ = α*(star v^p*2^(p-3)) := by ring
    _ = α*(β*star α) := by rw [he']
    _ = (α*star α)*β := by ring
    _ = _ := by rw [hnn,mul_assoc]

lemma cross_norm (ha : 0 < a) (ho : Odd p)
    {α β w : QuadraticAlgebra ℤ (-(K:ℤ)) 1}
    (hn : α.norm=2^(p-3)*(a:ℤ)^p) (hm : β.norm=2^(p-3)*(b:ℤ)^p)
    (he : α*w^p=(a:QuadraticAlgebra ℤ (-(K:ℤ)) 1)^p*β) :
    w.norm=(a:ℤ)*b := by
  have h := congrArg QuadraticAlgebra.norm he
  rw [map_mul,map_mul,map_pow,map_pow,QuadraticAlgebra.norm_natCast,hn,hm] at h
  apply ho.pow_injective
  change w.norm^p=((a:ℤ)*b)^p
  apply mul_left_cancel₀ (show (2:ℤ)^(p-3)*(a:ℤ)^p ≠ 0 by positivity)
  rw [h,mul_pow (a:ℤ),← pow_mul,show 2*p=p*2 by ring,pow_mul]
  ring

lemma scalar_trace {x : QuadraticAlgebra ℤ (-(K:ℤ)) 1} (c : ℤ) :
    2*((c:QuadraticAlgebra ℤ (-(K:ℤ)) 1)*x).re+
    ((c:QuadraticAlgebra ℤ (-(K:ℤ)) 1)*x).im=c*(2*x.re+x.im) := by
  simp
  ring

lemma cross_large (hk : 2 ≤ K) (hK : 4*K=D+1) (ha : 0 < a) (ho : Odd p)
    {α β w : QuadraticAlgebra ℤ (-(K:ℤ)) 1}
    (ht : 2*α.re+α.im=1) (hs : 2*β.re+β.im=1)
    (hn : α.norm=2^(p-3)*(a:ℤ)^p) (hm : β.norm=2^(p-3)*(b:ℤ)^p)
    (he : α*w^p=(a:QuadraticAlgebra ℤ (-(K:ℤ)) 1)^p*β)
    (hne : a ≠ b) :
    w.norm=(a:ℤ)*b ∧ (D:ℤ) < 4*w.norm ∧ w.im ≠ 0 ∧
      2*(α*w^p).re+(α*w^p).im=(a:ℤ)^p ∧ (a:ℤ)^p ∣ (α*w^p).im := by
  let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
  have hN := cross_norm ha ho hn hm he
  have hc : (a:R)^p=(((a:ℤ)^p:ℤ):R) := by rw [Int.cast_pow,Int.cast_natCast]
  have htr : 2*(α*w^p).re+(α*w^p).im=(a:ℤ)^p := by
    rw [he,hc,scalar_trace,hs,mul_one]
  have hwi : w.im ≠ 0 := by
    intro h0
    have hw : w=(w.re:R) := by ext <;> simp [h0,R]
    have hr : w.re=(a:ℤ) := by
      have h' := htr
      have he' : w^p=(((w.re)^p:ℤ):R) := by rw [Int.cast_pow,← hw]
      rw [he',mul_comm α,scalar_trace,ht,mul_one] at h'
      exact ho.pow_injective h'
    rw [norm_def,h0,hr] at hN
    have : (a:ℤ)=b := by
      apply mul_left_cancel₀ (show (a:ℤ) ≠ 0 by omega)
      nlinarith only [hN]
    omega
  have hu : ¬ (4:ℤ)*w.norm < 4*(K:ℤ)-1 := fun h => hwi (small_real hk h)
  refine ⟨hN,by omega,hwi,htr,?_⟩
  rw [he,hc]
  exact ⟨β.im,by simp only [R,im_mul,re_intCast,im_intCast,Int.cast_id,zero_mul,mul_zero,add_zero]⟩

/-- The imaginary divisibility test keeps the recovered second companion integral. -/
lemma recover_trace {α w : QuadraticAlgebra ℤ (-(K:ℤ)) 1}
    (hK : 4*K=D+1) (ha : 0 < a) (hp : 3 ≤ p)
    (hn : α.norm=2^(p-3)*(a:ℤ)^p) (hm : w.norm=(a:ℤ)*b)
    (hr : 2*(α*w^p).re+(α*w^p).im=(a:ℤ)^p)
    (hi : (a:ℤ)^p ∣ (α*w^p).im) : ∃ v : ℕ, D*v^2+1=2^(p-1)*b^p := by
  obtain ⟨v,hv⟩ := hi
  have h := tr_norm (α*w^p)
  rw [hr,hv,map_mul,map_pow,hn,hm,mul_pow (a:ℤ),show 4*(K:ℤ)-1=(D:ℤ) by omega] at h
  have ht : (2:ℤ)^(p-1)=4*2^(p-3) := by
    rw [show p-1=2+(p-3) by omega,pow_add];ring
  have hs : (D:ℤ)*(v.natAbs:ℤ)^2+1=(2:ℤ)^(p-1)*b^p := by
    rw [Int.natCast_natAbs,sq_abs,ht]
    apply mul_left_cancel₀ (show ((a:ℤ)^p)^2 ≠ 0 by positivity)
    linear_combination h
  exact ⟨v.natAbs,by exact_mod_cast hs⟩

end Trace


/-- For a fixed first element α the left side of the trace condition
is a binary form in the two integral coordinates of w. The second
base, if any, is determined by N(w)/a. -/
def H1 : Prop :=
  ∀ D K p a : ℕ, Squarefree (2*D) → D%8=7 → 4*K=D+1 → p.Prime → 7 ≤ p → 1 < a →
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    ∀ α w : R, 2*α.re+α.im=1 → α.norm=2^(p-3)*(a:ℤ)^p →
      w.im ≠ 0 → (D:ℤ) < 4*w.norm → (a:ℤ) ∣ w.norm → (a:ℤ) < w.norm →
      2*(α*w^p).re+(α*w^p).im=(a:ℤ)^p →
      (a:ℤ)^p ∣ (α*w^p).im → w.norm=(a:ℤ)^2

/-- The other case forces both p-torsion and a p-th root of the
specified prime class. In particular if h is the class number, it
forces p * orderOf [P] to divide h, and D < 4 * 2^(h/p) for h>0. -/
def H2 : Prop :=
  ∀ (D K p a b u v : ℕ) [IsDomain (QuadraticAlgebra ℤ (-(K:ℤ)) 1)],
    Squarefree (2*D) → D%8=7 → 4*K=D+1 → p.Prime → 7 ≤ p →
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
    let G := ClassGroup R
    (∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (U : FractionalIdeal R⁰ (FractionRing R))=P ∧
      ∃ t z : G, t^p=ClassGroup.mk (FractionRing R) U ∧ orderOf z=p ∧
        p * orderOf (ClassGroup.mk (FractionRing R) U) ∣ Nat.card G ∧
        (0 < Nat.card G → D < 4*2^(Nat.card G/p))) →
    1 < a → 1 < b → Odd u → Odd v → a.Coprime (D*u) → b.Coprime (D*v) →
    D*u^2+1=2^(p-1)*a^p → D*v^2+1=2^(p-1)*b^p → a=b

lemma oriented {D K p a u : ℕ} (hd : D%8=7) (hK : 4*K=D+1) (hp : 3 ≤ p)
    (ha : 1 < a) (hu : Odd u) (h : D*u^2+1=2^(p-1)*a^p) :
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
    ∃ (α : R) (I : Ideal R), 2*α.re+α.im=1 ∧ α.norm=2^(p-3)*(a:ℤ)^p ∧
      α ≠ 0 ∧ P^(p-3)*I^p=Ideal.span {α} := by
  intro R P
  obtain ⟨α,htr,ht,hn,hP⟩ := split hd hK hp ha hu h
  have hα : α ≠ 0 := by intro hz;rw [hz] at ht;norm_num at ht
  have hab : α*star α=2^(p-3)*(a:R)^p := by rw [← norm_cast,hn];push_cast;rfl
  refine ⟨α,Ideal.span {(a:R),α},ht,hn,hα,?_⟩
  rw [← show Ideal.span {(2:R),α} = P from hP]
  exact main_product htr hab

lemma class_case {D K p : ℕ} (hd : D%8=7) (hK : 4*K=D+1) (hp : p.Prime) (hp7 : 7 ≤ p)
    [IsDomain (QuadraticAlgebra ℤ (-(K:ℤ)) 1)] :
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
    let G := ClassGroup R
    ∀ (α : R) (I : Ideal R) (z : G), α ≠ 0 → P^(p-3)*I^p=Ideal.span {α} →
      orderOf z=p →
      ∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
        (U : FractionalIdeal R⁰ (FractionRing R))=P ∧
        ∃ t z : G, t^p=ClassGroup.mk (FractionRing R) U ∧ orderOf z=p ∧
          p * orderOf (ClassGroup.mk (FractionRing R) U) ∣ Nat.card G ∧
          (0 < Nat.card G → D < 4*2^(Nat.card G/p)) := by
  intro R P G α I z hα hI hz
  let Q : Ideal R := Ideal.span {(2:R),⟨-1,1⟩}
  have ht2 : (2:R) ≠ 0 := by
    intro h
    have hh := congrArg QuadraticAlgebra.re h
    norm_num [R] at hh
  have hk : K%2=0 := by omega
  have hpair : P*Q=Ideal.span {2} := split_pair hk
  obtain ⟨U,hU,g,hg⟩ := class_cube (by omega : 3 ≤ p) ht2 hα hpair hI
  have hc : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  obtain ⟨t,ht⟩ := coprime_root hg (dvd_refl p) hc
  have hdiv := fixed_index hp ht hz
  refine ⟨U,hU,t,z,ht,hz,hdiv,?_⟩
  intro hcard
  obtain ⟨k,hk'⟩ := hdiv
  let y := ClassGroup.mk (FractionRing R) U
  have he : Nat.card G=p*(orderOf y*k) := by rw [← mul_assoc];exact hk'
  have hi : Nat.card G/p=orderOf y*k := by
    rw [he,Nat.mul_div_cancel_left _ hp.pos]
  have hpos : 0 < Nat.card G/p := by
    rw [hi]
    exact Nat.pos_of_ne_zero (by intro h0;rw [h0,mul_zero] at he;omega)
  apply class_lower hK (by omega) hk hpos U hU
  exact orderOf_dvd_iff_pow_eq_one.mp ⟨k,hi⟩

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H3_R1.H2 := by
  intro traceCase torsionCase D p a b u v hs hd hp hp7 ha hb hu hv hca hcb hA hB
  by_contra hne
  let K := (D+1)/4
  have hK : 4*K=D+1 := by unfold K;omega
  have hk2 : K%2=0 := by omega
  have hk : 2 ≤ K := by omega
  let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
  have : IsDomain R := type_domain hk
  let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
  let Q : Ideal R := Ideal.span {(2:R),⟨-1,1⟩}
  obtain ⟨α,I,hta,hna,hα,hi⟩ := oriented hd hK (by omega : 3 ≤ p) ha hu hA
  obtain ⟨β,J,htb,hnb,hβ,hj⟩ := oriented hd hK (by omega : 3 ≤ p) hb hv hB
  obtain ⟨_,hcon,hpair⟩ := prime_data hk2
  change P^(p-3)*I^p=Ideal.span {α} at hi
  change P^(p-3)*J^p=Ideal.span {β} at hj
  change Ideal.map (starRingEnd R) P=Q at hcon
  change P*Q=Ideal.span {2} at hpair
  have hj' := congrArg (Ideal.map (starRingEnd R)) hj
  rw [Ideal.map_mul,Ideal.map_pow,Ideal.map_pow,hcon,Ideal.map_span,
      Set.image_singleton,starRingEnd_apply] at hj'
  have hz : α*star β ≠ 0 := mul_ne_zero hα (by simpa using hβ)
  rcases cross_dichotomy hp hpair hi hj' hz with hcross|⟨z,hz'⟩
  · have hop := hp.odd_of_ne_two (by omega)
    obtain ⟨w,hw⟩ := cross_element hk hop hna hcross
    obtain ⟨hn,hl,hwi,ht,hdiv⟩ := cross_large hk hK (by omega) hop hta htb hna hnb hw hne
    have hlt : (a:ℤ) < w.norm := by rw [hn];nlinarith
    have he := traceCase D K p a hs hd hK hp hp7 ha α w hta hna hwi hl ⟨b,hn⟩ hlt ht hdiv
    rw [hn,sq] at he
    have := mul_left_cancel₀ (by omega : (a:ℤ) ≠ 0) he
    omega
  have hcond := class_case hd hK hp hp7 α I z hα hi hz'
  exact hne (torsionCase D K p a b u v hs hd hK hp hp7 hcond ha hb hu hv hca hcb hA hB)

end OMA.R_arxiv_1801_04770_R2_H3_R1_H2_R1
