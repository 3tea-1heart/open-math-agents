import OMAReductions.R_arxiv_1801_04770_R2_H1_R3
import Mathlib

/-!
# The class of a fixed ideal above two

Change the sign of the odd companion to choose a trace-one element
α congruent to z modulo 2, in the order with z²=z-K. Then
P=(2,z), I=(A,α) satisfy P^(e-3) I^e = (α). The class of P cubed
is an e-th power. This gives a root of every order dividing e
coprime to 3. When 3 divides e, a cube of ideals additionally
forces nontrivial 3-torsion by the cubic trace identity.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383020
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383439
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384412

namespace OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1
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
  · ext <;> simp [α] <;> omega
  · have h₁ : (D:ℤ)*(u:ℤ)^2+1=2^(e-1)*(a:ℤ)^e := by exact_mod_cast hs
    have h₂ : (2:ℤ)^(e-1)=4*2^(e-3) := by
      rw [show e-1=2+(e-3) by omega,pow_add];ring
    have h₃ := tr_norm α
    rw [htr,show 4*(K:ℤ)-1=(D:ℤ) by omega,show α.im=v from rfl,ht] at h₃
    rw [h₂] at h₁
    linarith only [h₃,h₁]
  · have h₄ : α=(⟨0,1⟩ : (QuadraticAlgebra ℤ (-(K:ℤ)) 1))+2*⟨-t,2*t⟩ := by
      ext <;> simp [α,hv] <;> ring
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

end Classes

lemma triple_class {R : Type} [CommRing R] [IsDomain R] {α : R}
    {I P : Ideal R} {e : ℕ} (he : 3≤e) (h3 : 3 ∣ e) (hα : α ≠ 0)
    (hi : P^(e-3)*I^e=Ideal.span {α})
    (hno : ∀ x : R, ¬Associated (x^3) α) :
    ∃ h : ClassGroup R, orderOf h=3 := by
  obtain ⟨m,hm⟩ := h3
  let J := P^(m-1)*I^m
  have heq : J^3 = Ideal.span {α} := by
    unfold J
    rw [mul_pow,← pow_mul,← pow_mul,show (m-1)*3=e-3 by omega,show m*3=e by omega,hi]
  have hJ : IsUnit (J : FractionalIdeal R⁰ (FractionRing R)) := by
    apply (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
    rw [← FractionalIdeal.coeIdeal_pow,heq]
    exact principal_unit hα
  let W := hJ.unit
  have hW : (W : FractionalIdeal R⁰ (FractionRing R)) = J := hJ.unit_spec
  have hW3 : (↑(W^3) : FractionalIdeal R⁰ (FractionRing R)) = ↑(J^3) := by
    rw [Units.val_pow_eq_pow_val,hW,FractionalIdeal.coeIdeal_pow]
  let h := ClassGroup.mk (FractionRing R) W
  have hh : h^3=1 := by
    unfold h
    rw [← map_pow]
    exact (ClassGroup.mk_eq_one_of_coe_ideal hW3).mpr ⟨α,hα,heq⟩
  refine ⟨h,?_⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr hh) with h1|h1
  · have hg : h=1 := orderOf_eq_one_iff.mp h1
    obtain ⟨x,_,hx⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hW).mp hg
    rw [hx,Ideal.span_singleton_pow] at heq
    exact (hno x (Ideal.span_singleton_eq_span_singleton.mp heq)).elim
  exact h1

lemma trace_not_cube {K : ℕ} (hk : 2≤K) {α : QuadraticAlgebra ℤ (-(K:ℤ)) 1}
    (ht : 2*α.re+α.im=1) (x : QuadraticAlgebra ℤ (-(K:ℤ)) 1) :
    ¬Associated (x^3) α := by
  rintro ⟨v,hv⟩
  have h : ∃ w : QuadraticAlgebra ℤ (-(K:ℤ)) 1, w^3=α := by
    rcases signs hk v with he|he
    · rw [he,mul_one] at hv
      exact ⟨x,hv⟩
    · rw [he,mul_neg_one] at hv
      exact ⟨-x,by rw [← hv];ring⟩
  obtain ⟨w,rfl⟩ := h
  let t := 2*w.re+w.im
  have he : 2*(w^3).re+(w^3).im=t*(t^2-3*w.norm) := by
    simp [t,pow_succ,norm_def]
    ring
  rw [he] at ht
  have hd : t ∣ 1 := ⟨_,ht.symm⟩
  rcases Int.isUnit_eq_one_or (isUnit_iff_dvd_one.mpr hd) with h|h
  · rw [h] at ht
    have hi := small_real hk (x:=w) (by norm_num at ht;omega)
    unfold t at h
    omega
  · rw [h] at ht
    norm_num at ht
    omega

/-- For every normalized point the class of the distinguished prime above
2 has all roots of orders dividing e and coprime to 3. If 3 divides e,
the class group has an element of order exactly 3. -/
theorem necessary {D K e a u : ℕ} [IsDomain (QuadraticAlgebra ℤ (-(K:ℤ)) 1)]
    (hd : D%8=7) (hK : 4*K=D+1) (he : 3≤e) (ha : 1<a) (hu : Odd u)
    (hs : D*u^2+1=2^(e-1)*a^e) :
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
    (∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (U : FractionalIdeal R⁰ (FractionRing R)) = P ∧
      ∀ r : ℕ, r ∣ e → Nat.Coprime 3 r →
        ∃ t : ClassGroup R, t^r=ClassGroup.mk (FractionRing R) U) ∧
    (3 ∣ e → ∃ t : ClassGroup R, orderOf t=3) := by
  let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
  let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
  let Q : Ideal R := Ideal.span {(2:R),⟨-1,1⟩}
  obtain ⟨α,htr,ht,hn,hP⟩ := split hd hK he ha hu hs
  let I : Ideal R := Ideal.span {(a:R),α}
  have hα : α≠0 := by
    intro hz
    rw [hz] at ht
    norm_num at ht
  have hab : α*star α = 2^(e-3)*(a:R)^e := by
    rw [← norm_cast,hn];push_cast;rfl
  have hm : P^(e-3)*I^e=Ideal.span {α} := by
    rw [← show Ideal.span {(2:R),α} = P from hP]
    exact main_product htr hab
  have hp : P*Q=Ideal.span {2} := split_pair (by omega : K%2=0)
  have ht2 : (2:R) ≠ 0 := by
    intro h
    have hh := congrArg QuadraticAlgebra.re h
    norm_num [R] at hh
  obtain ⟨U,hU,g,hg⟩ := class_cube he ht2 hα hp hm
  exact ⟨⟨U,hU,fun _ hr hc => coprime_root hg hr hc⟩,
    fun h3 => triple_class he h3 hα hm (trace_not_cube (by omega : 2≤K) ht)⟩

/-- The small twists, with the boundary parameter retained. -/
def H1 : Prop :=
  ∀ D e A u : ℕ, Squarefree D → D%8=7 → D≤300 → (e=8 ∨ e=10 ∨ e=12) →
    1<A → Odd u → D*u^2+1=2^(e-1)*A^e → D=127 ∧ e=8

/-- One explicit quartic. The boundary x=1 is excluded. -/
def H2 : Prop := ∀ x y : ℕ, 1<x → 127*y^2+1 ≠ 128*x^4

/-- The fixed class constraints depend on D and e alone, independently of
the size or factorization of either base. -/
def H3 : Prop :=
  ∀ (D K e A B u v : ℕ) [IsDomain (QuadraticAlgebra ℤ (-(K:ℤ)) 1)],
    Squarefree (2*D) → D%8=7 → 4*K=D+1 → 300<D → (e=8 ∨ e=10 ∨ e=12) →
    let R := QuadraticAlgebra ℤ (-(K:ℤ)) 1
    let P : Ideal R := Ideal.span {(2:R),⟨0,1⟩}
    (∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (U : FractionalIdeal R⁰ (FractionRing R)) = P ∧
      ∃ t : ClassGroup R, t^(if e=12 then 4 else e) = ClassGroup.mk (FractionRing R) U) →
    (e=12 → ∃ t : ClassGroup R, orderOf t=3) →
    1<A → 1<B → Odd u → Odd v → A.Coprime (D*u) → B.Coprime (D*v) →
    D*u^2+1=2^(e-1)*A^e → D*v^2+1=2^(e-1)*B^e → A=B

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R2_H1_R3.H3 := by
  intro small quartic large D e A B u v hD hd he ha hb hu hv hca hcb hA hB
  rcases le_or_gt D 300 with hl|hl
  · have hh : Squarefree D := hD.squarefree_of_dvd (dvd_mul_left D 2)
    obtain ⟨h₁,h₂⟩ := small D e A u hh hd hl he ha hu hA
    rw [h₁,h₂] at hA
    exfalso
    apply quartic (A^2) u (by nlinarith)
    rw [hA]
    ring
  let K := (D+1)/4
  have hK : 4*K=D+1 := by unfold K;omega
  have : IsDomain (QuadraticAlgebra ℤ (-(K:ℤ)) 1) := type_domain (by omega)
  obtain ⟨⟨U,hU,hr⟩,ht⟩ := necessary hd hK (by omega : 3≤e) ha hu hA
  have hdv : (if e=12 then 4 else e) ∣ e := by
    rcases he with rfl|rfl|rfl <;> decide
  have hco : Nat.Coprime 3 (if e=12 then 4 else e) := by
    rcases he with rfl|rfl|rfl <;> decide
  exact large D K e A B u v hD hd hK hl he ⟨U,hU,hr _ hdv hco⟩
    (fun h => ht (by rw [h];decide)) ha hb hu hv hca hcb hA hB

end OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1
