import OMAReductions.R_arxiv_1801_04770_R2_H3_R1_H1_R2
import Mathlib

/-!
# Prime twists with a dependent or independent pair of point classes

Write p=2m+1, α=2+u√(-2d) and Z=2^m α. The ideal
J=(2,α)(a,α) satisfies J^p=(Z). If J is principal, the imaginary
coordinate of a generator divides u, giving (a-2)w²+2=a^p in integers.
The elementary Pell input H1 thus gives a nonzero p-class for each point.

If the two classes are independent, the class number is divisible by p².
Otherwise J_a^j J_b is principal for some 1≤j<p. A generator w, up to
sign, satisfies w^p=Z_a^j Z_b. This yields a list of p-1 binary forms
computed from the first point alone. The converse norm calculation is
included to describe exactly how an integral second point is recovered.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383195
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383439
namespace OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H3_R1

open scoped nonZeroDivisors
open OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2

section Groups

lemma relation_or_rank {G : Type*} [CommGroup G] {x y : G} {p : ℕ}
    (hp : p.Prime) (hx : orderOf x=p) (hy : orderOf y=p) :
    (∃ j : ℕ, 0 < j ∧ j < p ∧ x^j*y=1) ∨
      (y ∉ Subgroup.zpowers x ∧ p^2 ∣ Nat.card G) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hxp := (orderOf_eq_prime_iff.mp hx).1
  obtain ⟨hyp,hy1⟩ := orderOf_eq_prime_iff.mp hy
  by_cases hh : y ∈ Subgroup.zpowers x
  · left
    have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,hxp⟩
    have hmem := hfin.mem_zpowers_iff_mem_range_orderOf.mp
      ((Subgroup.zpowers x).inv_mem hh)
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hmem
    have hj0 : j ≠ 0 := by
      intro hz
      rw [hz,pow_zero] at he
      exact hy1 (by simpa using congrArg Inv.inv he.symm)
    exact ⟨j,Nat.pos_of_ne_zero hj0,hx ▸ Finset.mem_range.mp hj,by rw [he,inv_mul_cancel]⟩
  right
  let S := Subgroup.zpowers x
  let π : G →* G ⧸ S := QuotientGroup.mk' S
  have ho : orderOf (π y)=p := by
    apply orderOf_eq_prime
    · rw [← map_pow,hyp,map_one]
    intro h
    exact hh ((QuotientGroup.eq_one_iff y).mp h)
  have hc : p ∣ Nat.card (G ⧸ S) := ho ▸ orderOf_dvd_natCard (π y)
  refine ⟨hh,?_⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup S,
    show Nat.card S = p from (Nat.card_zpowers x).trans hx,sq]
  exact mul_dvd_mul_right hc _

variable {R : Type} [CommRing R] [IsDomain R]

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

lemma joint {I J : Ideal R} {p j : ℕ} {Z T : R}
    (hI : I^p=Ideal.span {Z}) (hJ : J^p=Ideal.span {T})
    {U V : (FractionalIdeal R⁰ (FractionRing R))ˣ}
    (hu : (U : FractionalIdeal R⁰ (FractionRing R))=I)
    (hv : (V : FractionalIdeal R⁰ (FractionRing R))=J)
    (he : ClassGroup.mk (FractionRing R) U ^ j * ClassGroup.mk (FractionRing R) V=1) :
    ∃ w : R, Associated (w^p) (Z^j*T) := by
  have hu' : (↑(U^j*V) : FractionalIdeal R⁰ (FractionRing R))=↑(I^j*J) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,hu,hv,FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow]
  rw [← map_pow,← map_mul] at he
  obtain ⟨w,_,hw⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hu').mp he
  refine ⟨w,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow,← hw,mul_pow,pow_right_comm I j p,hI,hJ,
    Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

end Groups

section Points
open Zsqrtd

lemma strip_unit {d p : ℕ} (hd : 0 < d) (ho : Odd p)
    {Z : Zsqrtd (-(2*(d:ℤ)))} (h : ∃ w, Associated (w^p) Z) :
    ∃ w, w^p=Z := by
  obtain ⟨w,u,hu⟩ := h
  rcases sign_unit (by omega : -(2*(d:ℤ)) ≤ -2) u with he|he
  · rw [he,mul_one] at hu
    exact ⟨w,hu⟩
  rw [he,mul_neg_one] at hu
  exact ⟨-w,by rw [ho.neg_pow,hu]⟩

lemma point_norm {d a p m u : ℕ} (hm : p=2*m+1) (h : d*u^2+2=a^p) :
    let α : Zsqrtd (-(2*(d:ℤ))) := ⟨2,(u:ℤ)⟩
    (2^m*α).norm=(2*(a:ℤ))^p := by
  intro α
  have hh : α.norm=2*(a:ℤ)^p := by
    have hv : (d:ℤ)*u^2+2=(a:ℤ)^p := by exact_mod_cast h
    dsimp only [α,Zsqrtd.norm_def]
    linarith only [hv]
  have h2 : (2:Zsqrtd (-(2*(d:ℤ)))).norm=4 := by norm_num [Zsqrtd.norm_def]
  rw [Zsqrtd.norm_mul,norm_pow_int,h2,hh,mul_pow]
  rw [show (4:ℤ)=2^2 by norm_num,← pow_mul,hm,pow_succ (2:ℤ)]
  ring


lemma point_class {d a p m u : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (pell : ∀ (A r : ℕ) (w : ℤ), 2 < A → Odd A → 0 < r →
      (A:ℤ)^(2*r+1)=2+((A:ℤ)-2)*w^2 → A=3 ∧ r=1)
    (hd : 0 < d) (hp : p.Prime) (hm : p=2*m+1) (hp7 : 7 ≤ p)
    (ha : 2 < a) (hao : Odd a) (h : d*u^2+2=a^p) :
    let R := Zsqrtd (-(2*(d:ℤ)))
    let α : R := ⟨2,(u:ℤ)⟩
    ∃ (J : Ideal R) (W : (FractionalIdeal R⁰ (FractionRing R))ˣ),
      J^p=Ideal.span {2^m*α} ∧
      (W : FractionalIdeal R⁰ (FractionRing R))=J ∧
      orderOf (ClassGroup.mk (FractionRing R) W)=p := by
  intro R α
  have : IsDomain R := by unfold R;infer_instance
  have hco : IsCoprime (a:R) 2 := by
    have hh := (hao.coprime_two_right.isCoprime).map (Int.castRingHom R)
    simpa using hh
  have htr : α+star α=4 := by ext <;> norm_num [α,R]
  have hh : α.norm=2*(a:ℤ)^p := by
    have hv : (d:ℤ)*u^2+2=(a:ℤ)^p := by exact_mod_cast h
    dsimp only [α,R,Zsqrtd.norm_def]
    linarith only [hv]
  have hnn : α*star α=2*(a:R)^p := by
    rw [← Zsqrtd.norm_eq_mul_conj,hh]
    push_cast
    rfl
  let J := Ideal.span {(2:R),α} * Ideal.span {(a:R),α}
  have hJ : J^p=Ideal.span {2^m*α} := ideal_power hco htr hnn hm
  have hz : (2^m*α).norm=(2*(a:ℤ))^p := point_norm hm h
  have h0 : 2^m*α ≠ 0 := by
    intro he
    rw [he,Zsqrtd.norm_zero] at hz
    exact (show (0:ℤ) < (2*(a:ℤ))^p by positivity).ne hz
  have hnp : ¬ ∃ b, J=Ideal.span {b} := by
    rintro ⟨b,hb⟩
    have hj := hJ
    rw [hb,Ideal.span_singleton_pow] at hj
    have hop : Odd p := ⟨m,hm⟩
    obtain ⟨w,hw⟩ := strip_unit hd hop
      (Z:=2^m*α) ⟨b,Ideal.span_singleton_eq_span_singleton.mp hj⟩
    have hw' : w.norm=2*(a:ℤ) := by
      apply hop.pow_injective
      change w.norm^p=(2*(a:ℤ))^p
      rw [← norm_pow_int,hw,hz]
    have he : w^(2*m+1)=(((2:ℤ)^m:ℤ):R)*α := by
      rw [← hm,Int.cast_pow,Int.cast_ofNat]
      exact hw
    have hr := root_real (a:=a) (m:=m) (d:=d) (y:=u) w he hw'
    have hs : (a:ℤ)-2=(d:ℤ)*w.im^2 := by
      rw [Zsqrtd.norm_def] at hw'
      rcases hr with hr|hr <;> rw [hr] at hw' <;> linarith only [hw']
    have ho : Odd w.im := by
      rcases Int.even_or_odd w.im with he'|he'
      · obtain ⟨v,hv⟩ := he'
        have ht : (a:ℤ)-2=4*((d:ℤ)*v^2) := by rw [hs,hv];ring
        have := Nat.odd_iff.mp hao
        omega
      exact he'
    have hc : IsCoprime w.im 2 := by
      obtain ⟨t,ht⟩ := ho
      exact ⟨1,-t,by rw [ht];ring⟩
    have hdiv := im_dvd_pow w (dvd_refl w.im) (2*m+1)
    rw [he,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,add_zero] at hdiv
    obtain ⟨v,hv⟩ := (hc.pow_right (n:=m)).dvd_of_dvd_mul_left hdiv
    change (u:ℤ)=w.im*v at hv
    have heq : (a:ℤ)^(2*m+1)=2+((a:ℤ)-2)*v^2 := by
      have hi : (d:ℤ)*u^2+2=(a:ℤ)^p := by exact_mod_cast h
      rw [← hm,← hi,hs,hv];ring
    have := (pell a m v ha hao (by omega) heq).2
    omega
  obtain ⟨W,hW,hw⟩ := ideal_class hp h0 hJ hnp
  exact ⟨J,W,hJ,hW,hw⟩

lemma linked_equations {d a b p m j u v : ℕ} (hm : p=2*m+1)
    (ha : d*u^2+2=a^p) (hb : d*v^2+2=b^p) :
    let R := Zsqrtd (-(2*(d:ℤ)))
    let Z : R := 2^m*⟨2,(u:ℤ)⟩
    let T : R := 2^m*⟨2,(v:ℤ)⟩
    let K := (2*(a:ℤ))^j
    ∀ w : R, w^p=Z^j*T →
    w.norm=2*K*b ∧ (star Z^j*w^p).re=2*(2:ℤ)^m*K^p ∧
    (2:ℤ)^m*K^p ∣ (star Z^j*w^p).im := by
  intro R Z T K w hw
  have hz : Z.norm=(2*(a:ℤ))^p := point_norm hm ha
  have ht : T.norm=(2*(b:ℤ))^p := point_norm hm hb
  have hop : Odd p := ⟨m,hm⟩
  have hh : w.norm=2*K*b := by
    apply hop.pow_injective
    change w.norm^p=(2*K*b)^p
    rw [← norm_pow_int,hw,Zsqrtd.norm_mul,norm_pow_int,hz,ht,
      show 2*K*b=K*(2*b) by ring,mul_pow K]
    unfold K
    rw [pow_right_comm (2*(a:ℤ)) p j]
  have he : star Z^j*w^p=(((2:ℤ)^m*K^p:ℤ):R)*⟨2,(v:ℤ)⟩ := by
    rw [hw,← mul_assoc,← mul_pow,mul_comm (star Z),← Zsqrtd.norm_eq_mul_conj,hz]
    unfold K T
    rw [pow_right_comm (2*(a:ℤ)) j p]
    rw [← Int.cast_pow,Int.cast_mul,Int.cast_pow (2:ℤ) m,Int.cast_ofNat]
    ac_rfl
  rw [he,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast]
  exact ⟨hh,by dsimp;ring,⟨v,by dsimp;ring⟩⟩

end Points


/-- The two coordinate tests recover a point with base b whenever
the norm quotient is 2b. This also tracks the integrality condition. -/
lemma recover_point {d a b p m j u : ℕ} (hm : p=2*m+1)
    (ha : d*u^2+2=a^p) (ha' : 2 < a) :
    let R := Zsqrtd (-(2*(d:ℤ)))
    let Z : R := 2^m*⟨2,(u:ℤ)⟩
    let K := (2*(a:ℤ))^j
    ∀ w : R, w.norm=2*K*b → (star Z^j*w^p).re=2*(2:ℤ)^m*K^p →
      (2:ℤ)^m*K^p ∣ (star Z^j*w^p).im → ∃ v : ℕ, d*v^2+2=b^p := by
  intro R Z K w hn hr hi
  obtain ⟨v,hv⟩ := hi
  have hz : Z.norm=(2*(a:ℤ))^p := point_norm hm ha
  have hc : (star Z^j*w^p).norm=K^p*(2*K*b)^p := by
    rw [Zsqrtd.norm_mul,norm_pow_int,norm_pow_int,Zsqrtd.norm_conj,hz,hn]
    unfold K
    rw [pow_right_comm (2*(a:ℤ)) p j]
  have he : ((2:ℤ)*((2:ℤ)^m*K^p)^2)*((d:ℤ)*v^2+2)=
      (2*((2:ℤ)^m*K^p)^2)*(b:ℤ)^p := by
    rw [Zsqrtd.norm_def,hr,hv,mul_pow (2*K),mul_pow (2:ℤ) K] at hc
    rw [show (2:ℤ)^p=2*((2:ℤ)^m)^2 by
      rw [hm,pow_succ,show 2*m=m*2 by ring,pow_mul];ring] at hc
    linear_combination hc
  have hk : 0 < K := by unfold K;positivity
  have hf := mul_left_cancel₀ (by positivity : (2:ℤ)*((2:ℤ)^m*K^p)^2 ≠ 0) he
  refine ⟨v.natAbs,?_⟩
  have hh : (d:ℤ)*(v.natAbs:ℤ)^2+2=(b:ℤ)^p := by
    rw [Int.natCast_natAbs,sq_abs,hf]
  exact_mod_cast hh

/-- Single-point descent, without a class group in the statement. -/
def H1 : Prop :=
  ∀ (A m : ℕ) (w : ℤ), 2 < A → Odd A → 0 < m →
    (A:ℤ)^(2*m+1)=2+((A:ℤ)-2)*w^2 → A=3 ∧ m=1

/-- The dependent branch. The forms, right sides and modulus are all
specified by one point and 0 < j < p. There is no second input point. -/
def H2 : Prop :=
  ∀ d p m a u j : ℕ, 300 < d → Squarefree d → Odd d → p.Prime →
    7 ≤ p → p=2*m+1 → 2 < a → Odd a → d*u^2+2=a^p → 0 < j → j < p →
    let R := Zsqrtd (-(2*(d:ℤ)))
    let Z : R := 2^m*⟨2,(u:ℤ)⟩
    let K := (2*(a:ℤ))^j
    ∀ w : R, 2*K ∣ w.norm → 4*K < w.norm →
      (star Z^j*w^p).re=2*(2:ℤ)^m*K^p →
      (2:ℤ)^m*K^p ∣ (star Z^j*w^p).im → w.norm=2*K*a

/-- The independent branch needs two distinct p-subgroups. -/
def H3 : Prop :=
  ∀ (d p a b u v : ℕ) [IsDomain (Zsqrtd (-(2*(d:ℤ))))],
    300 < d → Squarefree d → Odd d → p.Prime → 7 ≤ p →
    let G := ClassGroup (Zsqrtd (-(2*(d:ℤ))))
    p^2 ∣ Nat.card G → (∃ x y : G, orderOf x=p ∧ orderOf y=p ∧ y ∉ Subgroup.zpowers x) →
    2 < a → 2 < b → a ≠ b → Odd u → Odd v →
    a%8=(d+2)%8 → b%8=(d+2)%8 → a.Coprime (d*u) → b.Coprime (d*v) →
    d*u^2+2=a^p → d*v^2+2=b^p → False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2.H3 := by
  intro pell forms rank d p a b u v inst hd hs ho hp hp7 _ ha hb hab hu hv hma hmb hca hcb hA hB
  have hp' := hp.odd_of_ne_two (by omega)
  obtain ⟨m,hm⟩ := hp'
  have := Nat.odd_iff.mp ho
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  have hbo : Odd b := Nat.odd_iff.mpr (by omega)
  obtain ⟨I,U,hI,hU,hx⟩ := point_class pell ho.pos hp hm hp7 ha hao hA
  obtain ⟨J,V,hJ,hV,hy⟩ := point_class pell ho.pos hp hm hp7 hb hbo hB
  rcases relation_or_rank hp hx hy with ⟨j,hj,hjp,he⟩|⟨hind,hcard⟩
  · obtain ⟨w,hw⟩ := strip_unit ho.pos (show Odd p from ⟨m,hm⟩) (joint hI hJ hU hV he)
    obtain ⟨hn,hr,hi⟩ := linked_equations (j:=j) hm hA hB w hw
    let K := (2*(a:ℤ))^j
    have hk : 0 < K := by unfold K;positivity
    have hle : 4*K < w.norm := by
      rw [hn]
      change 4*K < 2*K*b
      nlinarith only [mul_pos hk (show (0:ℤ) < (b:ℤ)-2 by omega)]
    have hf := forms d p m a u j hd hs ho hp hp7 hm ha hao hA hj hjp w ⟨b,hn⟩ hle hr hi
    have eq : (b:ℤ)=a := mul_left_cancel₀ (show 2*K ≠ 0 by positivity) (hn.symm.trans hf)
    omega
  exact rank d p a b u v hd hs ho hp hp7 hcard ⟨_,_,hx,hy,hind⟩ ha hb hab hu hv hma hmb hca hcb hA hB

end OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H3_R1
