import OMAReductions.R_arxiv_1801_04770_R2_H2_R1_H2_R2
import Mathlib

/-!
# Small even squarefree parts via a prime ideal above two

For D = 4K-1 and D = 7 modulo 8, the maximal order has a basis
1,z with z²=z-K. A trace-one element of norm 2^(e-3) A^e
orients the two prime ideals above 2. We reduce the inverse of
the odd or even norm-A ideal. No bound on A is used.
The table covers e = 9, 15, 25 and 32 squarefree D up to 300.
At D=167 and e=9 descend once to a cube. Only D=255, e=9
is retained for the separate cubic.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385668
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385008
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383020
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383779
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384546

namespace OMA.SmallSplitOdd

open QuadraticAlgebra

abbrev RingD (K : ℕ) := QuadraticAlgebra ℤ (-(K:ℤ)) 1

def conjI {K : ℕ} (J : Ideal (RingD K)) := Ideal.map (starRingEnd (RingD K)) J
def box (K c : ℕ) (b : ℤ) : Ideal (RingD K) := Ideal.span {(c:RingD K),⟨b,1⟩}
def leftP (K : ℕ) := box K 2 0
def rightP (K : ℕ) := box K 2 (-1)

def represents {K : ℕ} (I : Ideal (RingD K)) (c : ℕ) (b : ℤ) :=
  (∃ w : RingD K, w ≠ 0 ∧ I * box K c b = Ideal.span {w}) ∧
  box K c b * conjI (box K c b) = Ideal.span {(c:RingD K)}

section Norm
variable {K : ℕ}

lemma tr_norm (x : RingD K) :
    (2*x.re+x.im)^2+(4*(K:ℤ)-1)*x.im^2 = 4*x.norm := by
  rw [norm_def]; ring

lemma nonneg (hk : 2 ≤ K) (x : RingD K) : 0 ≤ x.norm := by
  have hp : (0:ℤ) ≤ 4*(K:ℤ)-1 := by omega
  nlinarith only [tr_norm x,sq_nonneg (2*x.re+x.im),mul_nonneg hp (sq_nonneg x.im)]

lemma small_real (hk : 2 ≤ K) {x : RingD K} (h : 4*x.norm < 4*(K:ℤ)-1) :
    x.im = 0 := by
  by_contra hx
  have h1 : 1 ≤ x.im^2 := by have := sq_pos_of_ne_zero hx;omega
  have hp : (0:ℤ) ≤ 4*(K:ℤ)-1 := by omega
  nlinarith only [tr_norm x,h,sq_nonneg (2*x.re+x.im),mul_le_mul_of_nonneg_left h1 hp]

lemma type_domain (hk : 2 ≤ K) : IsDomain (RingD K) := by
  have hz (x : RingD K) (hx : x.norm=0) : x=0 := by
    have hi := small_real hk (x:=x) (by omega)
    rw [norm_def,hi] at hx
    ext
    · change x.re=0
      nlinarith
    exact hi
  have : NoZeroDivisors (RingD K) := by
    constructor
    intro x y h
    have hh := congrArg QuadraticAlgebra.norm h
    rw [map_mul,QuadraticAlgebra.norm_zero,mul_eq_zero] at hh
    exact Or.imp (hz x) (hz y) hh
  exact NoZeroDivisors.to_isDomain _

lemma signs (hk : 2 ≤ K) (u : (RingD K)ˣ) :
    (u:RingD K) = 1 ∨ (u:RingD K) = -1 := by
  let w : RingD K := u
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

lemma norm_cast (x : RingD K) : (x.norm:RingD K) = x*star x := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star];rfl

lemma scalar_nonzero {n : ℕ} (hn : 0<n) : (n:RingD K) ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.re h
  simp at hh
  omega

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



lemma principal_cancel [IsDomain R] {I J : Ideal R} {x : R} (hx : x ≠ 0)
    (h : I*J = Ideal.span {x}) (hi : ∃ a, I = Ideal.span {a}) :
    ∃ b, J = Ideal.span {b} := by
  obtain ⟨a,rfl⟩ := hi
  have hm : x ∈ Ideal.span {a} * J := by rw [h]; exact Ideal.subset_span (by simp)
  obtain ⟨b,_,hb⟩ := Ideal.mem_span_singleton_mul.mp hm
  have ha : a ≠ 0 := fun e => hx (by rw [← hb,e,zero_mul])
  refine ⟨b,(Ideal.span_singleton_mul_right_inj ha).mp ?_⟩
  rw [h,Ideal.span_singleton_mul_span_singleton,hb]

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

section Gauss
open QuadraticAlgebra

variable {d : ℕ}

lemma conj_mul (I J : Ideal (RingD d)) :
    conjI (I*J) = conjI I * conjI J := Ideal.map_mul _ _ _

lemma conj_pow (I : Ideal (RingD d)) (m : ℕ) :
    conjI (I^m) = conjI I ^ m := by
  unfold conjI
  rw [Ideal.map_pow]

lemma conj_one (x : RingD d) :
    conjI (Ideal.span {x}) = Ideal.span {star x} := by
  unfold conjI
  rw [Ideal.map_span,Set.image_singleton,starRingEnd_apply]

lemma conj_pair (c : ℕ) (x : RingD d) :
    conjI (Ideal.span {(c:RingD d),x}) = Ideal.span {(c:RingD d),star x} := by
  unfold conjI
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,starRingEnd_apply]

lemma conj_box (d c : ℕ) (b : ℤ) :
    conjI (box d c b) = box d c (-b-1) := by
  unfold box
  rw [conj_pair,show star (⟨b,1⟩ : RingD d) = -(⟨-b-1,1⟩ : RingD d) by
    ext <;> simp; ring,Ideal.span_pair_neg]

lemma nonzero_second (d : ℕ) (b : ℤ) : (⟨b,1⟩ : RingD d) ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.im h
  norm_num at hh

lemma multiply_pair {c k : ℕ} {b : ℤ} (hn : b^2+b+(d:ℤ)=(c:ℤ)*k) :
    (⟨b,1⟩ : RingD d) * ⟨-b-1,1⟩ = -((k:RingD d)*c) := by
  ext <;> simp <;> linarith

lemma box_shift (d c : ℕ) (b t : ℤ) :
    box d c (b+c*t) = box d c b := by
  unfold box
  have h : (⟨b+(c:ℤ)*t,1⟩ : RingD d) = ⟨b,1⟩ + (c:RingD d)*(t:ℤ) := by
    ext <;> simp
  rw [h,Ideal.span_pair_add_left_mul]

lemma box_step {c k : ℕ} {b : ℤ} (hn : b^2+b+(d:ℤ)=(c:ℤ)*k) :
    Ideal.span {(⟨b,1⟩ : RingD d)} * box d k (-b-1) =
      Ideal.span {(k:RingD d)} * box d c b := by
  unfold box
  rw [Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup,Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton,multiply_pair hn,Ideal.span_singleton_neg]
  rw [mul_comm (⟨b,1⟩ : RingD d) (k:RingD d),sup_comm]

lemma shift_rep {I : Ideal (RingD d)} {c : ℕ} {b : ℤ}
    (hi : represents I c b) (t : ℤ) : represents I c (b+c*t) := by
  unfold represents
  rw [box_shift]
  exact hi

lemma swap_rep [IsDomain (RingD d)] {I : Ideal (RingD d)} {c k : ℕ} {b : ℤ}
    (hi : represents I c b) (hk : 0 < k) (hn : b^2+b+(d:ℤ)=(c:ℤ)*k) :
    represents I k (-b-1) := by
  obtain ⟨⟨w,hw,hI⟩,hN⟩ := hi
  let q : RingD d := ⟨b,1⟩
  have hq : q ≠ 0 := nonzero_second d b
  have h₁ : Ideal.span {q} * box d k (-b-1) =
      Ideal.span {(k:RingD d)} * box d c b := box_step hn
  have h₂ : Ideal.span {star q} * conjI (box d k (-b-1)) =
      Ideal.span {(k:RingD d)} * conjI (box d c b) := by
    have h := congrArg conjI h₁
    rwa [conj_mul,conj_mul,conj_one,conj_one,star_natCast] at h
  have hh : Ideal.span {q} * (I*box d k (-b-1)) = Ideal.span {(k:RingD d)*w} := by
    rw [mul_left_comm _ I,h₁,mul_left_comm I,hI,Ideal.span_singleton_mul_span_singleton]
  have hnz : (k:RingD d)*w ≠ 0 := mul_ne_zero (scalar_nonzero hk) hw
  obtain ⟨u,hu⟩ := principal_cancel hnz hh ⟨q,rfl⟩
  have hu' : u ≠ 0 := by
    rw [hu,Ideal.span_singleton_mul_span_singleton] at hh
    intro e
    rw [e,mul_zero,Ideal.span_singleton_eq_bot.mpr rfl] at hh
    exact hnz (Ideal.span_singleton_eq_bot.mp hh.symm)
  refine ⟨⟨u,hu',hu⟩,?_⟩
  have hz : q*star q ≠ 0 := mul_ne_zero hq (star_ne_zero.mpr hq)
  apply (Ideal.span_singleton_mul_right_inj hz).mp
  rw [← Ideal.span_singleton_mul_span_singleton,mul_mul_mul_comm,h₁,h₂,mul_mul_mul_comm,hN]
  have hqq : q*star q = (k:RingD d)*c := by
    rw [← norm_cast]
    have H : q.norm=(k:ℤ)*c := by dsimp [q,QuadraticAlgebra.norm_def];linarith
    rw [H];push_cast;rfl
  rw [Ideal.span_singleton_mul_span_singleton q (star q),hqq,
      ← Ideal.span_singleton_mul_span_singleton]
  ac_rfl

lemma reduce_small [IsDomain (RingD d)] {I : Ideal (RingD d)} (hd : 0 < d) (hu : d ≤ 75)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (h : represents I a b)
    (hn : (a:ℤ) ∣ b^2+b+(d:ℤ)) :
    ∃ (c : ℕ) (r : ℤ), 0 < c ∧ c ≤ 10 ∧ (2*r+1).natAbs ≤ c ∧
      (c:ℤ)^2 ≤ r^2+r+(d:ℤ) ∧ (c:ℤ) ∣ r^2+r+(d:ℤ) ∧ represents I c r := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    let r := b.bmod a
    have hr : r = b+(a:ℤ)*(-(b.bdiv a)) := by
      unfold r
      rw [Int.bmod_eq_self_sub_mul_bdiv]
      ring
    have hh : represents I a r := by rw [hr];exact shift_rep h _
    have h0 : (2*r+1).natAbs ≤ a := by
      have h1 := Int.le_bmod (x:=b) ha
      have h2 := Int.bmod_lt (x:=b) ha
      unfold r
      omega
    have hx : (a:ℤ) ∣ r^2+r+(d:ℤ) := by
      obtain ⟨q,hq⟩ := hn
      refine ⟨q-(2*b+1)*(b.bdiv a)+a*(b.bdiv a)^2,?_⟩
      rw [hr]
      linear_combination hq
    by_cases hl : (a:ℤ)^2 ≤ r^2+r+(d:ℤ)
    · have hk : (2*r+1)^2 ≤ (a:ℤ)^2 := by
        have h₁ : 0 ≤ (a:ℤ)-(2*r+1) := by omega
        have h₂ : 0 ≤ (a:ℤ)+(2*r+1) := by omega
        nlinarith only [mul_nonneg h₁ h₂]
      have hb : a ≤ 10 := by
        by_contra! hlarge
        have hg : (11:ℤ) ≤ a := by omega
        have hD : (d:ℤ) ≤ 75 := by omega
        nlinarith only [hl,hk,hD,hg]
      exact ⟨a,r,ha,hb,h0,hl,hx,hh⟩
    obtain ⟨q,hq⟩ := hx
    have hm : (0:ℤ) < a := by omega
    have hqpos : 0 < q := by
      by_contra! hq'
      have hD : (0:ℤ) < d := by omega
      nlinarith only [hq,sq_nonneg (2*r+1),hD,mul_nonpos_of_nonneg_of_nonpos hm.le hq']
    have hqsmall : q < (a:ℤ) := by
      apply (mul_lt_mul_iff_right₀ hm).mp
      rw [← hq,← sq]
      exact lt_of_not_ge hl
    let k := q.toNat
    have hk : (k:ℤ) = q := by unfold k;omega
    have hstep : r^2+r+(d:ℤ)=(a:ℤ)*k := by rw [hk,hq]
    refine ih k (by omega) (by omega) (swap_rep hh (by omega : 0 < k) hstep) ?_
    exact ⟨(a:ℤ),by rw [show (-r-1)^2+(-r-1)+(d:ℤ)=r^2+r+d by ring,hstep,mul_comm]⟩


end Gauss

section Point
open QuadraticAlgebra
variable {D K e a u : ℕ}

lemma init {α : RingD K} (h : α+star α=1) (htr : 2*α.re+α.im=1)
    (ha : 0<a) (hd : (a:ℤ) ∣ α.norm) :
    let I : Ideal (RingD K) := Ideal.span {(a:RingD K),α}
    ∃ b : ℤ, represents I a b ∧ (a:ℤ) ∣ b^2+b+K := by
  let I : Ideal (RingD K) := Ideal.span {(a:RingD K),α}
  let q := (4*(K:ℤ)-1)*α.im
  let b := q*(α.re+α.im)
  let r : RingD K := ⟨b,1⟩
  let z : RingD K := ⟨0,1⟩
  have hn : q*α.im+1=4*α.norm := by
    have h₁ := tr_norm α
    rw [htr] at h₁
    unfold q
    linarith only [h₁]
  have hdiv : (a:RingD K) ∣ (α.norm:RingD K) := by
    obtain ⟨t,ht⟩ := hd
    rw [ht,Int.cast_mul,Int.cast_natCast]
    exact dvd_mul_right _ _
  have hII : I*conjI I = Ideal.span {(a:RingD K)} := by
    unfold I
    rw [conj_pair]
    exact norm_pair h (norm_cast α ▸ hdiv)
  have he : box K a b = conjI I := by
    change Ideal.span {(a:RingD K),r} = conjI (Ideal.span {(a:RingD K),α})
    rw [conj_pair]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (RingD K) := Ideal.span {(a:RingD K),star α}
      have hh : r=(q:RingD K)*star α + (α.norm:RingD K)*(4*z) := by
        ext <;> simp [r,b,z]; linarith only [hn]
      rw [hh]
      have hm : (α.norm:RingD K) ∈ J :=
        (Ideal.span_singleton_le_iff_mem J).mpr (mem_first _ _) (Ideal.mem_span_singleton.mpr hdiv)
      exact J.add_mem (J.mul_mem_left _ (mem_second _ _)) (J.mul_mem_right _ hm)
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (RingD K) := Ideal.span {(a:RingD K),r}
      have hh : star α = (α.norm:RingD K)*(4*((α.re+α.im:ℤ):RingD K)) -
          (α.im:RingD K)*r := by
        have h₁ := congrArg (fun t : ℤ => t*(α.re+α.im)) hn
        ext <;> simp [r,b]; linarith only [h₁]
      rw [hh]
      have hm : (α.norm:RingD K) ∈ J :=
        (Ideal.span_singleton_le_iff_mem J).mpr (mem_first _ _) (Ideal.mem_span_singleton.mpr hdiv)
      exact J.sub_mem (J.mul_mem_right _ hm) (J.mul_mem_left _ (mem_second _ _))
  have hJ : box K a b * conjI (box K a b) = Ideal.span {(a:RingD K)} := by
    have hi : conjI (conjI I) = I := by
      unfold I
      rw [conj_pair,conj_pair,star_star]
    rw [he,hi,mul_comm (conjI I) I,hII]
  refine ⟨b,⟨⟨_,scalar_nonzero ha,by rw [he];exact hII⟩,hJ⟩,?_⟩
  have hm : r*star r ∈ box K a b * conjI (box K a b) := by
    apply Ideal.mul_mem_mul (mem_second _ _)
    unfold box
    rw [conj_pair]
    exact mem_second _ _
  rw [hJ,Ideal.mem_span_singleton,← norm_cast] at hm
  obtain ⟨w,hw⟩ := hm
  refine ⟨w.re,?_⟩
  have h₁ := congrArg QuadraticAlgebra.re hw
  rw [re_intCast,re_mul,re_natCast,im_natCast] at h₁
  dsimp only [r,norm_def] at h₁
  rw [Int.cast_id] at h₁
  linarith only [h₁]

lemma split (hD : D%8=7) (hK : 4*K=D+1)
    (he : 3 ≤ e) (_ha : 1 < a) (hu : Odd u) (hs : D*u^2+1=2^(e-1)*a^e) :
    ∃ α : RingD K, α+star α=1 ∧ 2*α.re+α.im=1 ∧
      α.norm=2^(e-3)*(a:ℤ)^e ∧ Ideal.span {(2:RingD K),α} = leftP K := by
  have hv : ∃ v t : ℤ, v=1+4*t ∧ v^2=(u:ℤ)^2 := by
    have h := Nat.odd_iff.mp hu
    by_cases ho : u%4=1
    · exact ⟨u,(u:ℤ)/4,by omega,rfl⟩
    exact ⟨-(u:ℤ),(-(u:ℤ)-1)/4,by omega,by ring⟩
  obtain ⟨v,t,hv,ht⟩ := hv
  let α : RingD K := ⟨-2*t,v⟩
  have htr : 2*α.re+α.im=1 := by dsimp [α];omega
  refine ⟨α,?_,htr,?_,?_⟩
  · ext <;> simp [α]; omega
  · have h₁ : (D:ℤ)*(u:ℤ)^2+1=2^(e-1)*(a:ℤ)^e := by exact_mod_cast hs
    have h₂ : (2:ℤ)^(e-1)=4*2^(e-3) := by
      rw [show e-1=2+(e-3) by omega,pow_add];ring
    have h₃ := tr_norm α
    rw [htr,show 4*(K:ℤ)-1=(D:ℤ) by omega,show α.im=v from rfl,ht] at h₃
    rw [h₂] at h₁
    linarith only [h₃,h₁]
  · have h₄ : α=(⟨0,1⟩ : RingD K)+2*⟨-t,2*t⟩ := by
      ext <;> simp [α,hv]; ring
    rw [h₄,Ideal.span_pair_add_left_mul]
    simp only [leftP,box,Nat.cast_ofNat]

end Point

def testIdeal (K e c : ℕ) (b : ℤ) : Ideal (RingD K) :=
  (rightP K)^(e-3) * (box K c b)^e

def Tr {K : ℕ} (α : RingD K) : ℤ := 2*α.re+α.im

section Data
open QuadraticAlgebra
variable {K e a c D u : ℕ} {b : ℤ}

lemma split_pair (hk : K%2=0) : leftP K * rightP K = Ideal.span {(2:RingD K)} := by
  let z : RingD K := ⟨0,1⟩
  have hc : z + star z = 1 := by ext <;> norm_num [z]
  have hd : (2:RingD K) ∣ z * star z := by
    rw [← norm_cast,show z.norm=(K:ℤ) by simp [z,norm_def]]
    obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero hk
    refine ⟨t,?_⟩
    rw [Int.cast_natCast]
    exact_mod_cast ht
  have hh := norm_pair hc hd
  rw [show star z = -(⟨-1,1⟩ : RingD K) by ext <;> norm_num [z],Ideal.span_pair_neg] at hh
  simpa only [leftP,rightP,box,Nat.cast_ofNat] using hh

lemma test_norm (hk : K%2=0) {I : Ideal (RingD K)} (hi : represents I c b) :
    testIdeal K e c b * conjI (testIdeal K e c b) =
      Ideal.span {(2:RingD K)^(e-3)*(c:RingD K)^e} := by
  have hr : conjI (rightP K)=leftP K := by
    unfold rightP leftP
    rw [conj_box]
    norm_num
  unfold testIdeal
  rw [conj_mul,conj_pow,conj_pow,hr,mul_mul_mul_comm,← mul_pow,← mul_pow,
    mul_comm (rightP K),split_pair hk,hi.2,Ideal.span_singleton_pow,
    Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

lemma link {α w : RingD K} {I : Ideal (RingD K)}
    (hk : K%2=0) (hi : I*box K c b=Ideal.span {w})
    (hp : (leftP K)^(e-3)*I^e=Ideal.span {α}) :
    Ideal.span {α} * testIdeal K e c b = Ideal.span {(2:RingD K)^(e-3)*w^e} := by
  unfold testIdeal
  rw [← hp,mul_mul_mul_comm,← mul_pow,← mul_pow,split_pair hk,hi,Ideal.span_singleton_pow,
    Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

lemma trace_scalar (s : ℤ) (x : RingD K) :
    Tr ((s:RingD K)*x)=s*Tr x := by simp [Tr];ring

lemma trace_sign [IsDomain (RingD K)] (hk : 2 ≤ K)
    {α δ w : RingD K} (ha : Tr α=1)
    (hn : δ.norm=(2:ℤ)^(e-3)*(c:ℤ)^e)
    (hh : Ideal.span {α} * Ideal.span {δ} = Ideal.span {(2:RingD K)^(e-3)*w^e}) :
    ∃ η : RingD K, Tr (star δ * η^e)=(c:ℤ)^e ∨
      (Even e ∧ Tr (star δ * η^e)= -((c:ℤ)^e)) := by
  let S := (2:ℤ)^(e-3)
  have eq (t : RingD K) (ht : (2:RingD K)^(e-3)*t=α*δ) :
      Tr (star δ*t)=(c:ℤ)^e := by
    have he : (S:RingD K)*(star δ*t) = (δ.norm:RingD K)*α := by
      rw [norm_cast,show (S:RingD K)=(2:RingD K)^(e-3) by unfold S;push_cast;rfl]
      linear_combination (star δ)*ht
    have h := congrArg Tr he
    rw [trace_scalar,trace_scalar,ha,mul_one,hn] at h
    exact mul_left_cancel₀ (show S ≠ 0 by unfold S;positivity) h
  rw [Ideal.span_singleton_mul_span_singleton] at hh
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  rcases signs hk v with h|h
  · rw [h,mul_one] at hv
    exact ⟨w,.inl (eq _ hv)⟩
  · rw [h,mul_neg_one] at hv
    have hx := eq (-(w^e)) (by rw [mul_neg];exact hv)
    rcases Nat.even_or_odd e with he|he
    · refine ⟨w,.inr ⟨he,?_⟩⟩
      rw [mul_neg] at hx
      simp only [Tr,re_neg,im_neg] at hx ⊢
      linarith
    · exact ⟨-w,.inl (by rw [he.neg_pow]; exact hx)⟩

end Data

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-69512.lean#L1265-L1301 (via LTS Wiki)
private lemma ideal_span_pair_pow_le {R : Type*} [CommRing R] (a b : R) (n : ℕ)
    (I : Ideal R) (h : ∀ i j : ℕ, i + j = n → a ^ i * b ^ j ∈ I) :
    Ideal.span ({a, b} : Set R) ^ n ≤ I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero]
    have h1 := h 0 0 rfl
    simp only [pow_zero, mul_one] at h1
    rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact h1
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    have hxa : x * a ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {a} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h (i + 1) j (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hxb : x * b ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {b} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h i (j + 1) (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hcolon : Ideal.span ({a, b} : Set R) ≤ Submodule.colon I {x} := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxa
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxb
    simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hcolon hy)

section Short
open QuadraticAlgebra
variable {K e c : ℕ} {b : ℤ}

/-- At each point of an exact division chain verify a secondary condition.
The outer condition below is itself a chain for the prime above two. -/
def scan (K c : ℕ) (b : ℤ) (f : ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → Bool
  | 0,x,y => f x y
  | n+1,x,y =>
    let U := x*b-(K:ℤ)*y
    let V := x+y*b+y
    f x y && (U%(c:ℤ) == 0) && (V%(c:ℤ) == 0) &&
      scan K c b f n (U/(c:ℤ)) (V/(c:ℤ))

def grid (K c : ℕ) (b : ℤ) (e : ℕ) (x y : ℤ) :=
  scan K c b (scan K 2 (-1) (fun _ _ => true) (e-3)) e (x+y) (-y)

lemma scan_step {f : ℤ → ℤ → Bool} {x y : ℤ}
    (h : scan K c b f e x y = true) (j : ℕ) (hj : j ≤ e) :
    ∃ w : RingD K, f w.re w.im = true ∧
      ⟨x,y⟩ * (⟨b,1⟩ : RingD K)^j = (c:RingD K)^j*w := by
  induction j generalizing e x y with
  | zero =>
    refine ⟨⟨x,y⟩,?_,by simp⟩
    cases e with
    | zero => exact h
    | succ n =>
      simp only [scan,Bool.and_eq_true] at h
      exact h.1.1.1
  | succ j ih =>
    cases e with
    | zero => omega
    | succ m =>
      simp only [scan,Bool.and_eq_true,beq_iff_eq] at h
      let U := x*b-(K:ℤ)*y
      let V := x+y*b+y
      have hx : (c:ℤ) ∣ U := Int.dvd_of_emod_eq_zero h.1.1.2
      have hy : (c:ℤ) ∣ V := Int.dvd_of_emod_eq_zero h.1.2
      have he : (⟨x,y⟩ : RingD K)*⟨b,1⟩ =
          (c:RingD K)*⟨U/(c:ℤ),V/(c:ℤ)⟩ := by
        ext
        · simp only [re_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero,Int.mul_ediv_cancel' hx]
          unfold U
          ring
        · simp only [im_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero,Int.mul_ediv_cancel' hy]
          unfold V
          ring
      obtain ⟨w,hw,h'⟩ := ih h.2 (by omega)
      refine ⟨w,hw,?_⟩
      rw [pow_succ',pow_succ',← mul_assoc,he,mul_assoc,mul_assoc (c:RingD K) ((c:RingD K)^j) w]
      exact congrArg ((c:RingD K)*·) h'

lemma grid_eval {x y : ℤ} (h : grid K c b e x y = true)
    {i j s t : ℕ} (he : i+j=e) (hp : s+t=e-3) :
    (2:RingD K)^(e-3)*(c:RingD K)^e ∣
      ((2:RingD K)^s*(⟨-1,1⟩ : RingD K)^t) *
      (star (⟨x,y⟩ : RingD K) * ((c:RingD K)^i*(⟨b,1⟩ : RingD K)^j)) := by
  unfold grid at h
  obtain ⟨w,hw,hw'⟩ := scan_step h j (by omega)
  obtain ⟨v,_,hv⟩ := scan_step hw t (by omega)
  have h₁ : star (⟨x,y⟩ : RingD K)*(⟨b,1⟩ : RingD K)^j=(c:RingD K)^j*w := by
    rw [star_mk,one_mul]
    exact hw'
  have h₂ : w*(⟨-1,1⟩ : RingD K)^t=(2:RingD K)^t*v := by
    simpa only [Nat.cast_ofNat] using hv
  refine ⟨v,?_⟩
  rw [← hp,← he,pow_add,pow_add]
  linear_combination ((2:RingD K)^s*(⟨-1,1⟩ : RingD K)^t*(c:RingD K)^i)*h₁ +
    ((2:RingD K)^s*(c:RingD K)^i*(c:RingD K)^j)*h₂

lemma grid_contains {x y : ℤ} (h : grid K c b e x y = true) :
    Ideal.span {star (⟨x,y⟩ : RingD K)} * testIdeal K e c b ≤
      Ideal.span {(2:RingD K)^(e-3)*(c:RingD K)^e} := by
  let V : Ideal (RingD K) := Ideal.span {(2:RingD K)^(e-3)*(c:RingD K)^e}
  let w := star (⟨x,y⟩ : RingD K)
  unfold testIdeal
  rw [← mul_assoc,Ideal.mul_le]
  intro z hz t ht
  obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
  have h₁ : box K c b ^ e ≤ Submodule.colon V {w*a} := by
    unfold box
    apply ideal_span_pair_pow_le
    intro i j hij
    rw [Submodule.mem_colon_singleton,smul_eq_mul]
    let v := (c:RingD K)^i * (⟨b,1⟩ : RingD K)^j
    have h₂ : rightP K ^ (e-3) ≤ Submodule.colon V {w*v} := by
      unfold rightP box
      apply ideal_span_pair_pow_le
      intro k l hkl
      rw [Submodule.mem_colon_singleton,smul_eq_mul]
      apply Ideal.mem_span_singleton.mpr
      simpa only [Nat.cast_ofNat] using grid_eval h hij hkl
    have hh : a*(w*v) ∈ V := Submodule.mem_colon_singleton.mp (h₂ ha)
    change v*(w*a) ∈ V
    rwa [show v*(w*a)=a*(w*v) by ring]
  have hh : t*(w*a) ∈ V := Submodule.mem_colon_singleton.mp (h₁ ht)
  rwa [mul_comm (star (⟨x,y⟩ : RingD K)*a)]

end Short

section Ratios
open QuadraticAlgebra
variable {K e c : ℕ} {b : ℤ}

lemma norm_generator (hk : 2 ≤ K)
    {M : Ideal (RingD K)} {n : ℕ} (hn : 0 < n) {δ : RingD K}
    (hN : M*conjI M = Ideal.span {(n:RingD K)}) (h : M = Ideal.span {δ}) :
    δ.norm=(n:ℤ) := by
  rw [h,conj_one,Ideal.span_singleton_mul_span_singleton,← norm_cast] at hN
  have : IsDomain (RingD K) := type_domain hk
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hN
  have hh : (δ.norm:RingD K)=(n:RingD K) ∨ -(δ.norm:RingD K)=(n:RingD K) := by
    rcases signs hk v with hu|hu
    · rw [hu,mul_one] at hv
      exact .inl hv
    rw [hu,mul_neg_one] at hv
    exact .inr hv
  have hd := nonneg hk δ
  rcases hh with hh|hh
  · have ht := congrArg QuadraticAlgebra.re hh
    simpa only [re_intCast,re_natCast,Int.cast_id] using ht
  have ht := congrArg QuadraticAlgebra.re hh
  simp only [re_neg,re_intCast,re_natCast,Int.cast_id] at ht
  omega

lemma small_ratio (hk : 2 ≤ K) {M : Ideal (RingD K)} {n r : ℕ} (hn : 0<n)
    (hN : M*conjI M = Ideal.span {(n:RingD K)}) {δ : RingD K} (hm : M=Ideal.span {δ})
    {β : RingD K} (hβ : β.norm = (n:ℤ)*r)
    (hC : Ideal.span {star β} * M ≤ Ideal.span {(n:RingD K)})
    (hr : 4*r+1<4*K) : (Nat.sqrt r)^2 = r := by
  have he := norm_generator hk hn hN hm
  rw [hm,Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton] at hC
  obtain ⟨w,hw⟩ := hC
  have h := congrArg QuadraticAlgebra.norm hw
  rw [map_mul,map_mul,QuadraticAlgebra.norm_star,he,hβ,QuadraticAlgebra.norm_natCast] at h
  have hw' : w.norm=(r:ℤ) := by
    apply mul_left_cancel₀ (show (n:ℤ)^2 ≠ 0 by positivity)
    linear_combination -h
  have hi := small_real hk (x:=w) (by omega)
  have hs : r=w.re.natAbs^2 := by
    apply Int.natCast_inj.mp
    rw [Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    rw [norm_def,hi] at hw'
    linarith
  rw [hs,Nat.sqrt_eq']

lemma norm_sandwich [IsDomain (RingD K)] {J : Ideal (RingD K)} {x : RingD K}
    {n : RingD K} (hn : n ≠ 0) (hN : (x.norm : RingD K) = n)
    (hp : J*conjI J = Ideal.span {n})
    (hc : Ideal.span {star x}*J ≤ Ideal.span {n}) :
    J = Ideal.span {x} := by
  have he : star x*x=n := by rw [mul_comm,← norm_cast,hN]
  have hz : star x ≠ 0 := fun h => hn (by rw [← he,h,zero_mul])
  have hle : J ≤ Ideal.span {x} := by
    apply (Ideal.span_singleton_mul_right_mono hz).mp
    rw [Ideal.span_singleton_mul_span_singleton,he]
    exact hc
  have hbar : conjI J ≤ Ideal.span {star x} := by
    rw [← conj_one]
    exact Ideal.map_mono hle
  refine le_antisymm hle ((Ideal.span_singleton_mul_right_mono hz).mp ?_)
  rw [Ideal.span_singleton_mul_span_singleton,he,← hp,mul_comm J (conjI J)]
  exact Ideal.mul_mono_left hbar

end Ratios

section Residues
open QuadraticAlgebra

/-- Evaluate the two coordinates using any nonnegative representative
of the radicand. Both coordinates are reduced only at the end. -/
def natPair (k x y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | p+1 =>
    let w := natPair k x y p
    (w.1*x+k*w.2*y,w.1*y+w.2*x+w.2*y)

lemma natPair_mod {d q k x y : ℕ} (η : RingD d)
    (hk : (k:ℤ) ≡ -(d:ℤ) [ZMOD (q:ℤ)])
    (hx : (x:ℤ) ≡ η.re [ZMOD (q:ℤ)]) (hy : (y:ℤ) ≡ η.im [ZMOD (q:ℤ)]) (p : ℕ) :
    ((natPair k x y p).1:ℤ) ≡ (η^p).re [ZMOD (q:ℤ)] ∧
    ((natPair k x y p).2:ℤ) ≡ (η^p).im [ZMOD (q:ℤ)] := by
  induction p with
  | zero => simp [natPair]
  | succ p ih =>
    simp only [natPair,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,Nat.cast_add,Nat.cast_mul,one_mul]
    exact ⟨(ih.1.mul hx).add ((hk.mul ih.2).mul hy),
      ((ih.1.mul hy).add (ih.2.mul hx)).add (ih.2.mul hy)⟩

def res (q : ℕ) (x : ℤ) : ℕ := (x%(q:ℤ)).toNat

lemma residue {q : ℕ} (hq : 0 < q) (x : ℤ) :
    ((res q x:ℕ):ℤ) ≡ x [ZMOD (q:ℤ)] ∧ res q x < q := by
  have hpos : 0 < (q:ℤ) := by omega
  have hx := Int.emod_nonneg x hpos.ne'
  have hu := Int.emod_lt_of_pos x hpos
  unfold res
  rw [Int.toNat_of_nonneg hx]
  exact ⟨Int.mod_modEq _ _,by omega⟩

def evaluateResidue (d p q : ℕ) (A B : ℤ) (i j : ℕ) : ℕ :=
  let K := res q (-(d:ℤ))
  let X := res q (2*A+B)
  let Y := res q (A+2*(d:ℤ)*B)
  let z := natPair K i j p
  (X*z.1+Y*z.2)%q

def localParameters (q p : ℕ) : ℕ × ℕ :=
  let T := if q=8 ∨ q=16 then 2 else if q=9 ∨ q=27 then 3
    else if q=25 ∨ q=125 then 5 else if q=121 then 11 else q
  let k := if T=2 then q/4 else (q/T)*(T-1)
  (T,k/(Nat.gcd k p))

/-- Scale one unit coordinate to 1. At each prime-power modulus
the exponent p*m makes every unit 1. A full range of representatives
checks this fact directly along with both projective charts. -/
def avoid (d p q : ℕ) (A B N : ℤ) : Bool :=
  let T := (localParameters q p).1
  let m := (localParameters q p).2
  let a := (res q N)^m % q
  decide (0<T ∧ T ∣ q ∧ ¬ (T:ℤ) ∣ N ∧ 0 < p*m) &&
    (List.range q).all fun i =>
      ((i%T == 0) || (i^(p*m)%q == 1)) &&
      (evaluateResidue d p q A B i 1 ^ m % q != a) &&
      (evaluateResidue d p q A B 1 i ^ m % q != a)

lemma eval_congr {d p q i j : ℕ} {A B : ℤ} (hq : 1 < q) (η : RingD d)
    (hi : (i:ℤ) ≡ η.re [ZMOD (q:ℤ)]) (hj : (j:ℤ) ≡ η.im [ZMOD (q:ℤ)]) :
    ((evaluateResidue d p q A B i j:ℕ):ℤ) ≡
      Tr (star (⟨A,B⟩ : RingD d) * η^p) [ZMOD (q:ℤ)] := by
  have hq' : 0 < q := by omega
  have hp := natPair_mod η (residue hq' (-(d:ℤ))).1 hi hj p
  unfold evaluateResidue
  dsimp only
  rw [Int.natCast_mod]
  refine (Int.mod_modEq _ _).trans ?_
  have ht : Tr (star (⟨A,B⟩ : RingD d)*η^p) =
      (2*A+B)*(η^p).re+(A+2*(d:ℤ)*B)*(η^p).im := by simp [Tr]; ring
  rw [ht,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  exact ((residue hq' (2*A+B)).1.mul hp.1).add ((residue hq' (A+2*(d:ℤ)*B)).1.mul hp.2)

lemma inverse_residue {q T l : ℕ} (hq : 1 < q) (hl : 0 < l)
    (hT : T ∣ q) (hu : ∀ i < q, i%T = 0 ∨ i^l%q=1)
    (x : ℤ) (hx : ¬(T:ℤ) ∣ x) :
    ∃ t : ℤ, t*x ≡ 1 [ZMOD (q:ℤ)] ∧ t^l ≡ 1 [ZMOD (q:ℤ)] := by
  obtain ⟨he,hr⟩ := residue (by omega : 0 < q) x
  rcases hu _ hr with h|h
  · have h₁ : T ∣ res q x := Nat.dvd_of_mod_eq_zero h
    have h₂ : ((res q x:ℕ):ℤ) ≡ 0 [ZMOD (T:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h₁)
    exact (hx (Int.modEq_zero_iff_dvd.mp ((he.symm.of_dvd
      (show (T:ℤ) ∣ q by exact_mod_cast hT)).trans h₂))).elim
  have hc : x^l ≡ 1 [ZMOD (q:ℤ)] := by
    refine (he.symm.pow l).trans ?_
    change ((res q x:ℤ)^l)%(q:ℤ) = 1%(q:ℤ)
    rw [← Nat.cast_pow,← Int.natCast_mod,h,Nat.cast_one]
    exact (Int.emod_eq_of_lt (by decide) (by omega)).symm
  refine ⟨x^(l-1),?_,?_⟩
  · rw [← pow_succ,show l-1+1=l by omega]
    exact hc
  · rw [← pow_mul,Nat.mul_comm,pow_mul]
    simpa only [one_pow] using hc.pow (l-1)

lemma scale_trace {d q p m : ℕ} {δ η : RingD d} {t N : ℤ}
    (h : Tr (star δ * η^p) ≡ N [ZMOD (q:ℤ)])
    (ht : t^(p*m) ≡ 1 [ZMOD (q:ℤ)]) :
    Tr (star δ * ((t:RingD d)*η)^p)^m ≡ N^m [ZMOD (q:ℤ)] := by
  rw [mul_pow,mul_left_comm (star δ),← Int.cast_pow,trace_scalar,mul_pow,← pow_mul]
  simpa only [one_mul] using ht.mul (h.pow m)

lemma avoid_sound {d p q : ℕ} {A B N : ℤ} (hq : 1 < q) (h : avoid d p q A B N = true)
    (r s : ℤ) : Tr (star (⟨A,B⟩ : RingD d)*(⟨r,s⟩ : RingD d)^p) ≠ N := by
  let T := (localParameters q p).1
  let m := (localParameters q p).2
  let η : RingD d := ⟨r,s⟩
  let δ : RingD d := ⟨A,B⟩
  let W := res q N
  have hq' : 0 < q := by omega
  simp only [avoid,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  have hl : 0 < p*m := h.1.2.2.2
  have ht : T ∣ q := h.1.2.1
  have hn : ¬ (T:ℤ) ∣ N := h.1.2.2.1
  have hu : ∀ i < q, i%T = 0 ∨ i^(p*m)%q=1 := fun i hi => (h.2 i hi).1.1
  have hres : (W:ℤ) ≡ N [ZMOD (q:ℤ)] := (residue hq' _).1
  have hbad (z : RingD d) (i j : ℕ) (hi : (i:ℤ) ≡ z.re [ZMOD (q:ℤ)])
      (hj : (j:ℤ) ≡ z.im [ZMOD (q:ℤ)])
      (ht' : Tr (star δ * z^p)^m ≡ N^m [ZMOD (q:ℤ)]) :
      evaluateResidue d p q A B i j ^ m % q = W^m % q := by
    have he := ((eval_congr (A:=A) (B:=B) (p:=p) hq z hi hj).pow m).trans
      (ht'.trans (hres.symm.pow m))
    apply Int.natCast_inj.mp
    rw [Int.natCast_mod,Int.natCast_mod,Nat.cast_pow,Nat.cast_pow]
    exact he
  intro he
  have hη : Tr (star δ*η^p) ≡ N [ZMOD (q:ℤ)] :=
    congrArg (fun u : ℤ => u % (q:ℤ)) he
  have hscl (t : ℤ) : ((t:RingD d)*η).re=t*r ∧ ((t:RingD d)*η).im=t*s := by
    simp [η]
  by_cases hr : (T:ℤ) ∣ r
  · have hs : ¬ (T:ℤ) ∣ s := by
      intro hs
      apply hn
      have hp : 0 < p := by
        by_contra! hle
        rw [show p=0 by omega,zero_mul] at hl
        omega
      have hφ : (T:ℤ) ∣ Tr (star δ*η^p) := by
        rw [show p=p-1+1 by omega,pow_succ,← mul_assoc]
        let z := star δ*η^(p-1)
        have hreal : Tr (z*η) = (2*z.re+z.im)*r +
            (z.re+z.im-2*(d:ℤ)*z.im)*s := by simp [Tr,η]; ring
        rw [show Tr (star δ*η^(p-1)*η) = _ from hreal]
        exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hs _)
      exact Int.modEq_zero_iff_dvd.mp ((hη.symm.of_dvd
        (show (T:ℤ) ∣ q by exact_mod_cast ht)).trans (Int.modEq_zero_iff_dvd.mpr hφ))
    obtain ⟨t,ht₁,ht₂⟩ := inverse_residue hq hl ht hu s hs
    obtain ⟨hz,hz'⟩ := residue hq' (t*r)
    apply (h.2 _ hz').1.2
    refine hbad ((t:RingD d)*η) (res q (t*r)) 1 ?_ ?_ (scale_trace hη ht₂)
    · rw [(hscl t).1];exact hz
    · rw [(hscl t).2,Nat.cast_one];exact ht₁.symm
  · obtain ⟨t,ht₁,ht₂⟩ := inverse_residue hq hl ht hu r hr
    obtain ⟨hz,hz'⟩ := residue hq' (t*s)
    apply (h.2 _ hz').2
    refine hbad ((t:RingD d)*η) 1 (res q (t*s)) ?_ ?_ (scale_trace hη ht₂)
    · rw [(hscl t).1,Nat.cast_one];exact ht₁.symm
    · rw [(hscl t).2];exact hz

end Residues

section Exclusion
open QuadraticAlgebra

abbrev Info := ℕ × ℤ × ℤ × ℕ × ℤ × ℤ × ℤ × ℕ × ℕ × ℕ

def ok (K e c : ℕ) (b t : ℤ) (C : ℕ) (B x y : ℤ) (r q l : ℕ) : Bool :=
  decide (0<C ∧ ((C=c ∧ B=b) ∨ (B= -(b+c*t)-1 ∧
    (b+c*t)^2+(b+c*t)+(K:ℤ)=(c:ℤ)*C))) &&
    (x*x+x*y+(K:ℤ)*y*y == (2^(e-3)*(C:ℤ)^e)*r) &&
    grid K C B e x y &&
    (if r=1 then
      (if e=3 then decide (C=1 ∧ x=1 ∧ y=0)
       else decide (1<q) && avoid K e q x y ((C:ℤ)^e) &&
         ((e%2==1) || (decide (1<l) && avoid K e l x y (-((C:ℤ)^e)))))
     else decide (4*r+1<4*K ∧ (Nat.sqrt r)^2≠r))

lemma tr_cube {K : ℕ} (hk : 2 ≤ K) (η : RingD K) : Tr (η^3) ≠ 1 := by
  intro he
  have ht : Tr (η^3) = Tr η*((Tr η)^2-3*η.norm) := by
    simp [Tr,pow_succ,norm_def]
    ring
  rw [ht] at he
  have hd : Tr η ∣ 1 := ⟨_,he.symm⟩
  rcases Int.isUnit_eq_one_or (isUnit_iff_dvd_one.mpr hd) with h|h
  · rw [h] at he
    have hi := small_real hk (x:=η) (by norm_num at he;omega)
    unfold Tr at h
    omega
  · rw [h] at he
    norm_num at he
    omega

lemma exclude {K c e : ℕ} [IsDomain (RingD K)] {b t B x y : ℤ} {C r q l : ℕ}
    (hk : 2 ≤ K) (heven : K%2=0)
    {α : RingD K} (ht : Tr α=1)
    {I : Ideal (RingD K)} (hi : represents I c b)
    (hp : (leftP K)^(e-3)*I^e=Ideal.span {α})
    (h : ok K e c b t C B x y r q l = true) : False := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hC,hstep⟩,hβ⟩,hgrid⟩,hcase⟩ := h
  have hj : represents I C B := by
    rcases hstep with ⟨rfl,rfl⟩|⟨rfl,h'⟩
    · exact hi
    exact swap_rep (shift_rep hi t) hC h'
  let M := testIdeal K e C B
  let n := 2^(e-3)*C^e
  let β : RingD K := ⟨x,y⟩
  have hn : 0 < n := by unfold n;positivity
  have hcast : (n:RingD K) = 2^(e-3)*(C:RingD K)^e := by unfold n;push_cast;rfl
  have hN : M * conjI M = Ideal.span {(n:RingD K)} := by
    rw [hcast];exact test_norm heven hj
  have hw : β.norm=(n:ℤ)*r := by
    unfold n
    push_cast
    dsimp only [β,QuadraticAlgebra.norm_def]
    linarith only [hβ]
  have hc : Ideal.span {star β}*M ≤ Ideal.span {(n:RingD K)} := by
    rw [hcast];exact grid_contains hgrid
  obtain ⟨w,hw',hwI⟩ := hj.1
  have hM : Ideal.span {α} * M = Ideal.span {(2:RingD K)^(e-3)*w^e} :=
    link heven hwI hp
  by_cases h1 : r=1
  · rw [h1,Nat.cast_one,mul_one] at hw
    have hm := norm_sandwich (scalar_nonzero hn) (x:=β) (by rw [hw,Int.cast_natCast]) hN hc
    rw [hm] at hM
    have hs : β.norm=(2:ℤ)^(e-3)*(C:ℤ)^e := by rw [hw];unfold n;push_cast;rfl
    obtain ⟨η,hη⟩ := trace_sign hk ht hs hM
    simp only [if_pos h1] at hcase
    by_cases h3 : e=3
    · simp only [if_pos h3,decide_eq_true_eq] at hcase
      obtain ⟨hC',hx,hy⟩ := hcase
      have hB : β = 1 := by ext <;> simp [β,hx,hy]
      rw [hB,h3,hC'] at hη
      simp [Nat.even_iff] at hη
      exact tr_cube hk η hη
    simp only [if_neg h3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hcase
    obtain ⟨⟨hq,hq'⟩,ho⟩ := hcase
    rcases hη with hη|⟨hev,hη⟩
    · exact avoid_sound hq hq' η.re η.im hη
    rcases ho with ho|⟨hl,hl'⟩
    · have := Nat.even_iff.mp hev
      omega
    exact avoid_sound hl hl' η.re η.im hη
  · simp only [if_neg h1,decide_eq_true_eq] at hcase
    have h2 : (2:RingD K) ≠ 0 := by simp
    have hnz := mul_ne_zero (pow_ne_zero (e-3) h2) (pow_ne_zero e hw')
    obtain ⟨δ,hδ⟩ := principal_cancel hnz hM ⟨α,rfl⟩
    exact hcase.2 (small_ratio hk hn hN hδ hw hc hcase.1)

end Exclusion

section Verification

def raw (D e q : ℕ) : Bool :=
  decide (0<q) && (List.range q).all fun a =>
    let r := (2^(e-1)*a^e)%q
    if D%q=0 then (1%q != r)
    else (List.range q).all fun u => ((D*u^2+1)%q != r)

lemma raw_sound {D e q a u : ℕ} (h : raw D e q=true)
    (hs : D*u^2+1=2^(e-1)*a^e) : False := by
  simp only [raw,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  have hq := h.1
  have h₀ := h.2 (a%q) (Nat.mod_lt _ hq)
  have hr := ((Nat.mod_modEq a q).pow e).mul_left (2^(e-1))
  have ht := (((Nat.mod_modEq u q).pow 2).mul_left D).add_right 1
  rw [hs] at ht
  by_cases hz : D%q=0
  · simp only [if_pos hz,bne_iff_ne] at h₀
    apply h₀
    have hd : D ≡ 0 [MOD q] := by change D%q=0%q;simpa using hz
    have hw := (hd.mul_right ((u%q)^2)).add_right 1
    rw [zero_mul,zero_add] at hw
    exact hw.symm.trans (ht.trans hr.symm)
  · simp only [if_neg hz,List.all_eq_true,List.mem_range,bne_iff_ne] at h₀
    exact h₀ (u%q) (Nat.mod_lt _ hq) (ht.trans hr.symm)

def good (K e : ℕ) (row : Info) : Bool :=
  let (c,b,t,C,B,x,y,r,q,l) := row
  ok K e c b t C B x y r q l

def shape (K c : ℕ) (b : ℤ) : Bool :=
  decide (0<c ∧ c≤10 ∧ (2*b+1).natAbs ≤ c ∧
    (c:ℤ)^2 ≤ b^2+b+K ∧ (c:ℤ) ∣ b^2+b+K)

def covers (K e : ℕ) (L : List Info) : Bool :=
  L.all (good K e) &&
    (List.range 11).all fun c => (List.range 12).all fun i =>
      !(shape K c ((i:ℤ)-6)) ||
        L.any fun row => row.1 == c && row.2.1 == (i:ℤ)-6

def certified (D e : ℕ) : Prop :=
  (∃ q : ℕ, raw D e q = true) ∨
    ∃ L : List Info, covers ((D+1)/4) e L = true

lemma take_row {K c e : ℕ} {b : ℤ} {L : List Info}
    (hc : 0<c) (hu : c≤10) (hb : (2*b+1).natAbs ≤ c)
    (hn : (c:ℤ)^2 ≤ b^2+b+K) (hm : (c:ℤ) ∣ b^2+b+K) (hL : covers K e L=true) :
    ∃ (t : ℤ) (C : ℕ) (B x y : ℤ) (r q l : ℕ), ok K e c b t C B x y r q l = true := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hL
  have h := hL.2 c (by omega) (b+6).toNat (by omega)
  have hi : (((b+6).toNat:ℕ):ℤ)-6=b := by omega
  have hs : shape K c b = true := by unfold shape;exact decide_eq_true ⟨hc,hu,hb,hn,hm⟩
  simp only [hi,hs,Bool.not_true,Bool.false_or,List.any_eq_true] at h
  obtain ⟨⟨c',b',t,C,B,x,y,r,q,l⟩,ht,hh⟩ := h
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  obtain ⟨rfl,rfl⟩ := hh
  exact ⟨t,C,B,x,y,r,q,l,hL.1 _ ht⟩

theorem no_point {D e a u : ℕ} (hd : D%8=7) (hmax : D≤300)
    (he : 3≤e) (ha : 1<a) (hu : Odd u) (hc : certified D e)
    (hs : D*u^2+1=2^(e-1)*a^e) : False := by
  rcases hc with ⟨q,h⟩|⟨L,hL⟩
  · exact raw_sound h hs
  let K := (D+1)/4
  have hK : 4*K=D+1 := by unfold K;omega
  have hk : 2≤K := by omega
  have : IsDomain (RingD K) := type_domain hk
  obtain ⟨α,hα,ht,hN,hP⟩ := split hd hK he ha hu hs
  have hn : (a:ℤ) ∣ α.norm := by
    rw [hN]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e ≠ 0)) _
  obtain ⟨b,hI,hn'⟩ := init hα ht (by omega : 0<a) hn
  obtain ⟨c,r,hc,hu',hr,h₁,h₂,hJ⟩ := reduce_small (by omega : 0<K)
    (by omega) (by omega : 0<a) hI hn'
  obtain ⟨t,C,B,x,y,n,q,l,hc'⟩ := take_row hc hu' hr h₁ h₂ hL
  have hprod : α*star α = 2^(e-3)*(a:RingD K)^e := by
    rw [← norm_cast,hN]
    push_cast
    rfl
  have hp := main_product hα hprod
  rw [hP] at hp
  exact exclude hk (by omega) ht hJ hp hc'

end Verification

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_7_9 : certified 7 9 := by
  refine .inl ⟨49,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_15_9 : certified 15 9 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_23_9 : certified 23 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,5,-3,1,9,0),
    (1,0,0,1,0,5,-3,1,9,0),
    (2,-1,0,2,-1,-97,71,1,9,0),
    (2,0,0,2,0,128,-64,1,9,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_31_9 : certified 31 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,7,1,1,27,0),
    (1,0,0,1,0,7,1,1,27,0),
    (2,-1,0,2,-1,161,-41,1,19,0),
    (2,0,0,2,0,0,64,1,27,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_39_9 : certified 39 9 := by
  refine .inl ⟨13,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_47_9 : certified 47 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,10,-2,2,0,0),
    (1,0,0,1,0,10,-2,2,0,0),
    (2,-1,0,2,-1,-43,-49,1,27,0),
    (2,0,0,2,0,256,-64,3,0,0),
    (3,-1,0,3,-1,-1689,357,3,0,0),
    (3,0,0,3,0,-1533,-71,2,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_55_9 : certified 55 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,9,-7,11,0,0),
    (1,0,0,1,0,9,-7,11,0,0),
    (2,-1,0,2,-1,-43,69,2,0,0),
    (2,0,0,2,0,128,-64,2,0,0),
    (4,-2,0,4,-2,-3968,448,1,9,0),
    (4,1,0,4,1,2339,819,1,9,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_71_9 : certified 71 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,11,-1,2,0,0),
    (1,0,0,1,0,11,-1,2,0,0),
    (2,-1,0,2,-1,-206,42,2,0,0),
    (2,0,0,2,0,128,64,3,0,0),
    (3,-1,0,3,-1,-2527,61,5,0,0),
    (3,0,0,3,0,-225,-253,1,19,0),
    (4,-2,0,4,-2,4736,-1984,5,0,0),
    (4,1,0,4,1,3369,1381,3,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_79_9 : certified 79 9 := by
  refine .inl ⟨79,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_87_9 : certified 87 9 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_95_9 : certified 95 9 := by
  refine .inl ⟨19,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_103_9 : certified 103 9 := by
  refine .inl ⟨103,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_111_9 : certified 111 9 := by
  refine .inl ⟨37,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_119_9 : certified 119 9 := by
  refine .inl ⟨49,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_127_9 : certified 127 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,2,-2,2,0,0),
    (1,0,0,1,0,2,-2,2,0,0),
    (2,-1,0,2,-1,63,-31,1,9,0),
    (2,0,0,2,0,512,0,8,0,0),
    (4,-1,0,4,-1,2945,-929,2,0,0),
    (4,0,0,4,0,2048,1984,8,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_143_9 : certified 143 9 := by
  refine .inl ⟨13,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_151_9 : certified 151 9 := by
  refine .inl ⟨151,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_159_9 : certified 159 9 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_183_9 : certified 183 9 := by
  refine .inl ⟨61,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_191_9 : certified 191 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,17,-1,5,0,0),
    (1,0,0,1,0,17,-1,5,0,0),
    (2,-1,0,2,-1,-409,73,12,0,0),
    (2,0,0,2,0,0,64,6,0,0),
    (3,-1,0,3,-1,1731,-147,3,0,0),
    (3,0,0,3,0,1035,357,6,0,0),
    (4,-1,0,4,-1,-12852,1012,12,0,0),
    (4,0,0,4,0,-5120,448,2,0,0),
    (5,-2,0,5,-2,11009,-2417,3,0,0),
    (5,1,0,5,1,2889,-3961,6,0,0),
    (6,-3,0,6,-3,35805,179,2,0,0),
    (6,-1,0,6,-1,-58942,3550,6,0,0),
    (6,0,0,6,0,-56832,1088,5,0,0),
    (6,2,1,20,-9,4232581,513931,1,27,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_199_9 : certified 199 9 := by
  refine .inl ⟨199,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_215_9 : certified 215 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,14,-2,6,0,0),
    (1,0,0,1,0,14,-2,6,0,0),
    (2,-1,0,2,-1,146,-30,2,0,0),
    (2,0,0,2,0,-128,64,7,0,0),
    (3,-1,0,3,-1,2969,1,7,0,0),
    (3,0,0,3,0,-621,-245,3,0,0),
    (4,-2,0,4,-2,12032,-1408,14,0,0),
    (4,1,0,4,1,4074,-1286,6,0,0),
    (5,-3,0,5,-3,6875,1875,2,0,0),
    (5,2,0,5,2,6875,1875,2,0,0),
    (6,-3,0,6,-3,-56295,4161,6,0,0),
    (6,-1,0,6,-1,80726,-7610,14,0,0),
    (6,0,0,6,0,3456,3392,1,37,0),
    (6,2,0,6,2,-56064,4224,6,0,0),
    (7,-2,0,7,-2,75557,5485,3,0,0),
    (7,1,0,7,1,111679,-4073,5,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_223_9 : certified 223 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,9,-1,2,0,0),
    (1,0,0,1,0,9,-1,2,0,0),
    (2,-1,0,2,-1,-50,34,2,0,0),
    (2,0,0,2,0,0,64,7,0,0),
    (4,-1,0,4,-1,-9743,727,7,0,0),
    (4,0,0,4,0,15360,-128,14,0,0),
    (7,-1,0,7,-1,15569,6327,1,9,0),
    (7,0,0,7,0,92498,-23042,14,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_231_9 : certified 231 9 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_239_9 : certified 239 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,11,1,3,0,0),
    (1,0,0,1,0,11,1,3,0,0),
    (2,-1,0,2,-1,133,-17,1,9,0),
    (2,0,0,2,0,512,0,8,0,0),
    (3,-1,0,3,-1,83,409,8,0,0),
    (3,0,0,20,-1,5719849,-103589,1,9,0),
    (4,-1,0,4,-1,-3903,-733,3,0,0),
    (4,0,0,4,0,7424,1088,8,0,0),
    (5,-1,0,5,-1,-23473,-2547,8,0,0),
    (5,0,0,5,0,-1685,1441,1,9,0),
    (6,-3,0,6,-3,38883,-2999,3,0,0),
    (6,-1,0,6,-1,23627,-4991,3,0,0),
    (6,0,0,6,0,-29952,4416,3,0,0),
    (6,2,0,6,2,-50944,6976,8,0,0),
    (8,-4,0,8,-4,-154368,-4544,3,0,0),
    (8,3,0,8,3,-2792,33864,8,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_247_9 : certified 247 9 := by
  refine .inl ⟨13,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_263_9 : certified 263 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-10,-2,6,0,0),
    (1,0,0,1,0,-10,-2,6,0,0),
    (2,-1,0,2,-1,395,-81,17,0,0),
    (2,0,0,2,0,512,0,8,0,0),
    (3,-1,0,3,-1,977,61,1,109,0),
    (3,0,0,3,0,1527,43,2,0,0),
    (4,-2,0,4,-2,4736,-448,2,0,0),
    (4,1,0,4,1,-16913,67,17,0,0),
    (6,-3,0,6,-3,-44067,409,3,0,0),
    (6,-1,0,6,-1,-60810,-1218,6,0,0),
    (6,0,0,6,0,-66432,3904,8,0,0),
    (6,2,0,6,2,-42752,-5248,6,0,0),
    (8,-3,0,8,-3,99027,24407,6,0,0),
    (8,2,0,8,2,152704,-7360,3,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_271_9 : certified 271 9 := by
  refine .inl ⟨271,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_287_9 : certified 287 9 := by
  refine .inl ⟨49,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_295_9 : certified 295 9 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,25,-3,19,0,0),
    (1,0,0,1,0,25,-3,19,0,0),
    (2,-1,0,2,-1,95,27,2,0,0),
    (2,0,0,2,0,512,0,8,0,0),
    (4,-2,0,4,-2,6528,704,5,0,0),
    (4,1,0,4,1,-763,473,1,9,0),
    (5,-3,0,5,-3,48125,625,19,0,0),
    (5,2,0,5,2,48125,625,19,0,0),
    (8,-3,0,8,-3,-89842,11718,2,0,0),
    (8,2,0,8,2,-18560,-30272,8,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_7_15 : certified 7 15 := by
  refine .inl ⟨49,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_15_15 : certified 15 15 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_23_15 : certified 23 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-29,-21,1,9,0),
    (1,0,0,1,0,-29,-21,1,9,0),
    (2,-1,0,2,-1,-11759,1513,1,25,0),
    (2,0,0,2,0,8192,-4096,1,9,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_31_15 : certified 31 15 := by
  refine .inl ⟨31,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_39_15 : certified 39 15 := by
  refine .inl ⟨13,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_47_15 : certified 47 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-95,-13,3,0,0),
    (1,0,0,1,0,-95,-13,3,0,0),
    (2,-1,0,2,-1,-3559,5851,3,0,0),
    (2,0,0,2,0,16384,-4096,3,0,0),
    (3,-1,0,3,-1,147037,-119833,3,0,0),
    (3,0,0,3,0,293337,-99813,3,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_55_15 : certified 55 15 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_71_15 : certified 71 15 := by
  refine .inl ⟨71,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_79_15 : certified 79 15 := by
  refine .inl ⟨79,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_87_15 : certified 87 15 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_95_15 : certified 95 15 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_103_15 : certified 103 15 := by
  refine .inl ⟨103,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_111_15 : certified 111 15 := by
  refine .inl ⟨37,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_119_15 : certified 119 15 := by
  refine .inl ⟨49,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_127_15 : certified 127 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,63,-31,8,0,0),
    (1,0,0,1,0,63,-31,8,0,0),
    (2,-1,0,2,-1,-26783,-2945,8,0,0),
    (2,0,0,2,0,32768,0,8,0,0),
    (4,-1,0,4,-1,4608769,-736033,8,0,0),
    (4,0,0,4,0,-1048576,-1015808,8,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_143_15 : certified 143 15 := by
  refine .inl ⟨121,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_151_15 : certified 151 15 := by
  refine .inl ⟨151,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_159_15 : certified 159 15 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_167_15 : certified 167 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,10,-14,2,0,0),
    (1,0,0,1,0,10,-14,2,0,0),
    (2,-1,0,2,-1,-13962,3982,6,0,0),
    (2,0,0,2,0,8192,4096,6,0,0),
    (3,-1,0,3,-1,377155,-75409,6,0,0),
    (3,0,0,3,0,164259,-61617,3,0,0),
    (4,-2,0,4,-2,-1351680,536576,3,0,0),
    (4,1,0,4,1,-2958467,1007185,11,0,0),
    (6,-3,0,6,-3,31666209,-5080315,1,25,0),
    (6,-1,0,6,-1,-55134209,5101979,2,0,0),
    (6,0,0,6,0,-94715904,9052160,6,0,0),
    (6,2,0,6,2,-100622336,17469440,11,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_183_15 : certified 183 15 := by
  refine .inl ⟨61,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_191_15 : certified 191 15 := by
  refine .inl ⟨191,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_199_15 : certified 199 15 := by
  refine .inl ⟨199,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_215_15 : certified 215 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,166,22,14,0,0),
    (1,0,0,1,0,166,22,14,0,0),
    (2,-1,0,2,-1,-6821,-1965,2,0,0),
    (2,0,0,2,0,-8192,4096,7,0,0),
    (3,-1,0,3,-1,540173,-12971,5,0,0),
    (3,0,0,3,0,-40473,87487,7,0,0),
    (4,-2,0,4,-2,1892352,-667648,6,0,0),
    (4,1,0,4,1,-2089583,-11655,1,25,0),
    (5,-3,0,5,-3,-18671875,-546875,3,0,0),
    (5,2,0,5,2,-18671875,-546875,3,0,0),
    (6,-3,0,6,-3,-4679613,-14571141,6,0,0),
    (6,-1,0,6,-1,78277389,9327189,6,0,0),
    (6,0,0,6,0,146423808,-11558912,14,0,0),
    (6,2,0,6,2,60547072,-12660736,6,0,0),
    (7,-2,0,7,-2,-170386094,-12027230,2,0,0),
    (7,1,0,7,1,-11238657,-32728937,3,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_223_15 : certified 223 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-238,-2,14,0,0),
    (1,0,0,1,0,-238,-2,14,0,0),
    (2,-1,0,2,-1,-15559,-561,2,0,0),
    (2,0,0,2,0,0,4096,7,0,0),
    (4,-1,0,4,-1,923047,-260015,1,9,0),
    (4,0,0,4,0,4161536,454656,7,0,0),
    (7,-1,0,7,-1,14715689,-69828257,14,0,0),
    (7,0,0,7,0,80422930,23355134,2,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_231_15 : certified 231 15 := by
  refine .inl ⟨9,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_239_15 : certified 239 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,133,-17,8,0,0),
    (1,0,0,1,0,133,-17,8,0,0),
    (2,-1,0,2,-1,-349,4233,8,0,0),
    (2,0,0,2,0,32768,0,8,0,0),
    (3,-1,0,3,-1,622547,32281,8,0,0),
    (3,0,0,3,0,243231,80765,8,0,0),
    (4,-1,0,4,-1,4271243,496961,8,0,0),
    (4,0,0,4,0,-3801088,-557056,8,0,0),
    (5,-1,0,5,-1,-19455577,3384597,8,0,0),
    (5,0,0,5,0,-26404685,2477241,8,0,0),
    (6,-3,0,6,-3,-114730023,-5233813,8,0,0),
    (6,-1,0,6,-1,-115725371,6838703,8,0,0),
    (6,0,0,6,0,-54165504,14876672,8,0,0),
    (6,2,0,6,2,-39288832,-14876672,8,0,0),
    (8,-4,0,8,-4,127270912,-138706944,8,0,0),
    (8,3,0,8,3,-1074975539,14963655,8,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_247_15 : certified 247 15 := by
  refine .inl ⟨13,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_255_15 : certified 255 15 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_263_15 : certified 263 15 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,67,7,2,0,0),
    (1,0,0,1,0,67,7,2,0,0),
    (2,-1,0,2,-1,2510,1974,2,0,0),
    (2,0,0,2,0,32768,0,8,0,0),
    (3,-1,0,3,-1,994775,6667,17,0,0),
    (3,0,0,3,0,121386,-72478,6,0,0),
    (4,-2,0,4,-2,73728,446464,3,0,0),
    (4,1,0,4,1,2975272,-654584,8,0,0),
    (6,-3,0,6,-3,-82139007,20477293,17,0,0),
    (6,-1,0,6,-1,-99998431,-4156019,6,0,0),
    (6,0,0,6,0,-49004544,-11411456,6,0,0),
    (6,2,0,6,2,-16277504,-4894720,1,25,0),
    (8,-3,0,8,-3,541402219,42010895,3,0,0),
    (8,2,0,8,2,505585664,-99971072,6,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_271_15 : certified 271 15 := by
  refine .inl ⟨271,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_287_15 : certified 287 15 := by
  refine .inl ⟨49,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_295_15 : certified 295 15 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_7_25 : certified 7 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-967,1541,1,121,0),
    (1,0,0,1,0,-967,1541,1,121,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_15_25 : certified 15 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,231,989,1,125,0),
    (1,0,0,1,0,231,989,1,125,0),
    (2,-1,0,2,-1,-17317525,1881033,2,0,0),
    (2,0,0,2,0,0,-8388608,2,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_23_25 : certified 23 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-1586,-866,2,0,0),
    (1,0,0,1,0,-1586,-866,2,0,0),
    (2,-1,0,2,-1,13255661,3236709,2,0,0),
    (2,0,0,2,0,8388608,-4194304,1,101,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_31_25 : certified 31 25 := by
  refine .inl ⟨31,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_39_25 : certified 39 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-3587,241,3,0,0),
    (1,0,0,1,0,-3587,241,3,0,0),
    (2,-1,0,2,-1,6716249,-5209155,2,0,0),
    (2,0,0,2,0,8388608,4194304,2,0,0),
    (3,-2,0,3,-2,1906278867,-128077281,1,125,0),
    (3,1,0,3,1,1906278867,-128077281,1,125,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_47_25 : certified 47 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,2639,-803,3,0,0),
    (1,0,0,1,0,2639,-803,3,0,0),
    (2,-1,0,2,-1,-13600313,5049029,3,0,0),
    (2,0,0,2,0,16777216,-4194304,3,0,0),
    (3,-1,0,3,-1,-123297563,-936778753,3,0,0),
    (3,0,0,3,0,3275456391,-22366203,3,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_55_25 : certified 55 25 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_71_25 : certified 71 25 := by
  refine .inl ⟨71,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_79_25 : certified 79 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,2959,-859,5,0,0),
    (1,0,0,1,0,2959,-859,5,0,0),
    (2,-1,0,2,-1,23384663,2276157,5,0,0),
    (2,0,0,2,0,16777216,4194304,5,0,0),
    (4,-1,0,4,-1,-47069611809,33905915669,5,0,0),
    (4,0,0,4,0,136751087616,-19457376256,5,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_87_25 : certified 87 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,4426,-614,6,0,0),
    (1,0,0,1,0,4426,-614,6,0,0),
    (2,-1,0,2,-1,-2684163,-3470363,2,0,0),
    (2,0,0,2,0,-8388608,4194304,3,0,0),
    (3,-2,0,3,-2,2352157866,-326304774,2,0,0),
    (3,1,0,3,1,2352157866,-326304774,2,0,0),
    (4,-2,0,4,-2,39275462656,34015805440,6,0,0),
    (4,1,0,4,1,32670513331,-13653277365,1,25,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_95_25 : certified 95 25 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_103_25 : certified 103 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,5431,-29,7,0,0),
    (1,0,0,1,0,5431,-29,7,0,0),
    (2,-1,0,2,-1,22219651,3941279,7,0,0),
    (2,0,0,2,0,25165824,-4194304,7,0,0),
    (4,-2,0,4,-2,-37337694208,35622223872,7,0,0),
    (4,1,0,4,1,-11632334783,-35360737803,7,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_111_25 : certified 111 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,4851,-551,7,0,0),
    (1,0,0,1,0,4851,-551,7,0,0),
    (2,-1,0,2,-1,11163851,-2574495,2,0,0),
    (2,0,0,2,0,16777216,-4194304,5,0,0),
    (3,-2,0,3,-2,4184034993,443753235,7,0,0),
    (3,1,0,3,1,4184034993,443753235,7,0,0),
    (4,-1,0,4,-1,-66824079841,-2062361763,1,251,0),
    (4,0,0,4,0,-118363258880,5289017344,3,0,0),
    (5,-2,0,5,-2,2502667222207,-5694386371,5,0,0),
    (5,1,0,5,1,-479247826366,293437183174,2,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_119_25 : certified 119 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,5521,241,8,0,0),
    (1,0,0,1,0,5521,241,8,0,0),
    (2,-1,0,2,-1,-28739011,-2719203,8,0,0),
    (2,0,0,2,0,33554432,0,8,0,0),
    (3,-1,0,3,-1,-1894876831,719774401,5,0,0),
    (3,0,0,3,0,1026332781,729539149,5,0,0),
    (4,-2,0,4,-2,193340637184,-8086618112,8,0,0),
    (4,1,0,4,1,139008242041,22594149337,8,0,0),
    (5,-1,0,5,-1,598554646933,-453248509323,5,0,0),
    (5,0,0,5,0,-54002260225,-455429815905,5,0,0),
    (6,-3,0,6,-3,-391815236631,-4450950776759,5,0,0),
    (6,2,0,6,2,-5714311380992,4430539784192,5,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_127_25 : certified 127 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-2945,929,8,0,0),
    (1,0,0,1,0,-2945,929,8,0,0),
    (2,-1,0,2,-1,-18944287,-4608769,8,0,0),
    (2,0,0,2,0,33554432,0,8,0,0),
    (4,-1,0,4,-1,192800410047,-8307964319,8,0,0),
    (4,0,0,4,0,67645734912,31172067328,8,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_143_25 : certified 143 25 := by
  refine .inl ⟨121,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_151_25 : certified 151 25 := by
  refine .inl ⟨151,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_159_25 : certified 159 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-1209,-991,10,0,0),
    (1,0,0,1,0,-1209,-991,10,0,0),
    (2,-1,0,2,-1,-17287625,3404721,5,0,0),
    (2,0,0,2,0,0,4194304,5,0,0),
    (3,-2,0,3,-2,1464119955,-643575051,5,0,0),
    (3,1,0,3,1,1464119955,-643575051,5,0,0),
    (4,-1,0,4,-1,108305977213,-31172775813,10,0,0),
    (4,0,0,4,0,-169986752512,-19386073088,10,0,0),
    (5,-1,0,5,-1,739781089335,368447865265,5,0,0),
    (5,0,0,5,0,2119144615415,-237871274511,5,0,0),
    (6,-2,0,6,-2,17832200896512,4458050224128,10,0,0),
    (6,1,0,6,1,5736909315087,-5456287209447,10,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_167_25 : certified 167 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-2033,-21,1,25,0),
    (1,0,0,1,0,-2033,-21,1,25,0),
    (2,-1,0,2,-1,15948435,-3942913,6,0,0),
    (2,0,0,2,0,8388608,4194304,6,0,0),
    (3,-1,0,3,-1,-2148991382,-219214894,2,0,0),
    (3,0,0,3,0,-2511585897,171073171,2,0,0),
    (4,-2,0,4,-2,-158771183616,-6941573120,6,0,0),
    (4,1,0,4,1,-168528262373,3560713127,6,0,0),
    (6,-3,0,6,-3,17799862220097,4659658686629,11,0,0),
    (6,-1,0,6,-1,16666648351905,-1592379760251,3,0,0),
    (6,0,0,6,0,-13419147165696,-1903152857088,3,0,0),
    (6,2,0,6,2,-26037224210432,4206840774656,11,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_183_25 : certified 183 25 := by
  refine .inl ⟨61,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_191_25 : certified 191 25 := by
  refine .inl ⟨191,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_199_25 : certified 199 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-195,649,5,0,0),
    (1,0,0,1,0,-195,649,5,0,0),
    (2,-1,0,2,-1,-42548749,1177063,13,0,0),
    (2,0,0,2,0,8388608,4194304,7,0,0),
    (4,-2,0,4,-2,62058921984,-11215568896,2,0,0),
    (4,1,0,4,1,59271875489,-5546055075,1,25,0),
    (5,-1,0,5,-1,2420080972471,-116123826021,5,0,0),
    (5,0,0,5,0,-2932551139075,91477437769,7,0,0),
    (7,-3,0,7,-3,41526151218166,-14223881879650,2,0,0),
    (7,2,0,7,2,-9737644918877,-38120079134505,13,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_215_25 : certified 215 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-2037,643,6,0,0),
    (1,0,0,1,0,-2037,643,6,0,0),
    (2,-1,0,2,-1,-15256451,2019653,3,0,0),
    (2,0,0,2,0,-8388608,4194304,7,0,0),
    (3,-1,0,3,-1,2987295771,-209152749,3,0,0),
    (3,0,0,3,0,-3377672973,375891371,5,0,0),
    (4,-2,0,4,-2,36851154944,-8241807360,1,25,0),
    (4,1,0,4,1,-214238963357,21433196443,14,0,0),
    (5,-3,0,5,-3,-1578613281250,-4394531250,2,0,0),
    (5,2,0,5,2,-1578613281250,-4394531250,2,0,0),
    (6,-3,0,6,-3,2710779604551,-3646428907233,6,0,0),
    (6,-1,0,6,-1,26810254746586,-261573392278,6,0,0),
    (6,0,0,6,0,-26374362365952,-409628311552,6,0,0),
    (6,2,0,6,2,34523827929088,-3310568341504,14,0,0),
    (7,-2,0,7,-2,-90573290891579,8396023541965,2,0,0),
    (7,1,0,7,1,99892407878981,-24274784926899,7,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_223_25 : certified 223 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,1454,322,2,0,0),
    (1,0,0,1,0,1454,322,2,0,0),
    (2,-1,0,2,-1,-42044338,2314146,14,0,0),
    (2,0,0,2,0,0,4194304,7,0,0),
    (4,-1,0,4,-1,-183191976735,-22530319513,14,0,0),
    (4,0,0,4,0,-67612180480,2353004544,1,25,0),
    (7,-1,0,7,-1,55437689698039,24970097956225,7,0,0),
    (7,0,0,7,0,-81311120580809,9855727943489,2,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_231_25 : certified 231 25 := by
  refine .inl ⟨121,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_239_25 : certified 239 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-4966,142,6,0,0),
    (1,0,0,1,0,-4966,142,6,0,0),
    (2,-1,0,2,-1,-34088903,4271243,15,0,0),
    (2,0,0,2,0,33554432,0,8,0,0),
    (3,-1,0,3,-1,-3317055286,-388004066,6,0,0),
    (3,0,0,3,0,2166620418,-544806714,6,0,0),
    (4,-1,0,4,-1,-127708818587,20010368143,8,0,0),
    (4,0,0,4,0,-262244663296,-4072669184,15,0,0),
    (5,-1,0,5,-1,-3317951600029,387905690569,15,0,0),
    (5,0,0,5,0,3167667686515,-15075971079,8,0,0),
    (6,-3,0,6,-3,3973091801571,5402819795529,15,0,0),
    (6,-1,0,6,-1,-41615558405903,-686325340237,15,0,0),
    (6,0,0,6,0,-20124706799616,3197133389824,8,0,0),
    (6,2,0,6,2,-16927573409792,-3197133389824,8,0,0),
    (8,-4,0,8,-4,-705318841483264,-81236835958784,6,0,0),
    (8,3,0,8,3,463713656524682,-114664668161186,6,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_247_25 : certified 247 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-7115,-523,17,0,0),
    (1,0,0,1,0,-7115,-523,17,0,0),
    (2,-1,0,2,-1,2102731,-2130933,2,0,0),
    (2,0,0,2,0,33554432,0,8,0,0),
    (4,-2,0,4,-2,-71932313600,-34229714944,17,0,0),
    (4,1,0,4,1,-40515132869,-6730072965,1,25,0),
    (8,-2,0,8,-2,-553905834426368,-9056068567040,2,0,0),
    (8,1,0,8,1,554225600543914,8841364611114,2,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_255_25 : certified 255 25 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_263_25 : certified 263 25 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,-4542,-230,6,0,0),
    (1,0,0,1,0,-4542,-230,6,0,0),
    (2,-1,0,2,-1,4641225,-2499307,3,0,0),
    (2,0,0,2,0,33554432,0,8,0,0),
    (3,-1,0,3,-1,2637379978,31973570,2,0,0),
    (3,0,0,3,0,4560460911,-130188093,6,0,0),
    (4,-2,0,4,-2,254418092032,13543407616,17,0,0),
    (4,1,0,4,1,-168634593969,1022557219,6,0,0),
    (6,-3,0,6,-3,30253158279336,570197906312,8,0,0),
    (6,-1,0,6,-1,613544787725,1337389391113,1,25,0),
    (6,0,0,6,0,871920304128,-2332280487936,3,0,0),
    (6,2,0,6,2,44287915982848,717473447936,17,0,0),
    (8,-3,0,8,-3,856449100661362,-64224762556534,6,0,0),
    (8,2,0,8,2,-497180968222720,-28953607667712,2,0,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_271_25 : certified 271 25 := by
  refine .inl ⟨271,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_287_25 : certified 287 25 := by
  refine .inl ⟨41,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_295_25 : certified 295 25 := by
  refine .inl ⟨25,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma check_167_3 : certified 167 3 := by
  refine .inr ⟨[
    (1,-1,0,1,-1,1,0,1,0,0),
    (1,0,0,1,0,1,0,1,0,0),
    (2,-1,0,2,-1,-3,1,6,0,0),
    (2,0,0,2,0,2,1,6,0,0),
    (3,-1,0,3,-1,4,-1,2,0,0),
    (3,0,0,3,0,3,1,2,0,0),
    (4,-2,0,4,-2,18,1,6,0,0),
    (4,1,0,4,1,19,-1,6,0,0),
    (6,-3,0,6,-3,39,-5,11,0,0),
    (6,-1,0,6,-1,-15,-3,3,0,0),
    (6,0,0,6,0,18,-3,3,0,0),
    (6,2,0,6,2,34,5,11,0,0)],?_⟩
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma indices : ∀ d : Fin 301, d.val % 8 = 7 → ¬9 ∣ d.val → ¬25 ∣ d.val →
    ¬49 ∣ d.val → ¬121 ∣ d.val → ¬169 ∣ d.val → ¬289 ∣ d.val →
    d.val ∈ [7, 15, 23, 31, 39, 47, 55, 71, 79, 87, 95, 103, 111, 119, 127, 143, 151, 159, 167, 183, 191, 199, 215, 223, 231, 239, 247, 255, 263, 271, 287, 295] := by decide +kernel

lemma small_d {D : ℕ} (hs : Squarefree D) (hd : D % 8=7) (hu : D≤300) :
    D ∈ [7, 15, 23, 31, 39, 47, 55, 71, 79, 87, 95, 103, 111, 119, 127, 143, 151, 159, 167, 183, 191, 199, 215, 223, 231, 239, 247, 255, 263, 271, 287, 295] := by
  have ns (a : ℕ) (ha : 1 < a) : ¬ a*a ∣ D := by
    intro h
    have := Nat.isUnit_iff.mp (hs a h)
    omega
  exact indices ⟨D,by omega⟩ hd (ns 3 (by decide)) (ns 5 (by decide)) (ns 7 (by decide))
    (ns 11 (by decide)) (ns 13 (by decide)) (ns 17 (by decide))

set_option maxHeartbeats 1800000 in
lemma cases_9 {D : ℕ} (hs : Squarefree D) (hd : D % 8=7) (hmax : D≤300) :
    certified D 9 ∨ (D=127 ∧ 9=8) ∨ ((D=167 ∨ D=255) ∧ 9=9) := by
  have h := small_d hs hd hmax
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl check_7_9
  · exact .inl check_15_9
  · exact .inl check_23_9
  · exact .inl check_31_9
  · exact .inl check_39_9
  · exact .inl check_47_9
  · exact .inl check_55_9
  · exact .inl check_71_9
  · exact .inl check_79_9
  · exact .inl check_87_9
  · exact .inl check_95_9
  · exact .inl check_103_9
  · exact .inl check_111_9
  · exact .inl check_119_9
  · exact .inl check_127_9
  · exact .inl check_143_9
  · exact .inl check_151_9
  · exact .inl check_159_9
  · right; decide
  · exact .inl check_183_9
  · exact .inl check_191_9
  · exact .inl check_199_9
  · exact .inl check_215_9
  · exact .inl check_223_9
  · exact .inl check_231_9
  · exact .inl check_239_9
  · exact .inl check_247_9
  · right; decide
  · exact .inl check_263_9
  · exact .inl check_271_9
  · exact .inl check_287_9
  · exact .inl check_295_9

set_option maxHeartbeats 1800000 in
lemma cases_15 {D : ℕ} (hs : Squarefree D) (hd : D % 8=7) (hmax : D≤300) :
    certified D 15 ∨ (D=127 ∧ 15=8) ∨ ((D=167 ∨ D=255) ∧ 15=9) := by
  have h := small_d hs hd hmax
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl check_7_15
  · exact .inl check_15_15
  · exact .inl check_23_15
  · exact .inl check_31_15
  · exact .inl check_39_15
  · exact .inl check_47_15
  · exact .inl check_55_15
  · exact .inl check_71_15
  · exact .inl check_79_15
  · exact .inl check_87_15
  · exact .inl check_95_15
  · exact .inl check_103_15
  · exact .inl check_111_15
  · exact .inl check_119_15
  · exact .inl check_127_15
  · exact .inl check_143_15
  · exact .inl check_151_15
  · exact .inl check_159_15
  · exact .inl check_167_15
  · exact .inl check_183_15
  · exact .inl check_191_15
  · exact .inl check_199_15
  · exact .inl check_215_15
  · exact .inl check_223_15
  · exact .inl check_231_15
  · exact .inl check_239_15
  · exact .inl check_247_15
  · exact .inl check_255_15
  · exact .inl check_263_15
  · exact .inl check_271_15
  · exact .inl check_287_15
  · exact .inl check_295_15

set_option maxHeartbeats 1800000 in
lemma cases_25 {D : ℕ} (hs : Squarefree D) (hd : D % 8=7) (hmax : D≤300) :
    certified D 25 ∨ (D=127 ∧ 25=8) ∨ ((D=167 ∨ D=255) ∧ 25=9) := by
  have h := small_d hs hd hmax
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl check_7_25
  · exact .inl check_15_25
  · exact .inl check_23_25
  · exact .inl check_31_25
  · exact .inl check_39_25
  · exact .inl check_47_25
  · exact .inl check_55_25
  · exact .inl check_71_25
  · exact .inl check_79_25
  · exact .inl check_87_25
  · exact .inl check_95_25
  · exact .inl check_103_25
  · exact .inl check_111_25
  · exact .inl check_119_25
  · exact .inl check_127_25
  · exact .inl check_143_25
  · exact .inl check_151_25
  · exact .inl check_159_25
  · exact .inl check_167_25
  · exact .inl check_183_25
  · exact .inl check_191_25
  · exact .inl check_199_25
  · exact .inl check_215_25
  · exact .inl check_223_25
  · exact .inl check_231_25
  · exact .inl check_239_25
  · exact .inl check_247_25
  · exact .inl check_255_25
  · exact .inl check_263_25
  · exact .inl check_271_25
  · exact .inl check_287_25
  · exact .inl check_295_25

theorem classify {D e a u : ℕ} (hs : Squarefree D) (hd : D%8=7) (hmax : D≤300)
    (he : e=9 ∨ e=15 ∨ e=25)
    (ha : 1<a) (hu : Odd u) (h : D*u^2+1=2^(e-1)*a^e) :
    D=255 ∧ e=9 := by
  have hc : certified D e ∨ (D=127 ∧ e=8) ∨ ((D=167 ∨ D=255) ∧ e=9) := by
    rcases he with rfl|rfl|rfl
    · exact cases_9 hs hd hmax
    · exact cases_15 hs hd hmax
    · exact cases_25 hs hd hmax
  rcases hc with hc|hc|⟨hx,rfl⟩
  · exact (no_point hd hmax (by omega) ha hu hc h).elim
  · omega
  rcases hx with rfl|rfl
  · have h₁ : 167*u^2+1=2^((3:ℕ)-1)*(4*a^3)^3 := by rw [h];ring
    have h₂ : 1 < 4*a^3 := by have := Nat.pow_le_pow_left (by omega : 2≤a) 3;omega
    exact (no_point hd hmax (by decide : 3≤3) h₂ hu check_167_3 h₁).elim
  exact ⟨rfl,rfl⟩

end OMA.SmallSplitOdd

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R2.H1 := by
  intro D e A u hs hd hmax he ha hu h
  exact OMA.SmallSplitOdd.classify hs hd hmax he ha hu h
