import OMAReductions.R_oeis_a381464_R2_H1_R1_H1_R1

/-!
Source: https://oeis.org/A381464
Source: https://github.com/lefttosolve2/open-math-agents/pull/239453
Credit: @MBimrose isolated this arithmetic case. @science-prince supplied
the Tribonacci reduction and its descent in PR 330833. The earlier
bounded case is by @para1lel (PR 375871) and was shortened separately.

The Number Rosette argument here uses returns in the cubic ring
Z[U] with U³=U²+U+1. Multiplication by the positive unit U moves every
unit of norm one to a bounded interval. A separate congruence kernel
lifts from s to s², with s=2t+1. Euclidean division follows by rounding
in the basis 1, U⁻¹, U−1 and bounding the norm in the eight octants.
Thus the two remaining hypotheses need no assumption on the class number
or fundamental unit, and no cutoff on the integer variables.
-/

/-! Integer coordinates in the cubic ring with U^3=U^2+U+1. -/
namespace ChainOrbit

structure C where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

lemma C.ext {x y : C} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
  cases x
  cases y
  simp_all

def plus (x y : C) : C := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def minus (x : C) : C := ⟨-x.a,-x.b,-x.c⟩
def prod (x y : C) : C :=
  ⟨x.a*y.a+x.b*y.c+x.c*y.b+x.c*y.c,
   x.a*y.b+x.b*y.a+x.b*y.c+x.c*y.b+2*x.c*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a+x.b*y.c+x.c*y.b+2*x.c*y.c⟩
instance : Add C := ⟨plus⟩
instance : Neg C := ⟨minus⟩
instance : Mul C := ⟨prod⟩
instance : Zero C := ⟨⟨0,0,0⟩⟩
instance : One C := ⟨⟨1,0,0⟩⟩

lemma p_add (x y : C) : x+y=plus x y := rfl
lemma p_mul (x y : C) : x*y=prod x y := rfl
lemma p_neg (x : C) : -x=minus x := rfl
lemma p_zero : (0:C)=⟨0,0,0⟩ := rfl
lemma p_one : (1:C)=⟨1,0,0⟩ := rfl

instance : CommRing C := CommRing.ofMinimalAxioms
  (by intros;apply C.ext <;> simp only [p_add,plus] <;> ring)
  (by intros;apply C.ext <;> simp only [p_add,p_zero,plus] <;> ring)
  (by intros;apply C.ext <;> simp only [p_add,p_neg,p_zero,minus,plus] <;> ring)
  (by intros;apply C.ext <;> simp only [p_mul,prod] <;> ring)
  (by intros;apply C.ext <;> simp only [p_mul,prod] <;> ring)
  (by intros;apply C.ext <;> simp only [p_mul,p_one,prod] <;> ring)
  (by intros;apply C.ext <;> simp only [p_mul,p_add,prod,plus] <;> ring)

def sc (d : ℤ) : C := ⟨d,0,0⟩
lemma sc1 : sc 1=1 := rfl
lemma sc0 : sc 0=0 := rfl
lemma sc_mul (a b : ℤ) : sc (a*b)=sc a*sc b := by
  apply C.ext <;> simp [p_mul,prod,sc]
lemma sc_pow (a : ℤ) (k : ℕ) : sc (a^k)=sc a^k := by
  induction k with
  | zero => simp [sc1]
  | succ k ih => rw [pow_succ,pow_succ,sc_mul,ih]
lemma prod_sc (d : ℤ) (x : C) : sc d * x = ⟨d*x.a,d*x.b,d*x.c⟩ := by
  apply C.ext <;> simp [p_mul,prod,sc]

def U : C := ⟨0,1,0⟩
def V : C := ⟨-1,-1,1⟩
lemma UV : U*V=1 := by decide
lemma p_sub (x y : C) : x-y= ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩ := by
  rw [sub_eq_add_neg,p_add,p_neg]
  simp [plus,minus,sub_eq_add_neg]

def N (x : C) : ℤ := x.a^3+x.a^2*x.b+3*x.a^2*x.c-x.a*x.b^2-4*x.a*x.b*x.c-
  x.a*x.c^2+x.b^3+x.b^2*x.c-x.b*x.c^2+x.c^3

def adj (x : C) : C := ⟨x.a^2+x.a*x.b+3*x.a*x.c-x.b^2-2*x.b*x.c,
  -x.a*x.b-x.b^2-x.b*x.c+2*x.c^2,-x.a*x.c+x.b^2+x.b*x.c-x.c^2⟩

lemma prod_adj (x : C) : x*adj x=sc (N x) := by
  apply C.ext <;> simp only [p_mul,prod,adj,N,sc] <;> ring

lemma n_sc (n : ℤ) : N (sc n)=n^3 := by simp [sc,N]
lemma n_U : N U=1 := by norm_num [N,U]
lemma n_V : N V=1 := by norm_num [N,V]
lemma n_one : N 1=1 := by decide
lemma n_neg (x : C) : N (-x) = -N x := by simp only [N,p_neg,minus];ring
lemma n_zero : N 0=0 := by rw [← sc0,n_sc];norm_num
set_option maxHeartbeats 1800000 in
lemma n_mul (x y : C) : N (x*y) = N x*N y := by
  simp only [p_mul,prod,N]
  ring

lemma n_pow (x : C) (k : ℕ) : N (x^k) = N x^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,n_one]
  | succ k ih => rw [pow_succ,pow_succ,n_mul,ih]

lemma sc_cancel {d : ℤ} (hd : d ≠ 0) {x y : C} (he : sc d*x=sc d*y) : x=y := by
  rw [prod_sc,prod_sc] at he
  obtain ⟨ha,hb,hc⟩ := C.mk.inj he
  exact C.ext (mul_left_cancel₀ hd ha) (mul_left_cancel₀ hd hb) (mul_left_cancel₀ hd hc)

end ChainOrbit

namespace ChainOrbit
def F (x y z : ℤ) := x^3-x^2*y-2*x^2*z+x*y^2-2*x*y*z+y^3+2*y^2*z+2*y*z^2+2*z^3

lemma cube_box (x y z m : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxm : x ≤ m) (hym : y ≤ m) (hzm : z ≤ m) : x*y*z ≤ m^3 := by
  rw [show m^3=m*m*m by ring]
  have hm : 0 ≤ m := hx.trans hxm
  exact mul_le_mul (mul_le_mul hxm hym hy hm) hzm hz (mul_self_nonneg _)

set_option maxHeartbeats 1000000 in
lemma octants (x y z m : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxm : x ≤ m) (hym : y ≤ m) (hzm : z ≤ m) :
    2*|F x y z| ≤ 15*m^3 ∧ 2*|F (-x) y z| ≤ 15*m^3 ∧
    2*|F x (-y) z| ≤ 15*m^3 ∧ 2*|F (-x) (-y) z| ≤ 15*m^3 := by
  have hm := hx.trans hxm
  have h0 : 0 ≤ m^3 := by positivity
  have X := cube_box x x x m hx hx hx hxm hxm hxm
  have Y := cube_box y y y m hy hy hy hym hym hym
  have Z := cube_box z z z m hz hz hz hzm hzm hzm
  have Xy := cube_box x x y m hx hx hy hxm hxm hym
  have Xz := cube_box x x z m hx hx hz hxm hxm hzm
  have Yx := cube_box x y y m hx hy hy hxm hym hym
  have Yz := cube_box y y z m hy hy hz hym hym hzm
  have Zy := cube_box y z z m hy hz hz hym hzm hzm
  have M := cube_box x y z m hx hy hz hxm hym hzm
  have P : 0 ≤ x^3 := by positivity
  have S : 0 ≤ y^3 := by positivity
  have T : 0 ≤ z^3 := by positivity
  have Py : 0 ≤ x^2*y := by positivity
  have Pz : 0 ≤ x^2*z := by positivity
  have Qx : 0 ≤ x*y^2 := by positivity
  have Qz : 0 ≤ y^2*z := by positivity
  have Ry : 0 ≤ y*z^2 := by positivity
  have V : 0 ≤ x*y*z := by positivity
  have A := mul_nonneg (sq_nonneg (2*x-y)) hz
  have B := mul_nonneg (sq_nonneg (2*y-x)) hz
  have hx2 := pow_le_pow_left₀ hx hxm 2
  have hy2 := pow_le_pow_left₀ hy hym 2
  have D : x^3-x^2*y+y^3 ≤ m^3 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxm),
      mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hym),
      mul_nonneg (sub_nonneg.mpr hy2) hy]
  have E : x*y^2-2*x*y*z+2*y^2*z ≤ 2*m^3 := by
    rcases le_total y (2*z) with h|h
    · linarith only [Yz,mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr h)]
    · have hxy : x*y ≤ m^2 := by rw [sq];exact mul_le_mul hxm hym hy hm
      linarith only [h0,mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h),
        mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hym),
        mul_nonneg (sub_nonneg.mpr hy2) hz]
  unfold F
  have h2 : ∀ v : ℤ, 2*|v|≤15*m^3 ↔ -15*m^3≤2*v ∧ 2*v≤15*m^3 := by
    intro v;rw [show 2*|v|=|2*v| by rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)],abs_le];rw [neg_mul]
  simp only [h2]
  exact ⟨⟨by linarith only [Xy,Xz,M,P,Qx,S,Qz,Ry,T,h0],
          by linarith only [D,E,Zy,Z,Pz,h0]⟩,
    ⟨by linarith only [X,Xy,Xz,Yx,V,S,Qz,Ry,T,h0],
      by linarith only [A,Y,Yz,Zy,Z,P,Py,Qx]⟩,
    ⟨by linarith only [Xz,Y,Zy,P,Py,Qx,V,Qz,T,h0],
      by linarith only [X,Xy,Yx,A,Yz,Z,S,Ry]⟩,
    ⟨by linarith only [X,Yx,Y,Xz,B,Zy,Py,T],
      by linarith only [Xy,Yz,Z,P,Pz,Qx,V,S,Ry,h0]⟩⟩

lemma f_box (x y z m : ℤ) (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) :
    2*|F x y z| ≤ 15*m^3 := by
  have aux (a b c : ℤ) (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) (h : 0 ≤ c) :
      2*|F a b c| ≤ 15*m^3 := by
    obtain ⟨h1,h2,h3,h4⟩ := octants |a| |b| c m (abs_nonneg _) (abs_nonneg _) h ha hb
      ((le_abs_self c).trans hc)
    rcases le_total 0 a with ha'|ha' <;> rcases le_total 0 b with hb'|hb'
    · simpa [abs_of_nonneg ha',abs_of_nonneg hb'] using h1
    · simpa [abs_of_nonneg ha',abs_of_nonpos hb'] using h3
    · simpa [abs_of_nonpos ha',abs_of_nonneg hb'] using h2
    · simpa [abs_of_nonpos ha',abs_of_nonpos hb'] using h4
  rcases le_total 0 z with h|h
  · exact aux _ _ _ hx hy hz h
  have H := aux (-x) (-y) (-z) (by simpa using hx) (by simpa using hy) (by simpa using hz) (by omega)
  rwa [show F (-x) (-y) (-z) = -F x y z by unfold F;ring,abs_neg] at H

end ChainOrbit

namespace ChainOrbit

def basis (x y z : ℤ) : C := ⟨x-y-z,z-y,y⟩
lemma norm_basis (x y z : ℤ) : N (basis x y z) = F x y z := by unfold N basis F;dsimp;ring

lemma nearest (a b : ℤ) (h : b ≠ 0) : ∃ k : ℤ, |2*(a-b*k)| ≤ |b| := by
  have hi := Int.emod_nonneg a h
  have hu := Int.emod_lt_abs a h
  have he := Int.emod_add_mul_ediv a b
  by_cases ht : 2*(a % b) ≤ |b|
  · exact ⟨a/b,by rw [abs_le];omega⟩
  rcases lt_or_gt_of_ne h with hb|hb
  · refine ⟨a/b-1,?_⟩
    rw [abs_of_neg hb] at hu ht ⊢
    rw [mul_sub b,mul_one,abs_le];omega
  · refine ⟨a/b+1,?_⟩
    rw [abs_of_pos hb] at hu ht ⊢
    rw [mul_add,mul_one,abs_le];omega

lemma division_box (D : C) (b : ℤ) (h : b≠0) :
    ∃ Y : C, |N (D-sc b*Y)| < |b|^3 := by
  let a := D.a+D.b+2*D.c
  let d := D.c
  let c := D.b+D.c
  obtain ⟨u,hu⟩ := nearest a b h
  obtain ⟨v,hv⟩ := nearest d b h
  obtain ⟨w,hw⟩ := nearest c b h
  let R := D-sc b*basis u v w
  have he : sc 2*R=basis (2*(a-b*u)) (2*(d-b*v)) (2*(c-b*w)) := by
    unfold R
    rw [prod_sc,p_sub,prod_sc]
    apply C.ext <;> dsimp [basis,a,d,c] <;> ring
  have ht := f_box _ _ _ _ hu hv hw
  rw [←norm_basis,←he,n_mul,n_sc,abs_mul] at ht
  refine ⟨basis u v w,?_⟩
  change |N R| < |b|^3
  have h0 : 0 < |b|^3 := pow_pos (abs_pos.mpr h) _
  norm_num at ht
  linarith

lemma smaller (X D : C) (h : N D≠0) : ∃ Y : C, (N (X-D*Y)).natAbs < (N D).natAbs := by
  obtain ⟨Y,hY⟩ := division_box (X*adj D) (N D) h
  rw [←prod_adj,show X*adj D - D*adj D*Y=(X-D*Y)*adj D by ring,n_mul,abs_mul] at hY
  have he : N (adj D) = (N D)^2 := by
    apply mul_left_cancel₀ h
    rw [← n_mul,prod_adj,n_sc]
    ring
  rw [he,abs_pow] at hY
  have hi : |N (X-D*Y)| < |N D| := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg |N D|)
    rw [← pow_succ'];exact hY
  refine ⟨Y,?_⟩
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hi
  exact_mod_cast hi

lemma zero_three : ∀ x y z : ZMod 3, x^3+x^2*y+3*x^2*z-x*y^2-4*x*y*z-
    x*z^2+y^3+y^2*z-y*z^2+z^3=0 → x=0 ∧ y=0 ∧ z=0 := by decide

lemma N_zero (X : C) (h : N X = 0) : X=0 := by
  induction hs : X.a.natAbs+X.b.natAbs+X.c.natAbs using Nat.strong_induction_on generalizing X with
  | h k ih =>
    have hz := congrArg (Int.cast : ℤ → ZMod 3) h
    unfold N at hz
    push_cast at hz
    obtain ⟨ha,hb,hc⟩ := zero_three X.a X.b X.c hz
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
    let Y : C := ⟨a,b,c⟩
    have he : X=sc 3*Y := by rw [prod_sc];exact C.ext ha hb hc
    by_cases hk : k=0
    · rw [p_zero];apply C.ext <;> dsimp <;> omega
    rw [he,n_mul,n_sc] at h
    have hy : N Y=0 := by norm_num at h; exact h
    have hlt : Y.a.natAbs+Y.b.natAbs+Y.c.natAbs<k := by
      dsimp [Y]
      norm_num at ha hb hc
      omega
    rw [he,ih _ hlt Y hy rfl,mul_zero]

end ChainOrbit

namespace ChainOrbit

def mem (s : ℤ) (E X : C) : Prop := ∃ W : C, X*E = sc s*W

lemma norm_dvd {s : ℤ} {E X : C} (hc : E.c=1) (h : mem s E X) : s ∣ N X := by
  obtain ⟨W,hW⟩ := h
  have he : sc (N X)*E = sc s * (adj X*W) := by
    rw [←prod_adj,show X*adj X*E=adj X*(X*E) by ring,hW];ring
  rw [prod_sc,prod_sc,hc,mul_one] at he
  exact ⟨_,(C.mk.inj he).2.2⟩

lemma span (s : ℤ) (E : C) (hs : s≠0) :
    ∃ D : C, mem s E D ∧ N D ≠ 0 ∧ ∀ X : C, mem s E X → D ∣ X := by
  classical
  let P (n : ℕ) := ∃ D : C, mem s E D ∧ N D ≠ 0 ∧ (N D).natAbs=n
  have h : ∃ n, P n := ⟨_,sc s,⟨E,rfl⟩,by rw [n_sc];exact pow_ne_zero _ hs,rfl⟩
  obtain ⟨D,hD,h0,hN⟩ := Nat.find_spec h
  refine ⟨D,hD,h0,?_⟩
  intro X hx
  obtain ⟨Y,hy⟩ := smaller X D h0
  have hm : mem s E (X-D*Y) := by
    obtain ⟨W,hW⟩ := hx
    obtain ⟨Z,hZ⟩ := hD
    refine ⟨W-Z*Y,?_⟩
    rw [sub_mul,mul_right_comm D Y E,hW,hZ]
    ring
  refine ⟨Y,sub_eq_zero.mp (N_zero _ ?_)⟩
  by_contra hn
  have ht := Nat.find_min' h (show P _ from ⟨_,hm,hn,rfl⟩)
  omega

def E (k : ℤ) : C := ⟨4*k^2-2*k-1,-2*k,1⟩
def target (k : ℤ) : C := ⟨1-k,0,k⟩
def W₀ : C := ⟨-1,0,1⟩

lemma target_product (k s : ℤ) (h : 4*k^3-4*k^2+1=s^2) :
    target k*E k = sc s^2*W₀ := by
  rw [← sc_pow,prod_sc,← h]
  apply C.ext <;> simp only [p_mul,prod,target,E,W₀] <;> ring

lemma target_kernel {k s : ℤ} {w y : C} (he : target k*w = sc s*y) :
    ∃ T : C, w = sc s*T + sc w.c * E k := by
  rw [prod_sc] at he
  have h0 := congrArg C.a he
  have h1 := congrArg C.b he
  have h2 := congrArg C.c he
  simp only [target,p_mul,prod] at h0 h1 h2
  refine ⟨⟨y.a+y.c-2*k*y.b,y.b,0⟩,?_⟩
  rw [prod_sc,prod_sc,p_add]
  apply C.ext <;> dsimp [plus,E]
  · linear_combination h0 + h2 - 2*k*h1
  · linear_combination h1
  · ring

lemma target_multiple {k s : ℤ} (h : 4*k^3-4*k^2+1=s^2) {w y : C}
    (he : target k*w = sc s*y) : ∃ Z : C, target k*w^2=sc s^2*Z := by
  obtain ⟨T,ht⟩ := target_kernel he
  refine ⟨target k*T^2+(sc s*T+sc s*T+sc w.c*E k)*sc w.c*W₀,?_⟩
  conv_lhs => rw [ht]
  linear_combination (sc w.c*(sc s*T+sc s*T+sc w.c*E k)) * target_product k s h

lemma factor_target {k s : ℤ} (hs : s≠0) (h : 4*k^3-4*k^2+1=s^2) :
    ∃ D Z : C, N Z=1 ∧ target k=Z*D^2 := by
  have ht := target_product k s h
  have hm : mem s (E k) (target k) := ⟨sc s*W₀,by rw [ht,sq,mul_assoc]⟩
  obtain ⟨D,hD,h0,hG⟩ := span s (E k) hs
  obtain ⟨w,hw⟩ := hG (sc s) ⟨E k,rfl⟩
  obtain ⟨y,hy⟩ := hG _ hm
  have he : target k*w = sc s*y := by rw [hy,hw];ring
  obtain ⟨Z,hZ⟩ := target_multiple h he
  have hz : target k=Z*D^2 := by
    apply sc_cancel (pow_ne_zero 2 hs)
    rw [sc_pow]
    linear_combination target k*(sc s+D*w)*hw + D^2*hZ
  refine ⟨D,Z,?_,hz⟩
  obtain ⟨r,hr⟩ := norm_dvd rfl hD
  have hl : N (target k)=s^2 := by rw [← h];dsimp [target,N];ring
  rw [hz,n_mul,n_pow,hr,mul_pow,mul_left_comm] at hl
  have hi : N Z*r^2=1 := mul_left_cancel₀ (pow_ne_zero 2 hs)
    (by rw [mul_one];exact hl)
  have hr0 : r ≠ 0 := by intro he;rw [he] at hi;norm_num at hi
  have hr1 : 1 ≤ r^2 := by have := sq_pos_of_ne_zero hr0;omega
  have hz0 : 0 < N Z := by nlinarith
  nlinarith

end ChainOrbit

namespace ChainOrbit
open OMA.R_oeis_a381464_R2_H1_R1_H1_R1

theorem first : H1 := by
  intro q t _ he
  have hi : (t:ℤ)*(t+1)=q*((q:ℤ)+1)^2 := by exact_mod_cast he
  let k : ℤ := q+1
  let s : ℤ := 2*t+1
  have hn : 4*k^3-4*k^2+1=s^2 := by unfold k s;linear_combination -4*hi
  obtain ⟨D,Z,hZ,hD⟩ := factor_target (by unfold s;omega) hn
  refine ⟨Z.a,Z.b,Z.c,D.a,D.b,D.c,Or.inl hZ,?_,?_,?_⟩
  · have h := congrArg C.a hD
    simp only [sq,p_mul,prod,target,k] at h
    linear_combination h
  · have h := congrArg C.b hD
    simp only [sq,p_mul,prod,target,k] at h
    linear_combination h
  · have h := congrArg C.c hD
    simp only [sq,p_mul,prod,target,k] at h
    linear_combination h

end ChainOrbit

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H1_R1.H1 := ChainOrbit.first
