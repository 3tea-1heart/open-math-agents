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
structure Place (r : ℝ) : Prop where
  eq : r^3-r^2-r-1=0
  lo : 183/100 ≤ r
  hi : r ≤ 184/100

lemma place : ∃ r : ℝ, Place r := by
  let f (x : ℝ) := x^3-x^2-x-1
  have h : ContinuousOn f (Set.Icc (183/100) (184/100)) := by unfold f;fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (183:ℝ)/100 ≤ 184/100) h
    (show (0:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [f])
  exact ⟨r,he,hr.1,hr.2⟩

noncomputable def value (r : ℝ) (X : C) := X.a+r*X.b+r^2*X.c
noncomputable def tr (r : ℝ) (X : C) := 2*X.a+(1-r)*X.b+(3-r^2)*X.c
noncomputable def dif (r : ℝ) (X : C) := X.b+(1-r)*X.c

variable {r : ℝ}

lemma value_one (r : ℝ) : value r 1=1 := by change value r ⟨1,0,0⟩=1;simp [value]
lemma value_U (r : ℝ) : value r U=r := by simp [U,value]

lemma value_mul (hr : Place r) (X Y : C) : value r (X*Y) = value r X*value r Y := by
  simp only [value,p_mul,prod]
  push_cast
  linear_combination -((X.b:ℝ)*Y.c+X.c*Y.b+(r+1)*X.c*Y.c)*hr.eq

lemma value_pow (hr : Place r) (X : C) (n : ℕ) : value r (X^n) = (value r X)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,value_one]
  | succ n ih => rw [pow_succ,pow_succ,value_mul hr,ih]

lemma value_unit (hr : Place r) (X : C) (h : N X=1) : value r X*value r (adj X)=1 := by
  rw [←value_mul hr,prod_adj,h,sc1,value_one]

lemma value_complex (hr : Place r) (X : C) : 4*value r (adj X) =
    (tr r X)^2 + (3*r^2-2*r-5)*(dif r X)^2 := by
  unfold value tr dif adj
  dsimp
  push_cast
  linear_combination -4*(X.c:ℝ)*(-X.b+X.c*r-X.c)*hr.eq

lemma value_floor (hr : Place r) : 1 ≤ 3*r^2-2*r-5 := by nlinarith [hr.lo]

lemma value_pos (hr : Place r) (X : C) (h : N X=1) : 0 < value r X := by
  have h0 : 0 ≤ value r (adj X) := by
    nlinarith [value_complex hr X,mul_nonneg (show 0≤3*r^2-2*r-5 by linarith [value_floor hr])
      (sq_nonneg (dif r X)),sq_nonneg (tr r X)]
  by_contra! ht
  nlinarith [value_unit hr X h]

lemma coord_bounds (hr : Place r) (X : C) (h : N X=1) (hl : 1 ≤ value r X) (hu : value r X < r) :
    -2 ≤ X.a ∧ X.a ≤ 2 ∧ -2 ≤ X.b ∧ X.b ≤ 2 ∧ -1 ≤ X.c ∧ X.c ≤ 1 := by
  have ha : value r (adj X) ≤ 1 := by nlinarith [value_unit hr X h]
  have ht : (tr r X)^2 + (dif r X)^2 ≤ 4 := by
    nlinarith [value_complex hr X,mul_nonneg (sub_nonneg.mpr (value_floor hr))
      (sq_nonneg (dif r X))]
  have ht1 : -2 ≤ tr r X := by nlinarith [sq_nonneg (dif r X)]
  have ht2 : tr r X ≤ 2 := by nlinarith [sq_nonneg (dif r X)]
  have hv1 : -2 ≤ dif r X := by nlinarith [sq_nonneg (tr r X)]
  have hv2 : dif r X ≤ 2 := by nlinarith [sq_nonneg (tr r X)]
  have hD : 10 ≤ 6*r^2-4*r-2 := by nlinarith [hr.lo]
  have hE : 2*value r X-tr r X=(3*r-1)*dif r X+(6*r^2-4*r-2)*X.c := by
    unfold value tr dif;ring
  have hB : -10 ≤ (3*r-1)*dif r X ∧ (3*r-1)*dif r X ≤ 10 := by
    constructor <;> nlinarith [hr.lo,hr.hi]
  have hc1 : -1 ≤ X.c := by
    by_contra! he
    have he' : (X.c:ℝ) ≤ -2 := by exact_mod_cast (show X.c ≤ -2 by omega)
    nlinarith [hB.2]
  have hc2 : X.c ≤ 1 := by
    by_contra! he
    have he' : (2:ℝ) ≤ X.c := by exact_mod_cast (show 2 ≤ X.c by omega)
    nlinarith [hB.1,hr.hi]
  have hc1' : (-1:ℝ) ≤ X.c := by exact_mod_cast hc1
  have hc2' : (X.c:ℝ) ≤ 1 := by exact_mod_cast hc2
  have hC : -1 < (1-r)*X.c ∧ (1-r)*X.c < 1 := by
    constructor <;> nlinarith [hr.lo,hr.hi]
  unfold dif at hv1 hv2
  have hb1 : -3 < X.b := by exact_mod_cast (show (-3:ℝ) < X.b by linarith)
  have hb2 : X.b < 3 := by exact_mod_cast (show (X.b:ℝ) < 3 by linarith)
  have hx : ((3*X.a+X.b+3*X.c:ℤ):ℝ)=value r X+tr r X := by
    unfold value tr;push_cast;ring
  have hL : -1 ≤ 3*X.a+X.b+3*X.c := by
    exact_mod_cast (show (-1:ℝ) ≤ ((3*X.a+X.b+3*X.c:ℤ):ℝ) by linarith)
  have hU : 3*X.a+X.b+3*X.c < 4 := by
    exact_mod_cast (show ((3*X.a+X.b+3*X.c:ℤ):ℝ) < 4 by linarith [hr.hi])
  omega

end ChainOrbit

namespace ChainOrbit

lemma short_list : ∀ i j : Fin 5, ∀ k : Fin 3,
    let X : C := ⟨(i.val:ℤ)-2,(j.val:ℤ)-2,(k.val:ℤ)-1⟩
    N X=1 → X=1 ∨ X=U ∨ X=V ∨ X=⟨0,0,1⟩ ∨ X=⟨0,2,-1⟩ ∨ X=⟨1,1,1⟩ ∨ X=⟨2,-1,0⟩ := by
  decide +kernel

variable {r : ℝ}

lemma short_unit (hr : Place r) (X : C) (h : N X=1) (hl : 1 ≤ value r X) (hu : value r X<r) :
    X=1 := by
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := coord_bounds hr X h hl hu
  let i : Fin 5 := ⟨(X.a+2).toNat,by omega⟩
  let j : Fin 5 := ⟨(X.b+2).toNat,by omega⟩
  let k : Fin 3 := ⟨(X.c+1).toNat,by omega⟩
  have he : (⟨(i.val:ℤ)-2,(j.val:ℤ)-2,(k.val:ℤ)-1⟩:C)=X := by
    apply C.ext <;> dsimp [i,j,k] <;> omega
  have hh := short_list i j k
  dsimp only at hh
  rw [he] at hh
  have ht := hh h
  rcases ht with h'|h'|h'|h'|h'|h'|h'
  · exact h'
  all_goals
    rw [h'] at hl hu
    norm_num [U,V,value] at hl
    norm_num [U,V,value] at hu <;> nlinarith [hr.lo,hr.hi]

lemma unit_high (hr : Place r) {X : C} (h : N X=1) (hl : 1 ≤ value r X) :
    ∃ k : ℕ, X=U^k := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hl (show 1 < r by linarith [hr.lo])
  have hi : value r (X*V^k)*r^k=value r X := by
    rw [show r^k=value r (U^k) by rw [value_pow hr,value_U],←value_mul hr]
    rw [mul_assoc,←mul_pow,mul_comm V,UV,one_pow,mul_one]
  have hp : 0 < r^k := pow_pos (by linarith [hr.lo]) _
  have he : X*V^k=1 := by
    apply short_unit hr
    · rw [n_mul,h,n_pow,n_V,one_pow,one_mul]
    · exact le_of_mul_le_mul_right (by rw [one_mul,hi];exact hk) hp
    · apply lt_of_mul_lt_mul_right _ hp.le
      rw [hi,← pow_succ'];exact hk'
  exact ⟨k,by calc
    X = X*V^k*U^k := by rw [mul_assoc,← mul_pow,mul_comm V,UV,one_pow,mul_one]
    _ = U^k := by rw [he,one_mul]⟩

lemma unit_power (X : C) (h : N X=1) : ∃ k : ℕ, X=U^k ∨ X=V^k := by
  obtain ⟨r,hr⟩ := place
  rcases le_total 1 (value r X) with hl|hl
  · obtain ⟨k,hk⟩ := unit_high hr h hl
    exact ⟨k,Or.inl hk⟩
  have ht : N (adj X)=1 := by
    have he := congrArg N (prod_adj X)
    rw [n_mul,h,one_mul,sc1,n_one] at he; exact he
  have hl' : 1 ≤ value r (adj X) := by nlinarith [value_unit hr X h, value_pos hr _ ht]
  obtain ⟨k,hk⟩ := unit_high hr ht hl'
  refine ⟨k,Or.inr ?_⟩
  calc
    X = X*adj X*V^k := by rw [mul_assoc,hk,←mul_pow,UV,one_pow,mul_one]
    _ = V^k := by rw [prod_adj,h,sc1,one_mul]

lemma unit_sq (X : C) (h : N X=1) : ∃ S : C, X=S^2 ∨ X=U*S^2 := by
  obtain ⟨k,hk⟩ := unit_power X h
  obtain ⟨j,hj⟩ := Nat.even_or_odd' k
  rcases hk with hk|hk <;> rw [hk] <;> rcases hj with rfl|rfl
  · exact ⟨U^j,Or.inl (by rw [← pow_mul,mul_comm])⟩
  · exact ⟨U^j,Or.inr (by rw [pow_succ',← pow_mul,mul_comm 2 j])⟩
  · exact ⟨V^j,Or.inl (by rw [← pow_mul,mul_comm])⟩
  · refine ⟨V^(j+1),Or.inr ?_⟩
    rw [← pow_mul,show (j+1)*2=2*j+1+1 by omega,pow_succ' V (2*j+1),←mul_assoc,UV,one_mul]

theorem all_units (X : C) (h : N X=1 ∨ N X= -1) :
    ∃ S : C, X=S^2 ∨ X= -(S^2) ∨ X=U*S^2 ∨ X= -(U*S^2) := by
  rcases h with h|h
  · obtain ⟨S,hS⟩ := unit_sq X h
    exact ⟨S,by tauto⟩
  obtain ⟨S,hS⟩ := unit_sq (-X) (by rw [n_neg,h];norm_num)
  refine ⟨S,?_⟩
  rcases hS with hS|hS
  · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp hS))
  · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp hS)))

end ChainOrbit

namespace ChainOrbit
open OMA.R_oeis_a381464_R2_H1_R1_H1_R1

theorem second : H2 := by
  intro a b c h
  let X : C := ⟨a,b,c⟩
  obtain ⟨S,hS⟩ := all_units X h
  refine ⟨S.a,S.b,S.c,?_⟩
  rcases hS with hs|hs|hs|hs
  · left
    have h1 := congrArg C.a hs
    have h2 := congrArg C.b hs
    have h3 := congrArg C.c hs
    simp only [sq,p_mul,prod,X] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · right;left
    have h1 := congrArg C.a hs
    have h2 := congrArg C.b hs
    have h3 := congrArg C.c hs
    simp only [sq,p_neg,minus,p_mul,prod,X] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · right;right;left
    have h1 := congrArg C.a hs
    have h2 := congrArg C.b hs
    have h3 := congrArg C.c hs
    simp only [sq,p_mul,prod,U,X] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · right;right;right
    have h1 := congrArg C.a hs
    have h2 := congrArg C.b hs
    have h3 := congrArg C.c hs
    simp only [sq,p_neg,minus,p_mul,prod,U,X] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

end ChainOrbit

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H1_R1.H2 := ChainOrbit.second
