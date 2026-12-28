import OMAReductions.R_mo_446494_R3_H2_R1_H2_R1
import Mathlib

-- Reduction mo-446494.R3.H2.R1.H2.R1.H1.R1 of step mo-446494.R3.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-
The scale of the two squares can be made the same by putting n = r+l
and multiplying the second argument by 3^r. Write Z = s^(k+1).
The three quantities a+b, a-b, 2*3^(n+1)*w then satisfy a cubic identity.
A Vieta move removes common denominators without using a division by Z.
Over F₃[X] a polynomial triple on the zero fibre that goes through the
origin is trivial, by descent on the sum of the three degrees.

The main result below is obstruction. Assume that every coefficient s_i
with i ≥ 5 satisfies 3^(p+1-ceil(i/2)) ∣ s_i, with truncated subtraction.
The grid at 0,9,18,27,36 makes s(3X)/3^p integral by interpolation.
The descent first makes it constant modulo 3, then determines it modulo 9.
The remaining borderline coefficient s₄ is controlled by substituting
X ↦ π³ X with π⁵ = 3. Finally X ↦ √3 X gives an impossible polynomial
identity u³ + c²u = c³X over F₃. Thus some index 5 ≤ i ≤ 2p must fail
the bound. In particular this proves the entire p = 1 and p = 2 cases.

The two remaining statements separate k = 0 from a positive k.
Both use the equal scales and the extra divisibility at the points 3j
forced by the scalar equation. The parameters r and l have disappeared.
-/

namespace OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1

open Polynomial QuadraticAlgebra
open OMA.R_mo_446494_R3_H2_R1_H2_R1 (zeroSqs noTieAux threePrime red_zero dvd3coeff)

/-- Constant denominator. Only the singular coefficients in degrees 5 to 2p remain. -/
def H1 : Prop :=
  ∀ (p n : ℕ) (c : ℤ) (s w a b : ℤ[X]),
    3 ≤ p → ¬ (3:ℤ) ∣ c → ¬ 3 ∣ s → ¬ 3 ∣ (s-w) → ¬ 3 ∣ a → ¬ 3^(n+1) ∣ b →
    (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i) →
    (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) →
    (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c)) →
    (∀ j : ℕ, ∃ v : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(p) * (v:ℚ)) →
    (∀ j : ℕ, (3:ℤ)^(p+1) ∣ w.eval (3*(j:ℤ))) →
    (∀ j : ℕ, ∃ v : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p) * (v:ℚ)) →
    (∀ j : ℕ, ∃ v : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+p) * (v:ℚ)) →
    (∀ j : ℕ, (3:ℤ)^(n+1+p+1) ∣ a.eval (3*(j:ℤ))) →
    (∀ j : ℕ, (3:ℤ)^(n+1+p+1) ∣ b.eval (3*(j:ℤ))) →
    s*(a^2+b^2+2*3^(2*n+2)*w^2)+w*(a^2-b^2) ≠
      2*3^(2*n+1)*(16*(3*X+4)*(3^p*C c)^3-s^3)

/-- Nonconstant power of s. The two square arguments have the same grid scale. -/
def H2 : Prop :=
  ∀ (p k n : ℕ) (c : ℤ) (s w a b : ℤ[X]),
    let m := p*(k+1)
    let z := s^(k+1)
    let D := s^k*(3^p*C c)
    0 < k → (∃ j : ℕ, k+1=2^j) →
    3 ≤ p → ¬ (3:ℤ) ∣ c → ¬ 3 ∣ s → ¬ 3 ∣ (z-w) → ¬ 3 ∣ a → ¬ 3^(n+1) ∣ b →
    (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i) →
    (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) →
    (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c)) →
    (∀ j : ℕ, ∃ v : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m) * (v:ℚ)) →
    (∀ j : ℕ, (3:ℤ)^(m+1) ∣ w.eval (3*(j:ℤ))) →
    (∀ j : ℕ, ∃ v : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (v:ℚ)) →
    (∀ j : ℕ, ∃ v : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (v:ℚ)) →
    (∀ j : ℕ, (3:ℤ)^(n+1+m+1) ∣ a.eval (3*(j:ℤ))) →
    (∀ j : ℕ, (3:ℤ)^(n+1+m+1) ∣ b.eval (3*(j:ℤ))) →
    z*(a^2+b^2+2*3^(2*n+2)*w^2)+w*(a^2-b^2) ≠
      2*3^(2*n+1)*(16*(3*X+4)*D^3-z^3)

private abbrev Res := (ZMod 3)[X]
private noncomputable def rho : ℤ[X] →+* Res := mapRingHom (Int.castRingHom (ZMod 3))

lemma rho3 : rho 3 = 0 := (red_zero _).mpr dvd_rfl

lemma rhoX : rho X = X := map_X _

lemma rhoC (c : ℤ) : rho (C c) = C (c : ZMod 3) := by
  change (C c).map _ = _
  rw [map_C,eq_intCast]

-- Over the residue field, two squares with equal nonzero weights at zero cannot cancel.
lemma diagZeroOne (p q : Res) (hp : p.eval 0 ≠ 0) (hq : q.eval 0 = p.eval 0)
    (n : ℕ) (u v : Res) (hu : u.natDegree ≤ n)
    (h : p*u^2+q*v^2 = 0) : u = 0 := by
  induction n generalizing u v with
  | zero =>
    have h0 := congrArg (eval 0) h
    simp only [eval_add,eval_mul,eval_pow,hq,← mul_add,eval_zero] at h0
    have hz := (zeroSqs _ _ ((mul_eq_zero.mp h0).resolve_left hp)).1
    rw [eq_C_of_natDegree_le_zero hu, coeff_zero_eq_eval_zero, hz, map_zero]
  | succ n ih =>
    have h0 := congrArg (eval 0) h
    simp only [eval_add,eval_mul,eval_pow,hq,← mul_add,eval_zero] at h0
    obtain ⟨h1,h2⟩ := zeroSqs _ _ ((mul_eq_zero.mp h0).resolve_left hp)
    obtain ⟨a,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero u).trans h1)
    obtain ⟨b,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero v).trans h2)
    by_cases ha : a = 0
    · simp [ha]
    rw [natDegree_X_mul ha] at hu
    have hh : p*a^2+q*b^2=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod 3)))
      linear_combination h
    rw [ih a b (by omega) hh,mul_zero]

lemma diagZero (p q u v : Res) (hp : p.eval 0 ≠ 0) (hq : q.eval 0 = p.eval 0)
    (h : p*u^2+q*v^2 = 0) : u = 0 ∧ v = 0 :=
  ⟨diagZeroOne p q hp hq _ _ _ le_rfl h,
    diagZeroOne q p (by rwa [hq]) hq.symm _ _ _ le_rfl (by rw [add_comm]; exact h)⟩

lemma charThree : (3:Res) = 0 := by
  rw [← map_ofNat rho 3]
  exact rho3

lemma twoTerms (u : ℤ[X]) :
    u = C (u.coeff 0) + C (u.coeff 1)*X + X^2*u.divX.divX := by
  have h := X_mul_divX_add u
  have g := X_mul_divX_add u.divX
  rw [coeff_divX] at g
  linear_combination -h-X*g

lemma mod3Dvd (x : ℤ) : (3:ℤ) ∣ x ↔ (x : ZMod 3) = 0 := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).symm

lemma posDeg (u : Res) (hu : u.eval 0 = 0) (du : u ≠ 0) : 0 < u.natDegree := by
  by_contra! h
  exact du (by rw [eq_C_of_natDegree_le_zero h,coeff_zero_eq_eval_zero,hu,map_zero])

-- Vieta descent for polynomial triples over F₃. Replacing the largest coordinate lowers degree.
lemma markDown (c : ZMod 3) (u v w : Res)
    (hv : v.eval 0 = 0) (hw : w.eval 0 = 0)
    (du : u ≠ 0) (dv : v ≠ 0) (dw : w ≠ 0)
    (lv : v.natDegree ≤ u.natDegree) (lw : w.natDegree ≤ u.natDegree)
    (he : C c*(u^2+v^2+w^2)+u*v*w=0) :
    (-(C c*u)-v*w).natDegree < u.natDegree := by
  have hi := posDeg v hv dv
  have hj := posDeg w hw dw
  have heq : u*v*w = -(C c*(u^2+v^2+w^2)) := by linear_combination he
  have hd := congrArg natDegree heq
  rw [natDegree_mul (mul_ne_zero du dv) dw,natDegree_mul du dv,natDegree_neg] at hd
  have h1 := natDegree_mul_le (p := C c) (q := u^2+v^2+w^2)
  have h2 := natDegree_add_le (u^2+v^2) (w^2)
  have h3 := natDegree_add_le (u^2) (v^2)
  simp only [natDegree_C,natDegree_pow] at h1 h2 h3
  have le : v.natDegree+w.natDegree ≤ u.natDegree := by omega
  by_cases hm : -(C c*u)-v*w=0
  · rw [hm,natDegree_zero]; omega
  have he' : u*(-(C c*u)-v*w)=C c*(v^2+w^2) := by linear_combination -he
  have hd' := congrArg natDegree he'
  rw [natDegree_mul du hm] at hd'
  have h4 := natDegree_mul_le (p := C c) (q := v^2+w^2)
  have h5 := natDegree_add_le (v^2) (w^2)
  simp only [natDegree_C,natDegree_pow] at h4 h5
  omega

lemma markTrivial (n : ℕ) (c : ZMod 3) (u v w : Res) (hc : c ≠ 0)
    (hu : u.eval 0 = 0) (hv : v.eval 0 = 0) (hw : w.eval 0 = 0)
    (hl : u.natDegree+v.natDegree+w.natDegree ≤ n)
    (he : C c*(u^2+v^2+w^2)+u*v*w=0) : u=0 ∧ v=0 ∧ w=0 := by
  induction n using Nat.strong_induction_on generalizing c u v w with
  | h n ih =>
    have hn : (C c : Res) ≠ 0 := C_ne_zero.mpr hc
    have two (a b : Res) (h : C c*(a^2+b^2)=0) : a=0 ∧ b=0 := by
      apply diagZero (C c) (C c) a b (by simpa using hc) rfl
      rw [← mul_add]; exact h
    by_cases du : u=0
    · subst u
      exact ⟨rfl,two v w (by simpa using he)⟩
    by_cases dv : v=0
    · subst v
      have t := two u w (by simpa using he)
      exact (du t.1).elim
    by_cases dw : w=0
    · subst w
      have t := two u v (by simpa using he)
      exact (du t.1).elim
    exfalso
    have step (a b d : Res) (ha : a.eval 0=0) (hb : b.eval 0=0) (hd : d.eval 0=0)
        (da : a≠0) (db : b≠0) (dd : d≠0) (lb : b.natDegree ≤ a.natDegree)
        (ld : d.natDegree ≤ a.natDegree) (ln : a.natDegree+b.natDegree+d.natDegree ≤ n)
        (e : C c*(a^2+b^2+d^2)+a*b*d=0) : False := by
      have less := markDown _ _ _ _ hb hd da db dd lb ld e
      have dec : (-(C c*a)-b*d).natDegree+(C c*b).natDegree+(C c*d).natDegree<n := by
        rw [natDegree_mul hn db,natDegree_mul hn dd,natDegree_C]
        omega
      have eq : C (c^2)*((-(C c*a)-b*d)^2+(C c*b)^2+(C c*d)^2)+
          (-(C c*a)-b*d)*(C c*b)*(C c*d)=0 := by
        rw [map_pow]
        linear_combination (C c)^3*e
      have hh := ih _ dec _ _ _ _ (pow_ne_zero 2 hc) (by simp [ha,hb,hd])
        (by simp [hb]) (by simp [hd]) le_rfl eq
      exact mul_ne_zero hn db hh.2.1
    by_cases h : v.natDegree ≤ u.natDegree
    · by_cases h' : w.natDegree ≤ u.natDegree
      · exact step u v w hu hv hw du dv dw h h' hl he
      · exact step w u v hw hu hv dw du dv (by omega) (by omega) (by omega) (by linear_combination he)
    · by_cases h' : w.natDegree ≤ v.natDegree
      · exact step v u w hv hu hw dv du dw (by omega) h' (by omega) (by linear_combination he)
      · exact step w u v hw hu hv dw du dv (by omega) (by omega) (by omega) (by linear_combination he)

section
variable {R : Type} [CommRing R]
variable (π : R) (e : R →+* ZMod 3)
variable (reg : ∀ x y : R, π*x=π*y → x=y)
variable (hπ : e π = 0) (ker : ∀ x : R, e x = 0 → π ∣ x)

private noncomputable def phi (e : R →+* ZMod 3) : R[X] →+* Res := mapRingHom e

-- A regular element π with residue field F₃ will be used at three different scales.
include reg in
lemma regPow (n : ℕ) {x y : R} (h : π^n*x=π^n*y) : x=y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ' π n,mul_assoc,mul_assoc] at h
    exact ih (reg _ _ h)

include reg in
lemma regPoly (n : ℕ) {x y : R[X]} (h : C π^n*x=C π^n*y) : x=y := by
  ext i
  apply regPow π reg n
  rw [← map_pow] at h
  simpa only [coeff_C_mul] using congrArg (fun f : R[X] => f.coeff i) h

include ker in
lemma phiDvd (p : R[X]) (h : phi e p = 0) : C π ∣ p := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply ker
  change p.map e = 0 at h
  rw [← coeff_map,h,coeff_zero]

include hπ in
lemma phiZero : phi e (C π) = 0 := by
  change (C π).map e = 0
  rw [map_C,hπ,map_zero]

include reg hπ ker in
lemma cancelUnit (m : ℕ) (u t : R[X]) (hu : phi e u ≠ 0)
    (h : C π^m ∣ u*t) : C π^m ∣ t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    obtain ⟨q,hq⟩ := h
    rw [pow_succ',mul_assoc] at hq
    have hr := congrArg (phi e) hq
    rw [map_mul,map_mul,phiZero π e hπ,zero_mul] at hr
    obtain ⟨d,rfl⟩ := phiDvd π e ker _ ((mul_eq_zero.mp hr).resolve_left hu)
    have hd : u*d=C π^m*q := by
      apply regPoly π reg 1
      rw [pow_one]
      linear_combination hq
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih _ ⟨q,hd⟩)

include reg in
lemma lowEval (m : ℕ) (u : R[X]) (h : π^(m+1) ∣ (C π^m*u).eval 0) : π ∣ u.eval 0 := by
  obtain ⟨t,ht⟩ := h
  rw [eval_mul,eval_pow,eval_C,pow_succ,mul_assoc] at ht
  exact ⟨t,regPow π reg _ ht⟩

-- Two unit coordinates would give an isotropic binary form at the origin.
include reg hπ ker in
lemma lone (n : ℕ) (s t u v w : R[X]) (hs : (phi e s).eval 0 ≠ 0)
    (hu : phi e u ≠ 0) (hw : π^((n+1)+1) ∣ w.eval 0)
    (he : C π^(n+1)*s*(u^2+v^2+w^2)+u*v*w=(C π^n)^3*C π^2*t) :
    phi e v = 0 := by
  by_contra hv
  have d : C π^(n+1) ∣ (u*v)*w := by
    refine ⟨C π*(C π^n)^2*t-s*(u^2+v^2+w^2),?_⟩
    rw [pow_succ' (C π) n] at he ⊢
    linear_combination he
  obtain ⟨r,rfl⟩ := cancelUnit π e reg hπ ker _ _ w
    (by rw [map_mul]; exact mul_ne_zero hu hv) d
  obtain ⟨k,hk⟩ := lowEval π reg _ r hw
  have e0 : (phi e r).eval 0=0 := by
    change (r.map e).eval 0 = 0
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,hk,map_mul,hπ,zero_mul]
  have h : s*(u^2+v^2+(C π^(n+1)*r)^2)+u*v*r=C π*(C π^n)^2*t := by
    apply regPoly π reg (n+1)
    rw [pow_succ' (C π) n] at he ⊢
    linear_combination he
  have h' := congrArg (phi e) h
  rw [pow_succ' (C π) n] at h'
  simp only [map_add,map_mul,map_pow,phiZero π e hπ,zero_mul,
    zero_pow (by decide : 2 ≠ 0),add_zero] at h'
  apply noTieAux _ (-(phi e r)) hs (by simp [e0]) _ _ _ hu le_rfl
  rw [show 2*phi e u*phi e v*(-phi e r) =
      phi e u*phi e v*phi e r-3*(phi e u*phi e v*phi e r) by ring,charThree,zero_mul,sub_zero]
  exact h'

-- Flip the unique unit coordinate and absorb the denominator by multiplying the others by s.
include reg hπ ker in
lemma jump (n : ℕ) (s t u v w : R[X]) (hs : (phi e s).eval 0 ≠ 0)
    (du : phi e u ≠ 0) (hu : π^((n+1)+1) ∣ u.eval 0)
    (hv : π^((n+1)+1) ∣ v.eval 0) (hw : π^((n+1)+1) ∣ w.eval 0)
    (he : C π^(n+1)*s*(u^2+v^2+w^2)+u*v*w=(C π^n)^3*C π^2*t) :
    ∃ x y z : R[X], π^(n+1) ∣ x.eval 0 ∧ π^(n+1) ∣ y.eval 0 ∧ π^(n+1) ∣ z.eval 0 ∧
      C π*(C π^n*s^2*(x^2+y^2+z^2)+x*y*z)=(C π^n)^3*(s^3*t) := by
  have dv := lone π e reg hπ ker n s t u v w hs du hw he
  have dw := lone π e reg hπ ker n s t u w v hs du hv (by linear_combination he)
  have d : C π^(n+1) ∣ u*(v*w) := by
    refine ⟨C π*(C π^n)^2*t-s*(u^2+v^2+w^2),?_⟩
    rw [pow_succ' (C π) n] at he ⊢
    linear_combination he
  obtain ⟨q,hq⟩ := cancelUnit π e reg hπ ker _ _ _ du d
  have eq : s*(u^2+v^2+w^2)+u*q=C π*(C π^n)^2*t := by
    apply regPoly π reg (n+1)
    rw [pow_succ' (C π) n] at he ⊢
    linear_combination he-u*hq
  have hr := congrArg (phi e) eq
  simp only [map_add,map_mul,map_pow,phiZero π e hπ,dv,dw,
    zero_pow (by decide : 2 ≠ 0),add_zero,zero_mul] at hr
  have dx : phi e (-(s*u)-q)=0 := by
    rw [map_sub,map_neg,map_mul]
    apply mul_left_cancel₀ du
    linear_combination -hr
  obtain ⟨x,hx⟩ := phiDvd π e ker _ dx
  obtain ⟨y,hy⟩ := phiDvd π e ker (s*v) (by rw [map_mul,dv,mul_zero])
  obtain ⟨z,hz⟩ := phiDvd π e ker (s*w) (by rw [map_mul,dw,mul_zero])
  have sq : π^((n+1)+1) ∣ q.eval 0 := by
    have h := mul_dvd_mul (dvd_trans (pow_dvd_pow π (Nat.le_succ (n+1))) hv) hw
    obtain ⟨b,hb⟩ := h
    have he' := congrArg (eval 0) hq
    rw [eval_mul, eval_mul,eval_pow,eval_C] at he'
    refine ⟨b,regPow π reg (n+1) ?_⟩
    rw [← he',hb,mul_assoc]
  have sc (a b : R[X]) (hab : a=C π*b) (ha : π^((n+1)+1) ∣ a.eval 0) :
      π^(n+1) ∣ b.eval 0 := by
    rw [hab,eval_mul,eval_C,pow_succ' π (n+1)] at ha
    obtain ⟨k,hk⟩ := ha
    rw [mul_assoc] at hk
    exact ⟨k,reg _ _ hk⟩
  refine ⟨x,y,z,sc _ _ hx ?_,sc _ _ hy ?_,sc _ _ hz ?_,?_⟩
  · rw [eval_sub,eval_neg,eval_mul]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hu _)) sq
  · rw [eval_mul]; exact dvd_mul_of_dvd_right hv _
  · rw [eval_mul]; exact dvd_mul_of_dvd_right hw _
  · have h : C π^(n+1)*s^2*((-(s*u)-q)^2+(s*v)^2+(s*w)^2)+
        (-(s*u)-q)*(s*v)*(s*w)=(C π^n)^3*C π^2*(s^3*t) := by
      linear_combination s^3*he - (2*s^3*u+s^2*q)*hq
    rw [hx,hy,hz,pow_succ' (C π) n] at h
    apply regPoly π reg 2
    linear_combination h

-- Allow one extra factor of π on the left. Descend to exponent zero to force the target residue to vanish.
include reg hπ ker in
lemma markResidue (n : ℕ) (s t u v w : R[X]) (hs : (phi e s).eval 0 ≠ 0)
    (hu : π^(n+1) ∣ u.eval 0) (hv : π^(n+1) ∣ v.eval 0) (hw : π^(n+1) ∣ w.eval 0)
    (he : C π*(C π^n*s*(u^2+v^2+w^2)+u*v*w)=(C π^n)^3*t) :
    phi e t = 0 := by
  induction n generalizing s t u v w with
  | zero =>
    have hz := congrArg (phi e) he
    simpa [phiZero π e hπ] using hz.symm
  | succ n ih =>
    have step (a b d : R[X]) (da : phi e a ≠ 0)
        (ha : π^(n+1+1) ∣ a.eval 0) (hb : π^(n+1+1) ∣ b.eval 0) (hd : π^(n+1+1) ∣ d.eval 0)
        (ee : C π*(C π^(n+1)*s*(a^2+b^2+d^2)+a*b*d)=(C π^(n+1))^3*t) : phi e t=0 := by
      obtain ⟨x,y,z,hx,hy,hz,h⟩ := jump π e reg hπ ker n s t a b d hs da ha hb hd
        (by
          apply regPoly π reg 1
          rw [pow_one]
          rw [pow_succ' (C π) n] at ee ⊢
          linear_combination ee)
      have hi := ih (s^2) (s^3*t) x y z (by rw [map_pow,eval_pow]; exact pow_ne_zero _ hs)
        hx hy hz h
      rw [map_mul,map_pow] at hi
      exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 3 (fun h => hs (by rw [h,eval_zero])))
    by_cases du : phi e u=0
    · by_cases dv : phi e v=0
      · by_cases dw : phi e w=0
        · obtain ⟨a,rfl⟩ := phiDvd π e ker u du
          obtain ⟨b,rfl⟩ := phiDvd π e ker v dv
          obtain ⟨d,rfl⟩ := phiDvd π e ker w dw
          have sc (a : R[X]) (ha : π^(n+1+1) ∣ (C π*a).eval 0) : π^(n+1) ∣ a.eval 0 := by
            rw [eval_mul,eval_C,pow_succ' π (n+1)] at ha
            obtain ⟨k,hk⟩ := ha
            rw [mul_assoc] at hk
            exact ⟨k,reg _ _ hk⟩
          apply ih s t a b d hs (sc _ hu) (sc _ hv) (sc _ hw)
          apply regPoly π reg 3
          rw [pow_succ' (C π) n] at he
          linear_combination he
        · exact step w u v dw hw hu hv (by linear_combination he)
      · exact step v u w dv hv hu hw (by linear_combination he)
    · exact step u v w du hu hv hw he

-- A constant s modulo π forces two powers of π in the target instead of one.
include reg hπ ker in
lemma markDescent (n : ℕ) (c : ZMod 3) (s t u v w : R[X]) (hc : c ≠ 0)
    (hs : phi e s = C c) (ht : phi e t = 0)
    (hu : π^(n+1) ∣ u.eval 0) (hv : π^(n+1) ∣ v.eval 0) (hw : π^(n+1) ∣ w.eval 0)
    (he : C π^n*s*(u^2+v^2+w^2)+u*v*w=(C π^n)^3*t) :
    C π^2 ∣ t := by
  induction n generalizing c s t u v w with
  | zero =>
    simp only [pow_zero,one_mul,one_pow] at he
    have rz (p : R[X]) (h : π^(0+1) ∣ p.eval 0) : (phi e p).eval 0=0 := by
      obtain ⟨j,hj⟩ := h
      change (p.map e).eval 0=0
      rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,hj,pow_one,map_mul,hπ,zero_mul]
    have h := congrArg (phi e) he
    simp only [map_add,map_pow,map_mul,hs,ht] at h
    obtain ⟨du,dv,dw⟩ := markTrivial _ _ _ _ _ hc (rz _ hu) (rz _ hv) (rz _ hw) le_rfl h
    obtain ⟨x,rfl⟩ := phiDvd π e ker u du
    obtain ⟨y,rfl⟩ := phiDvd π e ker v dv
    obtain ⟨z,rfl⟩ := phiDvd π e ker w dw
    refine ⟨s*(x^2+y^2+z^2)+C π*x*y*z,?_⟩
    linear_combination -he
  | succ n ih =>
    have hs0 : (phi e s).eval 0≠0 := by rwa [hs,eval_C]
    have step (a b d : R[X]) (da : phi e a ≠ 0)
        (ha : π^(n+1+1) ∣ a.eval 0) (hb : π^(n+1+1) ∣ b.eval 0) (hd : π^(n+1+1) ∣ d.eval 0)
        (ee : C π^(n+1)*s*(a^2+b^2+d^2)+a*b*d=(C π^(n+1))^3*t) : C π^2 ∣ t := by
      obtain ⟨x,y,z,hx,hy,hz,h⟩ := jump π e reg hπ ker n s (C π*t) a b d hs0 da ha hb hd
        (by rw [pow_succ' (C π) n] at ee ⊢;linear_combination ee)
      have h' : C π^n*s^2*(x^2+y^2+z^2)+x*y*z=(C π^n)^3*(s^3*t) := by
        apply regPoly π reg 1
        rw [pow_one]
        linear_combination h
      have hi := ih (c^2) (s^2) (s^3*t) x y z (pow_ne_zero _ hc)
        (by rw [map_pow,hs,map_pow]) (by rw [map_mul,ht,mul_zero]) hx hy hz h'
      exact cancelUnit π e reg hπ ker 2 _ _ (by rw [map_pow,hs]; exact pow_ne_zero _ (C_ne_zero.mpr hc)) hi
    by_cases du : phi e u=0
    · by_cases dv : phi e v=0
      · by_cases dw : phi e w=0
        · obtain ⟨a,rfl⟩ := phiDvd π e ker u du
          obtain ⟨b,rfl⟩ := phiDvd π e ker v dv
          obtain ⟨d,rfl⟩ := phiDvd π e ker w dw
          have sc (a : R[X]) (ha : π^(n+1+1) ∣ (C π*a).eval 0) : π^(n+1) ∣ a.eval 0 := by
            rw [eval_mul,eval_C,pow_succ' π (n+1)] at ha
            obtain ⟨k,hk⟩ := ha
            rw [mul_assoc] at hk
            exact ⟨k,reg _ _ hk⟩
          apply ih c s t a b d hc hs ht (sc _ hu) (sc _ hv) (sc _ hw)
          apply regPoly π reg 3
          rw [pow_succ' (C π) n] at he
          linear_combination he
        · exact step w u v dw hw hu hv (by linear_combination he)
      · exact step v u w dv hv hu hw (by linear_combination he)
    · exact step u v w du hu hv hw he

end

-- The three coordinates are a+b, a-b, and twice the scaled w.
lemma packageShape {R : Type} [CommRing R] (x s d t a b w : R) (n m : ℕ)
    (ht : 64*(3*x+4)*d^3-4*s^3=3*t)
    (h : (3^m*s+w)*a^2+(3^m*s-w)*b^2 =
      3^(2*n+1)*(32*(3*x+4)*(3^m*d)^3-(3^m*s+w)^3-(3^m*s-w)^3)) :
    3^(n+1+m)*s*((a+b)^2+(a-b)^2+(2*3^(n+1)*w)^2)+(a+b)*(a-b)*(2*3^(n+1)*w)=
      (3^(n+1+m))^3*t := by
  rw [pow_add (3:R) (n+1) m,pow_succ (3:R) n]
  rw [pow_succ (3:R) (2*n),mul_comm 2 n,pow_mul] at h
  linear_combination 6*3^n*h + 9*(3^n)^3*(3^m)^3*ht

lemma factorTarget {R : Type} [CommRing R] (x d y p u v : R)
    (hp : p*u=3) (hq : p^2=3*v) :
    64*(3*(p*x)+4)*d^3-4*(d+p*y)^3 =
      3*(p*(28*u*d^3+64*x*d^3-4*d^2*y-4*p*d*y^2-4*v*y^3)) := by
  linear_combination -84*d^3*hp-4*p*y^3*hq

section
variable {R : Type} [CommRing R]
variable (π : R) (e : R →+* ZMod 3)
variable (reg : ∀ x y : R, π*x=π*y → x=y)
variable (hπ : e π = 0) (ker : ∀ x : R, e x = 0 → π ∣ x)

include reg hπ ker in
lemma markApply (m n q : ℕ) (c : ZMod 3) (s d t a b w x : R[X]) (hc : c ≠ 0)
    (hp : π^q=3) (hs : phi e s = C c)
    (ha : (3:R)^(n+1+m)*π ∣ a.eval 0) (hb : (3:R)^(n+1+m)*π ∣ b.eval 0)
    (hw : (3:R)^m*π ∣ w.eval 0)
    (ht : 64*(3*x+4)*d^3-4*s^3 = 3*(C π*t))
    (h : (3^m*s+w)*a^2+(3^m*s-w)*b^2 =
      3^(2*n+1)*(32*(3*x+4)*(3^m*d)^3-(3^m*s+w)^3-(3^m*s-w)^3)) :
    phi e t=0 := by
  have he := packageShape _ _ _ _ _ _ _ n m ht h
  have hr : C π^(q*(n+1+m))=(3:R[X])^(n+1+m) := by
    rw [← map_pow,pow_mul,hp,map_pow,map_ofNat]
  have hh : π^(q*(n+1+m)+1)=(3:R)^(n+1+m)*π := by rw [pow_succ,pow_mul,hp]
  have hm : π^(q*(n+1+m)+1) ∣ (2*3^(n+1)*w).eval 0 := by
    rw [hh,eval_mul,eval_mul,eval_pow,eval_ofNat,eval_ofNat]
    obtain ⟨y,hy⟩ := hw
    refine ⟨2*y,?_⟩
    rw [hy,pow_add (3:R) (n+1) m]
    ring
  have h2 := markDescent π e reg hπ ker (q*(n+1+m)) c s (C π*t)
    (a+b) (a-b) (2*3^(n+1)*w) hc hs (by rw [map_mul,phiZero π e hπ,zero_mul])
    (by rw [hh,eval_add];exact dvd_add ha hb)
    (by rw [hh,eval_sub];exact dvd_sub ha hb) hm (by rw [hr]; exact he)
  obtain ⟨z,hz⟩ := h2
  have hz' : t=C π*z := by
    apply regPoly π reg 1
    rw [pow_one]
    linear_combination hz
  rw [hz',map_mul,phiZero π e hπ,zero_mul]

end

lemma remFour : (4:Res)=1 := by
  rw [show (4:Res)=3+1 by ring,charThree,zero_add]

lemma rem28 : (28:Res)=1 := by
  rw [show (28:Res)=3*9+1 by ring,charThree,zero_mul,zero_add]

lemma rem64 : (64:Res)=1 := by
  rw [show (64:Res)=3*21+1 by ring,charThree,zero_mul,zero_add]

section
variable {R : Type} [CommRing R]
variable (π : R) (e : R →+* ZMod 3)

private noncomputable def stretch (π : R) : ℤ[X] →+* R[X] :=
  eval₂RingHom (Int.castRingHom R[X]) (C π*X)

lemma stretchX : stretch π X=C π*X := eval₂_X _ _
lemma stretchC (a : ℤ) : stretch π (C a)=(a:R[X]) := by
  rw [show C a = (a:ℤ[X]) by simp,map_intCast]

lemma stretch0 (a : ℤ[X]) : (stretch π a).eval 0 = (a.eval 0:ℤ) := by
  have h := congrArg (stretch π) (X_mul_divX_add a)
  rw [map_add,map_mul,stretchX,stretchC] at h
  calc
    _ = _ := congrArg (eval 0) h.symm
    _ = _ := by simp [coeff_zero_eq_eval_zero]

lemma stretchDiv (u y : R) (hπ : π*u=3) (n : ℕ) (a : ℤ[X])
    (ha : (3:ℤ)^(n+1) ∣ a.eval 0) :
    (3:R)^n*π ∣ (stretch y a).eval 0 := by
  obtain ⟨y,hy⟩ := ha
  rw [stretch0,hy,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_succ]
  refine ⟨u*(y:R),?_⟩
  linear_combination -(3:R)^n*(y:R)*hπ

lemma phiC (a : R) : phi e (C a) = C (e a) := map_C _

-- If s(yX) = 3^p z with constant nonzero residue of z, K has to vanish modulo π.
lemma forceShape (reg : ∀ x y : R, π*x=π*y → x=y)
    (hπ : e π = 0) (ker : ∀ x : R, e x = 0 → π ∣ x)
    (q : ℕ) (u y : R) (hQ : π^q=3) (hu : π*u=3)
    (p k n : ℕ) (c : ℤ) (s w a b : ℤ[X]) (z K : R[X])
    (hc : ¬ (3:ℤ) ∣ c)
    (hs : stretch y s=3^p*z)
    (hz : phi e z = C (c : ZMod 3))
    (ht : 64*(3*(C y*X)+4)*(z^k*(c:R[X]))^3-4*(z^(k+1))^3 =
      3*(C π*((z^k)^3*K)))
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (ha : (3:ℤ)^(n+1+p*(k+1)+1) ∣ a.eval 0) (hb : (3:ℤ)^(n+1+p*(k+1)+1) ∣ b.eval 0)
    (he : (s^(k+1)+w)*a^2+(s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3-(s^(k+1)+w)^3-(s^(k+1)-w)^3)) :
    phi e K = 0 := by
  have h1 : stretch y (s^(k+1))=3^(p*(k+1))*z^(k+1) := by
    rw [map_pow,hs,mul_pow,← pow_mul]
  have h2 : stretch y (s^k*(3^p*C c))=3^(p*(k+1))*(z^k*(c:R[X])) := by
    rw [map_mul,map_pow,hs,mul_pow,← pow_mul,map_mul,map_pow,map_ofNat,stretchC,
      Nat.mul_succ,pow_add]
    ring
  have e' := congrArg (stretch y) he
  rw [map_add,map_mul,map_mul,map_pow (stretch y) a,map_pow (stretch y) b,map_add,map_sub,h1,
    map_mul,map_pow (stretch y) 3,map_ofNat,map_sub,map_sub,map_mul,map_pow,h2,
    map_pow,map_pow,map_add,map_sub,h1,map_mul,map_ofNat,map_add,map_mul,
    map_ofNat,stretchX,map_ofNat] at e'
  have hn := mt (mod3Dvd c).mpr hc
  have h := markApply π e reg hπ ker (p*(k+1)) n q ((c:ZMod 3)^(k+1))
    _ _ _ _ _ _ _ (pow_ne_zero _ hn) hQ (by rw [map_pow,hz,map_pow])
    (stretchDiv π u y hu _ a ha) (stretchDiv π u y hu _ b hb) (stretchDiv π u y hu _ w hw) ht e'
  rw [map_mul,map_pow,map_pow,hz] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (pow_ne_zero _ (C_ne_zero.mpr hn)))

lemma forceSlope (reg : ∀ x y : R, π*x=π*y → x=y)
    (hπ : e π = 0) (ker : ∀ x : R, e x = 0 → π ∣ x)
    (q : ℕ) (u v : R) (hQ : π^q=3) (hu : π*u=3) (hv : π^2=3*v)
    (p k n : ℕ) (c : ℤ) (s w a b : ℤ[X]) (H : R[X])
    (hc : ¬ (3:ℤ) ∣ c)
    (hs : stretch π s=3^p*((c:R[X])+C π*H))
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (ha : (3:ℤ)^(n+1+p*(k+1)+1) ∣ a.eval 0) (hb : (3:ℤ)^(n+1+p*(k+1)+1) ∣ b.eval 0)
    (he : (s^(k+1)+w)*a^2+(s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3-(s^(k+1)+w)^3-(s^(k+1)-w)^3)) :
    C (e u)*C (c:ZMod 3)^3 + X*C (c:ZMod 3)^3 -
      C (c:ZMod 3)^2*phi e H - C (e v)*(phi e H)^3 = 0 := by
  let z := (c:R[X])+C π*H
  let K := 28*C u*(c:R[X])^3+64*X*(c:R[X])^3-
    4*(c:R[X])^2*H-4*C π*(c:R[X])*H^2-4*C v*H^3
  have ht : 64*(3*(C π*X)+4)*(z^k*(c:R[X]))^3-4*(z^(k+1))^3 =
      3*(C π*((z^k)^3*K)) := by
    have h := factorTarget X (c:R[X]) H (C π) (C u) (C v)
      (by rw [← map_mul,hu,map_ofNat]) (by rw [← map_pow,hv,map_mul,map_ofNat])
    rw [pow_succ z k]
    dsimp [z,K]
    linear_combination (((c:R[X])+C π*H)^k)^3*h
  have hz : phi e z = C (c : ZMod 3) := by
    dsimp [z]
    rw [map_add,map_mul,phiZero π e hπ,zero_mul,add_zero,map_intCast]
    simp
  have hk := forceShape π e reg hπ ker q u π hQ hu p k n c s w a b z K hc hs hz ht hw ha hb he
  have xx : phi e X = X := map_X _
  dsimp [K] at hk
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,phiC,xx,hπ,map_zero,
    mul_zero,zero_mul,sub_zero,remFour,rem28,rem64,one_mul,map_intCast] at hk
  simpa using hk

end

private abbrev Ext5 := AdjoinRoot ((X:ℤ[X])^5-3)
private noncomputable def rt5 : Ext5 := AdjoinRoot.root ((X:ℤ[X])^5-3)

-- Use the fifth root of 3 only through its defining relation, cancellation and reduction at zero.
lemma rtFifth : rt5^5 = 3 := by
  have he := AdjoinRoot.eval₂_root ((X:ℤ[X])^5-3)
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_ofNat,sub_eq_zero] at he
  exact he

lemma rtCancel {x y : Ext5} (h : rt5*x = rt5*y) : x = y := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective y
  unfold rt5 at h
  rw [← AdjoinRoot.mk_X,← map_mul,← map_mul,AdjoinRoot.mk_eq_mk,← mul_sub] at h
  obtain ⟨r,hr⟩ := h
  have hx : ¬ (X:ℤ[X]) ∣ X^5-3 := by
    rw [X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
    norm_num
  have hd : (X:ℤ[X]) ∣ (X^5-3)*r := by rw [← hr]; exact dvd_mul_right _ _
  obtain ⟨z,rfl⟩ := (prime_X.dvd_or_dvd hd).resolve_left hx
  rw [AdjoinRoot.mk_eq_mk]
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R:=ℤ))
  linear_combination hr

lemma rtMapProof : eval₂ (Int.castRingHom (ZMod 3)) 0 ((X:ℤ[X])^5-3) = 0 := by
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_ofNat]
  decide

private noncomputable def red5 : Ext5 →+* ZMod 3 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 3)) 0 rtMapProof

lemma rtMap : red5 rt5 = 0 := AdjoinRoot.lift_root rtMapProof

lemma rtDvd (x : Ext5) (h : red5 x = 0) : rt5 ∣ x := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have e : AdjoinRoot.mk ((X:ℤ[X])^5-3) p =
      rt5 * AdjoinRoot.mk ((X:ℤ[X])^5-3) p.divX + (p.coeff 0 : Ext5) := by
    have hp := congrArg (AdjoinRoot.mk ((X:ℤ[X])^5-3)) (X_mul_divX_add p)
    rw [map_add,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C,eq_intCast] at hp
    exact hp.symm
  rw [e,map_add,map_mul,rtMap,zero_mul,zero_add,map_intCast] at h
  obtain ⟨j,hj⟩ := (mod3Dvd _).mpr h
  rw [e,hj,Int.cast_mul,Int.cast_ofNat,← rtFifth]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 5 ≠ 0)) _)

lemma fifthPower {R : Type} [CommRing R] (x d h π : R) (he : π^5=3) :
    64*(3*(π^3*x)+4)*d^3-4*(d+π^2*h)^3 =
    3*(π*(28*π^4*d^3+64*π^2*x*d^3-4*d^2*π*h-4*π^3*d*h^2-4*h^3)) := by
  linear_combination (-84*d^3-4*π*h^3)*he

-- At y = π³ and π⁵ = 3 the leading residue is the cube of the perturbation.
lemma fifthSlope (p k n : ℕ) (c : ℤ) (s w a b : ℤ[X]) (H : Ext5[X])
    (hc : ¬ (3:ℤ) ∣ c)
    (hs : stretch (rt5^3) s = 3^p*((c:Ext5[X])+C rt5^2*H))
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (ha : (3:ℤ)^(n+1+p*(k+1)+1) ∣ a.eval 0) (hb : (3:ℤ)^(n+1+p*(k+1)+1) ∣ b.eval 0)
    (he : (s^(k+1)+w)*a^2+(s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3-(s^(k+1)+w)^3-(s^(k+1)-w)^3)) : phi red5 H = 0 := by
  let z := (c:Ext5[X])+C rt5^2*H
  let K := 28*C rt5^4*(c:Ext5[X])^3+64*C rt5^2*X*(c:Ext5[X])^3-
    4*(c:Ext5[X])^2*C rt5*H-4*C rt5^3*(c:Ext5[X])*H^2-4*H^3
  have ht : 64*(3*(C (rt5^3)*X)+4)*(z^k*(c:Ext5[X]))^3-4*(z^(k+1))^3 =
      3*(C rt5*((z^k)^3*K)) := by
    have h := fifthPower X (c:Ext5[X]) H (C rt5) (by rw [← map_pow,rtFifth,map_ofNat])
    rw [pow_succ z k,map_pow]
    dsimp [z,K]
    linear_combination (((c:Ext5[X])+C rt5^2*H)^k)^3*h
  have hz : phi red5 z = C (c:ZMod 3) := by
    dsimp [z]
    rw [map_add,map_mul,map_pow,phiZero rt5 red5 rtMap,zero_pow (by decide : 2 ≠ 0),
      zero_mul,add_zero,map_intCast]
    simp
  have hk := forceShape rt5 red5 (fun _ _ => rtCancel) rtMap rtDvd 5 (rt5^4) (rt5^3)
    rtFifth (by rw [← pow_succ',rtFifth]) p k n c s w a b z K hc hs hz ht hw ha hb he
  dsimp [K] at hk
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,phiZero rt5 red5 rtMap,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),
    remFour,zero_mul,mul_zero,zero_add,zero_sub,neg_zero,one_mul,neg_eq_zero] at hk
  by_contra hh
  exact pow_ne_zero 3 hh hk

lemma evalAt (u : ℤ[X]) (m j : ℕ) (a : ℤ)
    (h : u.eval₂ (Int.castRingHom ℚ) (((9*j:ℕ):ℚ)/3) = (3:ℚ)^m * (a:ℚ)) :
    u.eval (3*(j:ℤ)) = (3:ℤ)^m*a := by
  have ht := eval₂_at_apply (p := u) (Int.castRingHom ℚ) (3*(j:ℤ))
  rw [eq_intCast,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,eq_intCast] at ht
  rw [show (((9*j:ℕ):ℚ)/3) = 3*(j:ℚ) by push_cast;ring,ht] at h
  exact_mod_cast h

lemma expandFour (u : ℤ[X]) : u = C (u.coeff 0)+C (u.coeff 1)*X+
    C (u.coeff 2)*X^2+C (u.coeff 3)*X^3 + X^4*u.divX.divX.divX.divX := by
  have h := twoTerms u
  have g := twoTerms u.divX.divX
  simp only [coeff_divX] at g
  linear_combination h+X^2*g

lemma expandFive (s : ℤ[X]) : s = C (s.coeff 0)+C (s.coeff 1)*X+
    C (s.coeff 2)*X^2+C (s.coeff 3)*X^3+C (s.coeff 4)*X^4+
    X^5*s.divX.divX.divX.divX.divX := by
  have h := X_mul_divX_add s.divX.divX.divX.divX
  simp only [coeff_divX] at h
  linear_combination expandFour s-X^4*h

lemma sampleMain (p k j : ℕ) (s : ℤ[X]) (c : ℤ)
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c)) :
    3^(p*(k+1)+1) ∣ (s^(k+1)).eval (3*(j:ℤ))-3^(p*(k+1))*c^(k+1) ∧
    3^(p*(k+1)+1) ∣ (s^k*(3^p*C c)).eval (3*(j:ℤ))-3^(p*(k+1))*c^(k+1) := by
  obtain ⟨v,hv,hh⟩ := hs (9*j)
  have ev := evalAt _ _ _ _ hv
  push_cast at hh
  have hd : (3:ℤ) ∣ v-c := by
    obtain ⟨w,hw⟩ := hh
    exact ⟨w+3*(j:ℤ)*c+c,by linear_combination hw⟩
  constructor
  · rw [eval_pow,ev,mul_pow,← pow_mul,← mul_sub,pow_succ (3:ℤ) (p*(k+1))]
    exact mul_dvd_mul_left _ (dvd_trans hd (sub_dvd_pow_sub_pow _ _ _))
  · rw [eval_mul,eval_pow,eval_mul,eval_pow,eval_ofNat,eval_C,ev,mul_pow,← pow_mul]
    rw [pow_succ (3:ℤ) (p*(k+1))]
    have he : (3:ℤ)^ (p*k)*v^k*(3^p*c)-3^(p*(k+1))*c^(k+1) =
        3^(p*(k+1))*((v^k-c^k)*c) := by
      rw [mul_add p k 1,mul_one,pow_add,pow_succ c k]
      ring
    rw [he]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left (dvd_trans hd (sub_dvd_pow_sub_pow _ _ _)) _)

lemma getSample (p : ℕ) (s : ℤ[X]) (c : ℤ)
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c)) (j : ℕ) :
    3^(p+1) ∣ s.eval (3*(j:ℤ))-3^p*c := by
  simpa using (sampleMain p 0 j s c hs).1

lemma stretchedCoeff {R : Type} [CommRing R] (π : R) (s : ℤ[X]) (i : ℕ) :
    (stretch π s).coeff i=π^i*(s.coeff i:R) := by
  induction s using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,coeff_add,coeff_add,Int.cast_add,mul_add,hf,hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,stretchC,map_pow,stretchX,mul_pow,← map_pow,
      show (a:R[X])=C (a:R) by simp,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    split <;> simp_all [mul_comm]

lemma powerCoeff (m : ℕ) (s : ℤ[X]) : (3:ℤ[X])^m ∣ s ↔ ∀ i, (3:ℤ)^m ∣ s.coeff i := by
  rw [← C_dvd_iff_dvd_coeff,map_pow,map_ofNat]

lemma expandHigh (u : ℤ[X]) (m : ℕ) (hh : ∀ i : ℕ, 5 ≤ i → (3:ℤ)^m ∣ u.coeff i) :
    (3:ℤ[X])^m ∣ u.divX.divX.divX.divX.divX := by
  rw [powerCoeff]
  intro i
  simp only [coeff_divX]
  exact hh _ (by omega)

lemma stretchedAt (s : ℤ[X]) (j : ℤ) :
    (stretch (3:ℤ) s).eval j=s.eval (3*j) := by
  induction s using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,eval_add,eval_add,hf,hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,stretchC,map_pow,stretchX]
    simp

lemma primeCancel (p : ℕ) (a : ℤ) (h : 3^(p+1) ∣ 24*a) : 3^p ∣ a := by
  rw [pow_succ',show (24:ℤ)*a=3*(8*a) by ring] at h
  have d := (mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).mp h
  have hc : IsCoprime (3:ℤ) 8 := ⟨3,-1,by norm_num⟩
  exact (show IsCoprime ((3:ℤ)^p) 8 from hc.pow_left).dvd_of_dvd_mul_left d

-- Recover the first five coefficients from values at 0 through 4. Clearing the denominators costs one factor of 3.
lemma interpolate (p : ℕ) (u : ℤ[X])
    (hh : ∀ i : ℕ, 5 ≤ i → (3:ℤ)^(p+1) ∣ u.coeff i)
    (hs : ∀ j : ℕ, (3:ℤ)^(p+1) ∣ u.eval j) : (3:ℤ[X])^p ∣ u := by
  obtain ⟨z,hz⟩ := expandHigh u (p+1) hh
  have h (j : ℕ) : ∃ d : ℤ, u.coeff 0+u.coeff 1*(j:ℤ)+u.coeff 2*(j:ℤ)^2+
      u.coeff 3*(j:ℤ)^3+u.coeff 4*(j:ℤ)^4 = 3^(p+1)*d := by
    obtain ⟨a,ha⟩ := hs j
    have hm := congrArg (eval (j:ℤ)) (expandFive u)
    rw [hz] at hm
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat] at hm
    exact ⟨a-(j:ℤ)^5*z.eval (j:ℤ),by linear_combination ha-hm⟩
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  obtain ⟨c,hc⟩ := h 2
  obtain ⟨d,hd⟩ := h 3
  obtain ⟨f,hf⟩ := h 4
  push_cast at ha hb hc hd hf
  rw [powerCoeff]
  intro i
  by_cases hi : 5 ≤ i
  · exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (hh i hi)
  apply primeCancel
  interval_cases i
  · exact ⟨24*a,by linear_combination 24*ha⟩
  · exact ⟨-50*a+96*b-72*c+32*d-6*f,by linear_combination -50*ha+96*hb-72*hc+32*hd-6*hf⟩
  · exact ⟨35*a-104*b+114*c-56*d+11*f,by linear_combination 35*ha-104*hb+114*hc-56*hd+11*hf⟩
  · exact ⟨-10*a+36*b-48*c+28*d-6*f,by linear_combination -10*ha+36*hb-48*hc+28*hd-6*hf⟩
  · exact ⟨a-4*b+6*c-4*d+f,by linear_combination ha-4*hb+6*hc-4*hd+hf⟩

lemma tauIntegral (p : ℕ) (s : ℤ[X]) (c : ℤ)
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c))
    (hh : ∀ i : ℕ, 5 ≤ i → (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i) :
    (3:ℤ[X])^p ∣ stretch (3:ℤ) s := by
  have h : (3:ℤ[X])^p ∣ stretch (3:ℤ) s-3^p*C c := by
    apply interpolate
    · intro i hi
      rw [← map_ofNat C 3,← map_pow,← map_mul,coeff_sub,coeff_C,if_neg (by omega),sub_zero,
        stretchedCoeff,Int.cast_id]
      apply dvd_trans (pow_dvd_pow (3:ℤ) (show p+1 ≤ i+(p+1-(i+1)/2) by omega))
      rw [pow_add]
      exact mul_dvd_mul_left _ (hh i hi)
    · intro j
      rw [eval_sub,stretchedAt,eval_mul,eval_pow,eval_ofNat,eval_C]
      exact getSample p s c hs j
  exact (dvd_sub_left (dvd_mul_right _ (C c))).mp h

-- Read the coefficient bounds as a divisibility assertion after rescaling the indeterminate.
lemma weightedLift {R : Type} [CommRing R] (π : R) (q r b p : ℕ)
    (s : ℤ[X]) (c : ℤ) (hπ : π^q=3) (hb : b ≤ q)
    (h0 : (3:ℤ)^(p+1) ∣ s.eval 0-3^p*c)
    (hs : ∀ i : ℕ, 0 < i → ∃ l : ℕ, (3:ℤ)^l ∣ s.coeff i ∧ q*p+b ≤ r*i+q*l) :
    ∃ H : R[X], stretch (π^r) s=3^p*((c:R[X])+C π^b*H) := by
  have h : C (π^(q*p+b)) ∣ stretch (π^r) (s-3^p*C c) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [stretchedCoeff,← map_ofNat C 3,← map_pow,← map_mul,coeff_sub,coeff_C]
    by_cases hi : i=0
    · subst i
      rw [if_pos rfl,coeff_zero_eq_eval_zero,pow_zero,one_mul]
      obtain ⟨x,hx⟩ := h0
      rw [hx,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      apply dvd_mul_of_dvd_left
      rw [← hπ,← pow_mul,Nat.mul_succ]
      exact pow_dvd_pow _ (by omega)
    · rw [if_neg (by omega),sub_zero]
      obtain ⟨l,⟨x,hx⟩,hl⟩ := hs i (by omega)
      rw [hx,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← hπ,← pow_mul,← pow_mul,← mul_assoc,← pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow π hl) _
  obtain ⟨H,hH⟩ := h
  rw [map_sub,map_mul,map_pow,map_ofNat,stretchC,pow_add,pow_mul,hπ,map_mul,map_pow,map_ofNat,map_pow] at hH
  exact ⟨H,by linear_combination hH⟩

lemma weightSmall (p i : ℕ) (a : ℤ) (hi : i ≤ p+2)
    (h : (3:ℤ)^(p+2) ∣ 3^i*a) : (3:ℤ)^(p+2-i) ∣ a := by
  apply (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^i ≠ 0)).mp
  rw [← pow_add,Nat.add_sub_of_le hi]
  exact h

lemma lowWeight (p : ℕ) (s H : ℤ[X]) (c : ℤ)
    (ht : stretch (3:ℤ) s=3^p*(C c+3*H)) (hg : 3 ∣ H-(C c+X*C c)) :
    3^p ∣ s.coeff 1 ∧ ∀ i : ℕ, 2 ≤ i → 3^(p+2-i) ∣ s.coeff i := by
  have hl (i : ℕ) (hi : 1 ≤ i) : 3^i*s.coeff i=3^(p+1)*H.coeff i := by
    have h := congrArg (fun u : ℤ[X] => u.coeff i) ht
    rw [stretchedCoeff,Int.cast_id,← map_ofNat C 3,← map_pow,coeff_C_mul,coeff_add,coeff_C,
      if_neg (by omega),zero_add,coeff_C_mul,← mul_assoc,← pow_succ] at h
    exact h
  constructor
  · have h := hl 1 le_rfl
    rw [pow_one,pow_succ',mul_assoc] at h
    exact ⟨_,mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) h⟩
  · intro i hi
    by_cases ht : i ≤ p+2
    · apply weightSmall _ _ _ ht
      rw [hl i (by omega),pow_succ (3:ℤ) (p+1)]
      apply mul_dvd_mul_left
      have h := (dvd3coeff _).mp hg i
      rw [coeff_sub,coeff_add,mul_comm X,coeff_C_mul,coeff_C,coeff_X,
        if_neg (by omega),if_neg (by omega),mul_zero,add_zero,sub_zero] at h
      exact h
    · simp [Nat.sub_eq_zero_of_le (by omega : p+2 ≤ i)]

lemma packageResidue {R : Type} [CommRing R] (x s d a b w : R) (n m : ℕ)
    (h : (3^m*s+w)*a^2+(3^m*s-w)*b^2 =
      3^(2*n+1)*(32*(3*x+4)*(3^m*d)^3-(3^m*s+w)^3-(3^m*s-w)^3)) :
    3*(3^(n+1+m)*s*((a+b)^2+(a-b)^2+(2*3^(n+1)*w)^2)+(a+b)*(a-b)*(2*3^(n+1)*w))=
      (3^(n+1+m))^3*(64*(3*x+4)*d^3-4*s^3) := by
  rw [pow_add (3:R) (n+1) m,pow_succ (3:R) n]
  rw [pow_succ (3:R) (2*n),mul_comm 2 n,pow_mul] at h
  linear_combination 18*3^n*h

lemma residueInt (n m : ℕ) (z d x a b w : ℤ[X]) (hz : (rho z).eval 0 ≠ 0)
    (hw : (3:ℤ)^(m+1) ∣ w.eval 0) (ha : (3:ℤ)^(n+1+m+1) ∣ a.eval 0)
    (hb : (3:ℤ)^(n+1+m+1) ∣ b.eval 0)
    (he : (3^m*z+w)*a^2+(3^m*z-w)*b^2 =
      3^(2*n+1)*(32*(3*x+4)*(3^m*d)^3-(3^m*z+w)^3-(3^m*z-w)^3)) :
    rho (64*(3*x+4)*d^3-4*z^3)=0 := by
  have eq := packageResidue x z d a b w n m he
  have ds : (3:ℤ)^(n+1+m+1) ∣ (2*3^(n+1)*w).eval 0 := by
    rw [eval_mul,eval_mul,eval_ofNat,eval_pow,eval_ofNat,add_assoc (n+1),pow_add (3:ℤ) (n+1)]
    exact mul_dvd_mul (dvd_mul_left _ _) hw
  exact markResidue (3:ℤ) (Int.castRingHom (ZMod 3))
    (fun _ _ => mul_left_cancel₀ (by decide : (3:ℤ)≠0)) (by rw [eq_intCast];decide)
    (fun u => (mod3Dvd u).mpr) (n+1+m) z (64*(3*x+4)*d^3-4*z^3) (a+b) (a-b)
    (2*3^(n+1)*w) hz (by rw [eval_add]; exact dvd_add ha hb)
    (by rw [eval_sub]; exact dvd_sub ha hb) ds (by rw [map_ofNat];exact eq)

lemma rhoCube (z : ℤ[X]) (k : ℕ) (c : ℤ) (x : ℤ[X]) (hzn : rho z ≠ 0)
    (h : rho (64*(3*x+4)*(z^k*(c:ℤ[X]))^3-4*(z^(k+1))^3)=0) :
    3 ∣ z-C c := by
  rw [pow_succ z k,show (c:ℤ[X])=C c by simp] at h
  simp only [map_sub,map_add,map_mul,map_pow,rhoC,map_ofNat,charThree,zero_mul,zero_add,
    remFour,rem64,one_mul] at h
  apply (red_zero _).mp
  change rho _ = 0
  rw [map_sub,rhoC]
  by_contra hn
  apply mul_ne_zero (pow_ne_zero 3 (pow_ne_zero k hzn)) (pow_ne_zero 3 hn)
  linear_combination -h + ((rho z)^k)^3*(-(rho z)^2*C (c:ZMod 3)+rho z*C (c:ZMod 3)^2)*charThree

-- The first descent forces s(3X) divided by 3^p to have constant residue.
lemma constantAtThree (p k n : ℕ) (c : ℤ) (s w a b z : ℤ[X])
    (hc : ¬ (3:ℤ) ∣ c)
    (h0 : (3:ℤ)^(p+1) ∣ s.eval 0-3^p*c)
    (hs : stretch (3:ℤ) s=3^p*z)
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (ha : (3:ℤ)^(n+1+p*(k+1)+1) ∣ a.eval 0) (hb : (3:ℤ)^(n+1+p*(k+1)+1) ∣ b.eval 0)
    (he : (s^(k+1)+w)*a^2+(s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3-(s^(k+1)+w)^3-(s^(k+1)-w)^3)) : 3 ∣ z-C c := by
  have h1 : stretch (3:ℤ) (s^(k+1))=3^(p*(k+1))*z^(k+1) := by
    rw [map_pow,hs,mul_pow,← pow_mul]
  have h2 : stretch (3:ℤ) (s^k*(3^p*C c))=3^(p*(k+1))*(z^k*(c:ℤ[X])) := by
    rw [map_mul,map_pow,hs,mul_pow,← pow_mul,map_mul,map_pow,map_ofNat,stretchC,
      Nat.mul_succ,pow_add]
    ring
  have e' := congrArg (stretch (3:ℤ)) he
  rw [map_add,map_mul,map_mul,map_pow (stretch (3:ℤ)) a,map_pow (stretch (3:ℤ)) b,map_add,map_sub,h1,
    map_mul,map_pow (stretch (3:ℤ)) 3,map_ofNat,map_sub,map_sub,map_mul,map_pow,h2,
    map_pow,map_pow,map_add,map_sub,h1,map_mul,map_ofNat,map_add,map_mul,
    map_ofNat,stretchX,map_ofNat] at e'
  have h0z : z.eval 0 = c + 3*((z.eval 0-c)/3) := by
    obtain ⟨r,hr⟩ := h0
    have ho := congrArg (eval 0) hs
    rw [stretchedAt,mul_zero,eval_mul,eval_pow,eval_ofNat] at ho
    rw [ho,pow_succ] at hr
    have t : z.eval 0=c+3*r := by
      apply mul_left_cancel₀ (show (3:ℤ)^p ≠ 0 by positivity)
      linear_combination hr
    omega
  have hz : (rho z).eval 0 = (c:ZMod 3) := by
    change (z.map (Int.castRingHom (ZMod 3))).eval 0=_
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,h0z,eq_intCast,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (3:ZMod 3)=0 by decide,zero_mul,add_zero]
  have hne := mt (mod3Dvd c).mpr hc
  have hzn : rho z ≠ 0 := fun h => hne (by rw [← hz,h,eval_zero])
  have dv (u : ℤ[X]) (d : ℕ) (h : (3:ℤ)^d ∣ u.eval 0) : (3:ℤ)^d ∣ (stretch (3:ℤ) u).eval 0 := by
    rwa [stretchedAt,mul_zero]
  apply rhoCube z k c (C 3*X) hzn
  apply residueInt n (p*(k+1)) (z^(k+1)) (z^k*(c:ℤ[X])) (C 3*X)
    (stretch (3:ℤ) a) (stretch (3:ℤ) b) (stretch (3:ℤ) w)
  · rw [map_pow,eval_pow,hz]; exact pow_ne_zero _ hne
  · exact dv w _ hw
  · exact dv a _ ha
  · exact dv b _ hb
  · simpa only [map_ofNat] using e'

-- The fifth-root substitution detects precisely the missing factor of 3 at index four.
lemma fourthWeight (p : ℕ) (s : ℤ[X]) (c : ℤ) (H : Ext5[X])
    (hl : 3^(p+2-4) ∣ s.coeff 4)
    (he : stretch (rt5^3) s=3^p*((c:Ext5[X])+C rt5^2*H)) (hz : phi red5 H=0) :
    3^(p-1) ∣ s.coeff 4 := by
  by_cases hp : 2 ≤ p
  · obtain ⟨t,ht⟩ := hl
    have hc := congrArg (fun u : Ext5[X] => u.coeff 4) he
    rw [stretchedCoeff,ht,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      ← map_ofNat (C : Ext5 →+* Ext5[X]) 3,← map_pow,coeff_C_mul,coeff_add,
      show (c:Ext5[X])=C (c:Ext5) by simp,coeff_C,if_neg (by decide),
      zero_add,← map_pow,coeff_C_mul,← rtFifth,← mul_assoc,← mul_assoc,← pow_mul,← pow_mul,
      ← pow_mul,← pow_add,← pow_add,show 3*4+5*(p+2-4)=5*p+2 by omega] at hc
    have h := regPow rt5 (fun _ _ => rtCancel) _ hc
    have hd : red5 (H.coeff 4) = 0 := by
      change H.map red5=0 at hz
      rw [← coeff_map,hz,coeff_zero]
    rw [← h,map_intCast] at hd
    rw [ht,show p-1=p+2-4+1 by omega,pow_succ]
    exact mul_dvd_mul_left _ ((mod3Dvd _).mpr hd)
  · simp [Nat.sub_eq_zero_of_le (by omega : p ≤ 1)]

private abbrev R2 := QuadraticAlgebra ℤ 3 0
private noncomputable def rt : R2 := QuadraticAlgebra.omega

private noncomputable def redRt : R2 →+* ZMod 3 where
  toFun x := (x.re:ZMod 3)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp
  map_mul' := by
    intro x y
    rw [re_mul]
    push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_mul,add_zero]

lemma rtSq : rt^2=3 := by
  apply QuadraticAlgebra.ext <;> simp [sq,rt,QuadraticAlgebra.omega]

lemma rtRegular (x y : R2) (h : rt*x=rt*y) : x=y := by
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [rt,QuadraticAlgebra.omega] at hr hi
  apply QuadraticAlgebra.ext hi
  omega

lemma redRtZero : redRt rt=0 := by
  change ((0:ℤ):ZMod 3)=0
  simp

lemma redRtDvd (x : R2) (h : redRt x=0) : rt ∣ x := by
  obtain ⟨a,ha⟩ := (mod3Dvd x.re).mpr h
  refine ⟨⟨x.im,a⟩,?_⟩
  apply QuadraticAlgebra.ext <;> simp [rt,QuadraticAlgebra.omega,ha]

lemma noLinear (c : ZMod 3) (u : Res) (hc : c ≠ 0)
    (h : C c^2*u+u^3=X*C c^3) : False := by
  have hn : C c ≠ 0 := C_ne_zero.mpr hc
  have hr : (X*C c^3).natDegree=1 := by rw [natDegree_X_mul (pow_ne_zero _ hn),natDegree_pow,natDegree_C]
  by_cases hu : u=0
  · rw [← h,hu] at hr; simp at hr
  have h1 : (C c^2*u).natDegree = u.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ hn) hu,natDegree_pow,natDegree_C]
    simp
  have h2 := natDegree_pow u 3
  rw [← h] at hr
  by_cases d : u.natDegree = 0
  · have hd := natDegree_add_le (C c^2*u) (u^3)
    omega
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)] at hr
    omega

-- At the quadratic scale the equation for u is incompatible with its degree.
lemma noRamification (p k n : ℕ) (c : ℤ) (s w a b : ℤ[X]) (H : R2[X])
    (hc : ¬ (3:ℤ) ∣ c)
    (hs : stretch rt s=3^p*((c:R2[X])+C rt*H))
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (ha : (3:ℤ)^(n+1+p*(k+1)+1) ∣ a.eval 0) (hb : (3:ℤ)^(n+1+p*(k+1)+1) ∣ b.eval 0)
    (he : (s^(k+1)+w)*a^2+(s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3-(s^(k+1)+w)^3-(s^(k+1)-w)^3)) : False := by
  have h := forceSlope rt redRt rtRegular redRtZero redRtDvd 2 rt 1 rtSq
    (by rw [← sq,rtSq]) (by rw [mul_one,rtSq]) p k n c s w a b H hc hs hw ha hb he
  rw [redRtZero,map_zero,zero_mul,zero_add,map_one,map_one,one_mul] at h
  apply noLinear _ (phi redRt H) (mt (mod3Dvd c).mpr hc)
  linear_combination -h

lemma ordinarySlope (p k n : ℕ) (c : ℤ) (s w a b H : ℤ[X])
    (hc : ¬ (3:ℤ) ∣ c)
    (hs : stretch (3:ℤ) s=3^p*(C c+3*H))
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (ha : (3:ℤ)^(n+1+p*(k+1)+1) ∣ a.eval 0) (hb : (3:ℤ)^(n+1+p*(k+1)+1) ∣ b.eval 0)
    (he : (s^(k+1)+w)*a^2+(s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3-(s^(k+1)+w)^3-(s^(k+1)-w)^3)) : 3 ∣ H - (C c+X*C c) := by
  have hs' : stretch (3:ℤ) s=3^p*((c:ℤ[X])+C 3*H) := by
    rw [hs,map_ofNat]
    simp
  have h := forceSlope 3 (Int.castRingHom (ZMod 3)) (fun x y h => mul_left_cancel₀
    (by decide : (3:ℤ) ≠ 0) h) (by rw [eq_intCast]; decide) (fun x => (mod3Dvd x).mpr)
    1 1 3 (by norm_num) (by norm_num) (by norm_num) p k n c s w a b H hc hs' hw ha hb he
  rw [map_one,map_one,one_mul,map_ofNat,show (3:ZMod 3)=0 by decide,map_zero,zero_mul,sub_zero] at h
  have hn := C_ne_zero.mpr (mt (mod3Dvd c).mpr hc)
  apply (red_zero _).mp
  change rho _ = 0
  rw [map_sub,map_add,map_mul,rhoC,rhoX]
  change C (c:ZMod 3)^3+X*C (c:ZMod 3)^3-C (c:ZMod 3)^2*rho H=0 at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination -h

-- The three substitutions give the degree window and the strict divisibility failure for all p.
lemma obstruction (p k n : ℕ) (c : ℤ) (s w a b : ℤ[X]) (hc : ¬ (3:ℤ) ∣ c)
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c))
    (hw : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0)
    (ha : (3:ℤ)^(n+1+p*(k+1)+1) ∣ a.eval 0) (hb : (3:ℤ)^(n+1+p*(k+1)+1) ∣ b.eval 0)
    (he : (s^(k+1)+w)*a^2+(s^(k+1)-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*(s^k*(3^p*C c))^3-(s^(k+1)+w)^3-(s^(k+1)-w)^3)) :
    ∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i := by
  by_contra! hbad
  have hh (i : ℕ) (hi : 5 ≤ i) : (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i := by
    by_cases h : i ≤ 2*p
    · exact hbad i hi h
    · simp [Nat.sub_eq_zero_of_le (by omega : p+1 ≤ (i+1)/2)]
  have h0 : (3:ℤ)^(p+1) ∣ s.eval 0-3^p*c := by simpa using getSample p s c hs 0
  obtain ⟨z,hz⟩ := tauIntegral p s c hs hh
  obtain ⟨H,hH⟩ := constantAtThree p k n c s w a b z hc h0 hz hw ha hb he
  have ht : stretch (3:ℤ) s=3^p*(C c+3*H) := by rw [hz,show z=C c+3*H by linear_combination hH]
  obtain ⟨h1,hl⟩ := lowWeight p s H c ht (ordinarySlope p k n c s w a b H hc ht hw ha hb he)
  have five (i : ℕ) (hi : 0 < i) : ∃ l : ℕ, (3:ℤ)^l ∣ s.coeff i ∧ 5*p+2 ≤ 3*i+5*l := by
    by_cases h : i=1
    · subst i; exact ⟨p,h1,by omega⟩
    by_cases h' : i ≤ 4
    · exact ⟨_,hl i (by omega),by omega⟩
    · exact ⟨_,hh i (by omega),by omega⟩
  obtain ⟨F,hF⟩ := weightedLift rt5 5 3 2 p s c rtFifth (by decide) h0 five
  have h4 := fourthWeight p s c F (hl 4 (by decide)) hF (fifthSlope p k n c s w a b F hc hF hw ha hb he)
  have two (i : ℕ) (hi : 0 < i) : ∃ l : ℕ, (3:ℤ)^l ∣ s.coeff i ∧ 2*p+1 ≤ 1*i+2*l := by
    by_cases h : i=1
    · subst i; exact ⟨p,h1,by omega⟩
    by_cases h' : i ≤ 3
    · exact ⟨_,hl i (by omega),by omega⟩
    by_cases h4' : i=4
    · subst i; exact ⟨_,h4,by omega⟩
    · exact ⟨_,hh i (by omega),by omega⟩
  obtain ⟨G,hG⟩ := weightedLift rt 2 1 1 p s c rtSq (by decide) h0 two
  rw [pow_one,pow_one] at hG
  exact noRamification p k n c s w a b G hc hG hw ha hb he

-- The grid also forces an extra factor of three in w at all multiples of three.
lemma intScalar (s w x y d j : ℤ) (hd : ¬ (3:ℤ) ∣ d) (hs : 3 ∣ s-d)
    (h : 3*((s+w)*x^2+(s-w)*y^2)+(s+w)^3+(s-w)^3 = 32*(9*j+4)*d^3) :
    3 ∣ w ∧ 3 ∣ x ∧ 3 ∣ y ∧ 9 ∣ s-(4+3*j)*d := by
  have hm : ∀ a u v t : ZMod 3, a ≠ 0 →
      (a+u)*v^2+(a-u)*t^2+2*a*u^2 = 0 → u=0 ∧ v=0 ∧ t=0 := by decide
  obtain ⟨i,hi⟩ := hs
  have h0 : ¬ 3 ∣ s := by omega
  have hh : (3:ℤ) ∣ (s+w)*x^2+(s-w)*y^2+2*s*w^2 := by
    refine ⟨(32*j+14)*d^3-2*i*d^2-6*i^2*d-6*i^3,?_⟩
    apply mul_left_cancel₀ (by norm_num : (3:ℤ) ≠ 0)
    rw [show s=d+3*i by omega] at h ⊢
    linear_combination h
  have h3 : 3 ∣ w ∧ 3 ∣ x ∧ 3 ∣ y := by
    simp only [mod3Dvd] at h0 hh ⊢
    push_cast at hh
    exact hm _ _ _ _ h0 hh
  refine ⟨h3.1,h3.2.1,h3.2.2,?_⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨f,hf⟩⟩ := h3
  have hd2 : ¬ 3 ∣ 2*d^2 := fun e =>
    hd (Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd e).resolve_left (by decide)))
  have hq : 3 ∣ 2*d^2*(i-(1+j)*d) := by
    rw [ha,hb,hf,show s=d+3*i by omega] at h
    refine ⟨(10*j+4)*d^3-2*i^2*d-2*i^3-2*(d+3*i)*a^2-
      ((d+3*i+3*a)*b^2+(d+3*i-3*a)*f^2),?_⟩
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    linear_combination h
  obtain ⟨q,hq⟩ := (Int.prime_three.dvd_or_dvd hq).resolve_left hd2
  exact ⟨q, by linear_combination hi+3*hq⟩

lemma fromSample (m n : ℕ) (z w a b d : ℤ[X]) (c j : ℤ)
    (hc : ¬ (3:ℤ) ∣ c)
    (hz : 3^(m+1) ∣ z.eval (3*j)-3^m*c)
    (hd : 3^(m+1) ∣ d.eval (3*j)-3^m*c)
    (hw : 3^m ∣ w.eval (3*j))
    (ha : 3^(n+1+m) ∣ a.eval (3*j)) (hb : 3^(n+1+m) ∣ b.eval (3*j))
    (he : (z+w)*a^2+(z-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*d^3-(z+w)^3-(z-w)^3)) :
    3^(m+1) ∣ w.eval (3*j) ∧ 3^(n+1+m+1) ∣ a.eval (3*j) ∧
    3^(n+1+m+1) ∣ b.eval (3*j) ∧
    3^(m+2) ∣ z.eval (3*j)-(4+3*j)*d.eval (3*j) := by
  obtain ⟨p,hp⟩ := hz
  obtain ⟨q,hq⟩ := hd
  obtain ⟨u,hu⟩ := hw
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  rw [pow_succ] at hp hq
  have h1 : z.eval (3*j) = 3^m*(c+3*p) := by linear_combination hp
  have h2 : d.eval (3*j) = 3^m*(c+3*q) := by linear_combination hq
  have h := congrArg (eval (3*j)) he
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat,h1,h2,hu,hx,hy] at h
  have hi := intScalar (c+3*p) u x y (c+3*q) j (by omega) (by omega)
  have hh : 3*((c+3*p+u)*x^2+(c+3*p-u)*y^2)+(c+3*p+u)^3+(c+3*p-u)^3 =
      32*(9*j+4)*(c+3*q)^3 := by
    apply mul_left_cancel₀ (by positivity : (3:ℤ)^(2*n+1)*(3^m)^3 ≠ 0)
    rw [pow_add (3:ℤ) (n+1) m,pow_succ,pow_succ (3:ℤ) (2*n),mul_comm 2 n,pow_mul] at h
    rw [pow_succ (3:ℤ) (2*n),mul_comm 2 n,pow_mul]
    linear_combination h
  obtain ⟨h1',h2',h3',h4'⟩ := hi hh
  refine ⟨?_,?_,?_,?_⟩
  · rw [hu,pow_succ];exact mul_dvd_mul_left _ h1'
  · rw [hx,pow_succ];exact mul_dvd_mul_left _ h2'
  · rw [hy,pow_succ];exact mul_dvd_mul_left _ h3'
  · rw [h1,h2,mul_left_comm (4+3*j),← mul_sub,pow_add]
    exact mul_dvd_mul_left _ h4'

lemma scaledAt (n j : ℕ) (u : ℤ[X]) (hu : (∀ j : ℕ, ∃ v : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n) * (v:ℚ))) :
    3^n ∣ u.eval (3*(j:ℤ)) := by
  obtain ⟨v,hv⟩ := hu (9*j)
  exact ⟨v,evalAt _ _ _ _ hv⟩

lemma sampleLift (p k j : ℕ) (c : ℤ) (s : ℤ[X]) (hc : ¬ (3:ℤ) ∣ c)
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c))
    (h : 3^(p*(k+1)+2) ∣ (s^(k+1)).eval (3*(j:ℤ))-
       (4+3*(j:ℤ))*(s^k*(3^p*C c)).eval (3*(j:ℤ))) :
    3^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c) := by
  obtain ⟨i,hi⟩ := getSample p s c hs j
  let v := c+3*i
  have hv : s.eval (3*(j:ℤ))=3^p*v := by
    rw [pow_succ] at hi
    dsimp [v]
    linear_combination hi
  have hn : ¬ (3:ℤ) ∣ v^k := fun e => (show ¬ 3 ∣ v by dsimp [v];omega)
    (Int.prime_three.dvd_of_dvd_pow e)
  rw [eval_pow,eval_mul,eval_pow,eval_mul,eval_pow,eval_C,eval_ofNat,hv,pow_succ (3^p*v) k,
    mul_pow,← pow_mul,pow_add] at h
  have hg : 3^2 ∣ v^k*(v-(4+3*(j:ℤ))*c) := by
    apply (mul_dvd_mul_iff_left (show (3:ℤ)^(p*(k+1)) ≠ 0 by positivity)).mp
    rw [Nat.mul_succ,pow_add (3:ℤ) (p*k)] at h ⊢
    obtain ⟨t,ht⟩ := h
    exact ⟨t,by linear_combination ht⟩
  obtain ⟨t,ht⟩ := (Int.prime_three.dvd_or_dvd
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hg)).resolve_left hn
  rw [ht,mul_left_comm,pow_succ' (3:ℤ) 1,pow_one] at hg
  have ht' := (Int.prime_three.dvd_or_dvd
    ((mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp hg)).resolve_left hn
  rw [hv,← mul_sub,ht,pow_add,pow_succ (3:ℤ) 1,pow_one]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ ht')

-- Undo the even extraction in the assigned statement and put both squares at the same grid scale.
lemma restoreB (r l m : ℕ) (b : ℤ[X])
    (hb : ¬ 3 ∣ b)
    (gb : (∀ j : ℕ, ∃ v : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(l+1+m) * (v:ℚ)))
    (h0 : (3:ℤ)^(l+1+m+1) ∣ b.eval 0) :
    ¬ 3^(r+l+1) ∣ 3^r*b ∧
    (∀ j : ℕ, ∃ v : ℤ, (3^r*b).eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(r+l+1+m) * (v:ℚ)) ∧
    (3:ℤ)^(r+l+1+m+1) ∣ (3^r*b).eval 0 := by
  refine ⟨?_,?_,?_⟩
  · intro h
    apply hb
    rw [add_assoc,pow_add] at h
    exact dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero l))
      ((mul_dvd_mul_iff_left (show (3:ℤ[X])^r≠0 by exact pow_ne_zero _ threePrime.ne_zero)).mp h)
  · intro j
    obtain ⟨v,hv⟩ := gb j
    refine ⟨v,?_⟩
    rw [eval₂_mul,eval₂_pow,eval₂_ofNat,hv,add_assoc r l,add_assoc r,pow_add (3:ℚ) r,mul_assoc]
  · rw [eval_mul,eval_pow,eval_ofNat,add_assoc r l,add_assoc r,add_assoc r,pow_add]
    exact mul_dvd_mul_left _ h0

lemma restoreEquation (r l : ℕ) (z f D a b : ℤ[X]) (w : ℤ[X]) (hw : w=3^(2*r)*f-z)
    (h : f*a^2+(z-w)*b^2=3^(2*l+1)*(32*(3*X+4)*D^3-(3^(2*r)*f)^3-(z-w)^3)) :
    (z+w)*a^2+(z-w)*(3^r*b)^2=3^(2*(r+l)+1)*(32*(3*X+4)*D^3-(z+w)^3-(z-w)^3) := by
  rw [show z+w=3^(2*r)*f by linear_combination hw,
    show 2*(r+l)+1=2*r+(2*l+1) by omega,pow_add,mul_pow,← pow_mul,mul_comm r 2]
  linear_combination 3^(2*r)*h

lemma useShape (z w D a b : ℤ[X]) (n : ℕ)
    (he : (z+w)*a^2+(z-w)*b^2 =
      3^(2*n+1)*(32*(3*X+4)*D^3-(z+w)^3-(z-w)^3)) :
    z*(a^2+b^2+2*3^(2*n+2)*w^2)+w*(a^2-b^2) =
      2*3^(2*n+1)*(16*(3*X+4)*D^3-z^3) := by
  rw [pow_succ (3:ℤ[X]) (2*n+1)]
  linear_combination he

theorem main : H1 → H2 → OMA.R_mo_446494_R3_H2_R1_H2_R1.H1 := by
  intro hC hP p k r l c s f a b m z w g t _hp _hr hc ps _pf pg pa pb _hs0 hk hs hw ha hb he
  obtain ⟨pn,gb,hb0⟩ := restoreB r l m b pb hb.1 hb.2
  have h := restoreEquation r l z f (s^k*(3^p*C c)) a b w rfl he
  have hi := obstruction p k (r+l) c s w a (3^r*b) hc hs hw.2 ha.2 hb0 h
  have hp : 3 ≤ p := by obtain ⟨i,h1,h2,_⟩ := hi; omega
  have dataAt (j : ℕ) : (3:ℤ)^(m+1) ∣ w.eval (3*(j:ℤ)) ∧
      (3:ℤ)^(r+l+1+m+1) ∣ a.eval (3*(j:ℤ)) ∧ (3:ℤ)^(r+l+1+m+1) ∣ (3^r*b).eval (3*(j:ℤ)) ∧
      (3:ℤ)^(m+2) ∣ z.eval (3*(j:ℤ))-(4+3*(j:ℤ))*(s^k*(3^p*C c)).eval (3*(j:ℤ)) := by
    obtain ⟨hz,hd⟩ := sampleMain p k j s c hs
    exact fromSample m (r+l) z w a (3^r*b) (s^k*(3^p*C c)) (c^(k+1)) j
      (fun h' => hc (Int.prime_three.dvd_of_dvd_pow h')) hz hd
      (scaledAt m j w hw.1) (scaledAt _ j a ha.1) (scaledAt _ j _ gb) h
  have hs' := fun j => sampleLift p k j c s hc hs (dataAt j).2.2.2
  have hw' := fun j => (dataAt j).1
  have ha' := fun j => (dataAt j).2.1
  have hb' := fun j => (dataAt j).2.2.1
  have eq := useShape _ _ _ _ _ _ h
  by_cases h0 : k=0
  · subst k
    simp only [m,z,g,Nat.zero_add,mul_one,pow_one,pow_zero,one_mul] at pg hw ha gb hw' ha' hb' eq
    exact hC p (r+l) c s w a (3^r*b) hp hc ps pg pa pn hi hs hs' hw.1 hw' ha.1 gb ha' hb' eq
  · exact hP p k (r+l) c s w a (3^r*b) (by omega) hk hp hc ps pg pa pn hi hs hs'
      hw.1 hw' ha.1 gb ha' hb' eq

end OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1
