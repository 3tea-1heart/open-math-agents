import OMAReductions.R_mo_446494_R3_H2_R1_H2_R1
import Mathlib

-- Reduction mo-446494.R3.H2.R1.H2.R1.H2.R1 of step mo-446494.R3.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_446494_R3_H2_R1_H2_R1_H2_R1

/- The coefficient test below uses the first edge for s - 3^p c. At weight 1
for 3 and weight λ for the original variable, choose the least λ ≥ 1/2
for which this difference has weight at least p + 1/2. We show

    λ > 1/2,       m < weight(w) ≤ m + 1/4.

At the lower boundary a reciprocal polynomial identity gives a Markoff
descent. At the upper boundary two squares would have an odd degree
factor of odd multiplicity over F₃. The extremal coefficients of s and f
must therefore occur in a narrow range, with the exact divisibilities
in the two hypotheses. An additional degree argument excludes i = 2
with v odd. The last step distinguishes the constant dyadic power 1
from the positive even powers, whose product has a factor s^(k+1). -/

open Polynomial
namespace OddWeights
private abbrev K := ZMod 3
private abbrev R := (ZMod 3)[X]

/- Face l x d u a records weight at least d for u. Each term
3^j c X^i with jl + ix = d contributes c T^j to a in F₃[T].
In Lean the indeterminate of either polynomial ring is written X. -/
private inductive Face (l x : ℕ) : ℕ → ℤ[X] → R → Prop
  | zero (d : ℕ) : Face l x d 0 0
  | later (d i j : ℕ) (a : ℤ) (h : d < j*l+i*x) :
      Face l x d (monomial i (3^j*a)) 0
  | hit (i j : ℕ) (a : ℤ) :
      Face l x (j*l+i*x) (monomial i (3^j*a)) (monomial j (a:K))
  | add {d : ℕ} {u v : ℤ[X]} {a b : R} :
      Face l x d u a → Face l x d v b → Face l x d (u+v) (a+b)

variable {l x d e : ℕ} {u v : ℤ[X]} {a b : R}

private lemma Face.lower (h : Face l x d u a) (hle : e < d) : Face l x e u 0 := by
  induction h with
  | zero => exact Face.zero _
  | later d i j a h => exact later _ _ _ _ (lt_trans hle h)
  | hit i j a => exact later _ _ _ _ hle
  | add h g ih ig => simpa using (ih hle).add (ig hle)

private lemma Face.neg (h : Face l x d u a) : Face l x d (-u) (-a) := by
  induction h with
  | zero => simp;exact zero _
  | later d i j a h => simpa using later d i j (-a) h
  | hit i j a => simpa using hit (l:=l) (x:=x) i j (-a)
  | add h g ih ig => simpa only [neg_add] using ih.add ig

private lemma Face.sub (h : Face l x d u a) (g : Face l x d v b) :
    Face l x d (u-v) (a-b) := by simpa only [sub_eq_add_neg] using h.add g.neg

private lemma Face.mul (h : Face l x d u a) (g : Face l x e v b) :
    Face l x (d+e) (u*v) (a*b) := by
  induction h with
  | zero => simp;exact zero _
  | add h h' ih ih' => simpa only [add_mul] using ih.add ih'
  | later d i j a ht =>
    rw [zero_mul]
    induction g with
    | zero => rw [mul_zero];exact zero _
    | add g g' ig ig' => simpa only [mul_add,add_zero] using ig.add ig'
    | later e r s b hs =>
      rw [monomial_mul_monomial,mul_mul_mul_comm,← pow_add]
      exact later _ _ _ _ (by rw [add_mul,add_mul];omega)
    | hit r s b =>
      rw [monomial_mul_monomial,mul_mul_mul_comm,← pow_add]
      exact later _ _ _ _ (by rw [add_mul,add_mul];omega)
  | hit i j a =>
    induction g with
    | zero => simp;exact zero _
    | add g g' ig ig' => simpa only [mul_add] using ig.add ig'
    | later e r s b hs =>
      rw [mul_zero,monomial_mul_monomial,mul_mul_mul_comm,← pow_add]
      exact later _ _ _ _ (by rw [add_mul,add_mul];omega)
    | hit r s b =>
      rw [monomial_mul_monomial,monomial_mul_monomial,mul_mul_mul_comm,← pow_add,← Int.cast_mul,
        show j*l+i*x+(s*l+r*x)=(j+s)*l+(i+r)*x by ring]
      exact hit _ _ _

private lemma Face.power (h : Face l x d u a) (n : ℕ) :
    Face l x (n*d) (u^n) (a^n) := by
  induction n with
  | zero => simpa using hit (l:=l) (x:=x) 0 0 1
  | succ n ih => rw [Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h

private lemma baseC (l x : ℕ) (c : ℤ) : Face l x 0 (C c) (C (c:K)) := by
  simpa using Face.hit (l:=l) (x:=x) 0 0 c

private lemma baseThree (l x : ℕ) : Face l x l 3 X := by
  simpa [monomial_one_right_eq_X_pow] using Face.hit (l:=l) (x:=x) 0 1 1

private lemma baseX (l x : ℕ) : Face l x x X 1 := by
  simpa [monomial_one_right_eq_X_pow] using Face.hit (l:=l) (x:=x) 1 0 1

private lemma Face.place (h : Face l x d u a) (j : ℕ) (hj : a.coeff j ≠ 0) :
    ∃ i, j*l+i*x=d := by
  induction h with
  | zero | later => simp at hj
  | hit i r c =>
    by_cases hr : r=j
    · exact ⟨i,by rw [hr]⟩
    · simp [coeff_monomial,hr] at hj
  | @add d u v a b h g ih ig =>
    rw [coeff_add] at hj
    by_cases ha : a.coeff j=0
    · rw [ha,zero_add] at hj;exact ig hj
    · exact ih ha

private lemma Face.atGrade (hl : 0 < l) (hx : 0 < x) (h : Face l x d u a)
    (i j : ℕ) (hd : j*l+i*x=d) :
    ∃ c : ℤ, u.coeff i=3^j*c ∧ a.coeff j=(c:K) := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | later d r s c h =>
    rw [coeff_monomial,coeff_zero]
    by_cases hr : r=i
    · subst r
      have hj : j+1 ≤ s := Nat.lt_of_mul_lt_mul_right (by omega : j*l<s*l)
      obtain ⟨b,hb⟩ := dvd_trans (pow_dvd_pow (3:ℤ) hj) (dvd_mul_right _ c)
      refine ⟨3*b,?_,?_⟩
      · rw [if_pos rfl,hb,pow_succ,mul_assoc]
      · rw [Int.cast_mul,Int.cast_ofNat,show (3:K)=0 by decide,zero_mul]
    · exact ⟨0,by simp [hr]⟩
  | hit r s c =>
    have he : r=i ↔ s=j := by
      constructor
      · intro eq
        rw [eq] at hd
        exact (Nat.eq_of_mul_eq_mul_right hl (by omega : j*l=s*l)).symm
      · intro eq
        rw [eq] at hd
        exact (Nat.eq_of_mul_eq_mul_right hx (by omega : i*x=r*x)).symm
    by_cases hr : r=i
    · exact ⟨c,by simp [hr,he.mp hr]⟩
    · exact ⟨0,by simp [hr,mt he.mpr hr,coeff_monomial]⟩
  | add h g ih ig =>
    obtain ⟨c,hc,hc'⟩ := ih hd
    obtain ⟨b,hb,hb'⟩ := ig hd
    exact ⟨c+b,by rw [coeff_add,hc,hb,mul_add],by rw [coeff_add,hc',hb',Int.cast_add]⟩

private lemma Face.zeroRight (hl : 0 < l) (hx : 0 < x) (h : Face l x d 0 a) : a=0 := by
  ext j
  rw [coeff_zero]
  by_contra h'
  obtain ⟨i,hd⟩ := h.place j h'
  obtain ⟨c,hc,hc'⟩ := h.atGrade hl hx i j hd
  rw [coeff_zero,eq_comm] at hc
  have hc0 := (mul_eq_zero.mp hc).resolve_left (by positivity)
  exact h' (by rw [hc',hc0,Int.cast_zero])

private lemma Face.unique (hl : 0 < l) (hx : 0 < x) (h : Face l x d u a)
    (h' : Face l x d u b) : a=b := by
  have hz := h.sub h'
  rw [sub_self] at hz
  exact sub_eq_zero.mp (hz.zeroRight hl hx)

private def bound (l x d : ℕ) (u : ℤ[X]) : Prop :=
  ∀ i j : ℕ, j*l+i*x < d → (3:ℤ)^(j+1) ∣ u.coeff i

private lemma Face.liftBound (hl : 0 < l) (hx : 0 < x)
    (h : Face l x d u 0) : bound l x (d+1) u := by
  intro i j hlt
  have hf : Face l x (j*l+i*x) u 0 := by
    rcases (show j*l+i*x ≤ d by omega).eq_or_lt with he|he
    · rwa [he]
    · exact h.lower he
  obtain ⟨c,hc,he⟩ := hf.atGrade hl hx i j rfl
  have ht : (3:ℤ) ∣ c := by
    rw [coeff_zero,eq_comm] at he
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp he
  rw [hc,pow_succ]
  exact mul_dvd_mul_left _ ht

private lemma hasFace (hl : 0 < l) (h : bound l x d u) : ∃ a, Face l x d u a := by
  classical
  have mono (i : ℕ) : ∃ a, Face l x d (monomial i (u.coeff i)) a := by
    have hej : ∃ j : ℕ, d ≤ j*l+i*x := ⟨d,by have := Nat.le_mul_of_pos_right d hl;omega⟩
    let j := Nat.find hej
    have hj : d ≤ j*l+i*x := Nat.find_spec hej
    have hd : (3:ℤ)^j ∣ u.coeff i := by
      by_cases hz : j=0
      · simp [hz]
      have ht : (j-1)*l+i*x < d := lt_of_not_ge (Nat.find_min hej (show j-1<j by omega))
      have hh := h i (j-1) ht
      rwa [show j-1+1=j by omega] at hh
    obtain ⟨c,hc⟩ := hd
    rw [hc]
    rcases hj.eq_or_lt with h'|h'
    · exact ⟨_,by rw [h'];exact Face.hit i j c⟩
    · exact ⟨_,Face.later _ _ _ c h'⟩
  have sums (s : Finset ℕ) : ∃ a, Face l x d (∑ i ∈ s, monomial i (u.coeff i)) a := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact ⟨_,Face.zero _⟩
    | @insert i s hi ih =>
      obtain ⟨a,ha⟩ := mono i
      obtain ⟨b,hb⟩ := ih
      rw [Finset.sum_insert hi]
      exact ⟨_,ha.add hb⟩
  rw [u.as_sum_range]
  exact sums _

private lemma Face.bump (hl : 0 < l) (hx : 0 < x) (h : Face l x d u 0) :
    ∃ a, Face l x (d+1) u a := hasFace hl (h.liftBound hl hx)

-- A common factorial denominator makes the first weight with a given bound exact.

private lemma edge (u : ℤ[X]) (p t x₀ d : ℕ) (ht : 0 < t) (hx₀ : 0 < x₀)
    (h0 : (3:ℤ)^(p+1) ∣ u.coeff 0) (hd : d ≤ (p+1)*(4*t)) (hdv : t ∣ d)
    (hall : ∀ i : ℕ, 0 < i → i ≤ u.natDegree → i ∣ t) :
    ∃ (x : ℕ) (H : R), x₀ ≤ x ∧ bound (4*t) x d u ∧
      Face (4*t) x d u H ∧ (x=x₀ ∨ H ≠ 0) := by
  classical
  have at0 (j : ℕ) (hj : j*(4*t) < d) : (3:ℤ)^(j+1) ∣ u.coeff 0 := by
    have hle : j ≤ p := by
      by_contra! h
      have hi := Nat.mul_le_mul_right (4*t) h
      exact (not_lt_of_ge (hd.trans hi)) hj
    exact dvd_trans (pow_dvd_pow _ (by omega)) h0
  have hx : ∃ x, x₀ ≤ x ∧ bound (4*t) x d u := by
    refine ⟨d+x₀,by omega,?_⟩
    intro i j hj
    by_cases hi : i=0
    · rw [hi,zero_mul,add_zero] at hj
      rw [hi]
      exact at0 j hj
    have := Nat.le_mul_of_pos_left (d+x₀) (by omega : 0 < i)
    omega
  let x := Nat.find hx
  obtain ⟨hx1,hx2⟩ : x₀ ≤ x ∧ bound (4*t) x d u := Nat.find_spec hx
  obtain ⟨H,hH⟩ := hasFace (show 0 < 4*t by omega) hx2
  refine ⟨x,H,hx1,hx2,hH,or_iff_not_imp_left.mpr ?_⟩
  rintro hne rfl
  have hmore := hH.liftBound (by omega) (by omega)
  have hbad : ¬ (x₀ ≤ x-1 ∧ bound (4*t) (x-1) d u) :=
    Nat.find_min hx (show x-1<x by omega)
  apply hbad
  refine ⟨by omega,?_⟩
  intro i j hv
  by_cases hi : i=0
  · rw [hi,zero_mul,add_zero] at hv
    rw [hi]
    exact at0 j hv
  by_cases hu : u.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hu];exact dvd_zero _
  have hid := hall i (by omega) (by omega)
  have hdd : i ∣ d := dvd_trans hid hdv
  have he : i ∣ j*(4*t)+i*x :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hid _) _) (dvd_mul_right _ _)
  apply hmore
  by_contra! h
  rw [Nat.mul_sub,mul_one] at hv
  have := Nat.le_of_dvd (by omega : 0 < (j*(4*t)+i*x)-d) (Nat.dvd_sub he hdd)
  omega

private lemma capDegree {t p : ℕ} (ht : 0 < t)
    (h : Face (4*t) x (p*(4*t)+2*t) u a) : a.natDegree ≤ p := by
  by_cases ha : a=0
  · simp [ha]
  obtain ⟨i,hi⟩ := h.place a.natDegree (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ha)
  by_contra! h'
  have hh := Nat.mul_le_mul_right (4*t) h'
  rw [Nat.succ_mul] at hh
  omega

-- Descent on the degree of an odd degree divisor of a square plus one.

private lemma normZero (a b : R) (h : a^2+b^2=0) : a=0 ∧ b=0 := by
  have vanish (i : ℕ) (ha : a.natDegree ≤ i) (hb : b.natDegree ≤ i) :
      a.coeff i = 0 ∧ b.coeff i = 0 := by
    have top (u : R) (hu : u.natDegree ≤ i) : (u^2).coeff (2*i) = (u.coeff i)^2 := by
      rcases hu.eq_or_lt with hu|hu
      · subst i
        rw [two_mul,sq,coeff_mul_degree_add_degree,coeff_natDegree,sq]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow];omega),
          coeff_eq_zero_of_natDegree_lt hu,zero_pow (by decide : 2 ≠ 0)]
    have he := congrArg (fun v : R => v.coeff (2*i)) h
    rw [coeff_add,top a ha,top b hb,coeff_zero] at he
    exact (by decide : ∀ x y : ZMod 3, x^2+y^2=0 → x=0 ∧ y=0) _ _ he
  rcases le_total a.natDegree b.natDegree with h'|h'
  · have hb := (vanish _ h' le_rfl).2
    rw [coeff_natDegree,leadingCoeff_eq_zero] at hb
    rw [hb,zero_pow (by decide : 2 ≠ 0),add_zero] at h
    exact ⟨eq_zero_of_pow_eq_zero h,hb⟩
  · have ha := (vanish _ le_rfl h').1
    rw [coeff_natDegree,leadingCoeff_eq_zero] at ha
    rw [ha,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact ⟨ha,eq_zero_of_pow_eq_zero h⟩

private lemma oddNorm (d u : R) (hd : Odd d.natDegree) (h : d ∣ u^2+1) : False := by
  classical
  let P (n : ℕ) := ∃ d u : R, d.natDegree=n ∧ Odd n ∧ d ∣ u^2+1
  have hp : ∃ n, P n := ⟨_,d,u,rfl,hd,h⟩
  obtain ⟨f,a,hf,⟨j,hj⟩,ha⟩ := Nat.find_spec hp
  have hf' : f.natDegree ≠ 0 := by omega
  let r := a % f
  have hr : r.natDegree < f.natDegree := natDegree_mod_lt _ hf'
  have hdv : f ∣ r^2+1 := by
    obtain ⟨c,hc⟩ := ha
    have he : r+f*(a/f)=a := EuclideanDomain.mod_add_div _ _
    refine ⟨c-(a/f)*(a+r),?_⟩
    linear_combination hc+(a+r)*he
  have hn : r^2+1 ≠ 0 := fun hh => one_ne_zero (normZero r 1 (by simpa using hh)).2
  have he : (r^2+1).natDegree=2*r.natDegree := by
    by_cases hz : r.natDegree=0
    · have := natDegree_add_le (r^2) 1
      rw [natDegree_pow,natDegree_one] at this;omega
    · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow,natDegree_one];omega),
        natDegree_pow]
  obtain ⟨b,hb⟩ := hdv
  rw [hb] at he hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  exact Nat.find_min hp (show b.natDegree < Nat.find hp by omega)
    ⟨b,r,rfl,⟨b.natDegree/2,by omega⟩,⟨f,by rw [hb,mul_comm]⟩⟩

private lemma oddBlock (d r u v : R) (hd : Odd d.natDegree)
    (hc : IsCoprime d r) (he : u^2+v^2=r*d) : False := by
  have hd' : d ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hd
    exact (by decide : ¬Odd 0) hd
  obtain ⟨a,b,ha,hb,hg⟩ := extract_gcd u v
  let g := gcd u v
  have h : g^2*(a^2+b^2)=r*d := by
    change u=g*a at ha
    change v=g*b at hb
    rw [ha,hb] at he
    linear_combination he
  have hgg : g^2 ∣ r*d := ⟨_,h.symm⟩
  have hgd : g ∣ r*d := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hgg
  obtain ⟨i,j,hi,hj,hij⟩ := DecompositionMonoid.primal _ hgd
  have hjs : j^2 ∣ d := by
    apply ((hc.of_isCoprime_of_dvd_left hj).pow_left (m:=2)).dvd_of_dvd_mul_left
    rw [hij,mul_pow] at hgg
    exact dvd_trans (dvd_mul_left _ _) hgg
  obtain ⟨q,hq⟩ := hjs
  have hj' : j ≠ 0 := by intro ej;rw [ej,zero_pow (by decide : 2 ≠ 0),zero_mul] at hq;exact hd' hq
  have hq' : q ≠ 0 := by intro eq;rw [eq,mul_zero] at hq;exact hd' hq
  have ho : Odd q.natDegree := by
    obtain ⟨l,hl⟩ := hd
    rw [hq,natDegree_mul (pow_ne_zero _ hj') hq',natDegree_pow] at hl
    exact ⟨l-j.natDegree,by omega⟩
  have hv : q ∣ a^2+b^2 := by
    have cq : IsCoprime q r := hc.of_isCoprime_of_dvd_left (by rw [hq];exact dvd_mul_left _ _)
    apply ((cq.of_isCoprime_of_dvd_right hi).pow_right (n:=2)).dvd_of_dvd_mul_left
    refine ⟨r,mul_left_cancel₀ (pow_ne_zero 2 hj') ?_⟩
    rw [hij,hq] at h
    linear_combination h
  have hab : IsRelPrime a b := fun _ hx hy => isUnit_of_dvd_unit (dvd_gcd hx hy) hg
  obtain ⟨x,y,hxy⟩ := hab.isCoprime
  apply oddNorm q (x*b-y*a) ho
  rw [show (x*b-y*a)^2+1 = (x^2+y^2)*(a^2+b^2) by
    calc
      _ = (x*b-y*a)^2+(x*a+y*b)^2 := by rw [hxy,one_pow]
      _ = _ := by ring]
  exact dvd_mul_of_dvd_right hv _

private lemma removeX (H : R) (hn : H ≠ 0) : ∃ (n : ℕ) (b : R), H=X^n*b ∧ b.coeff 0 ≠ 0 := by
  by_cases h : H.coeff 0=0
  · obtain ⟨b,hb⟩ := X_dvd_iff.mpr h
    have hn' : b ≠ 0 := by intro e;rw [e,mul_zero] at hb;exact hn hb
    have hd : b.natDegree < H.natDegree := by rw [hb,natDegree_X_mul hn'];omega
    obtain ⟨n,b',hb',hc⟩ := removeX b hn'
    exact ⟨n+1,b',by rw [hb,hb',pow_succ',mul_assoc],hc⟩
  · exact ⟨0,H,by simp,h⟩
termination_by H.natDegree

private lemma copX (b : R) (h : b.coeff 0 ≠ 0) : IsCoprime X b := by
  have he := X_mul_divX_add b
  let a := C ((b.coeff 0)⁻¹)
  have hi : a*C (b.coeff 0)=1 := by rw [show a=C ((b.coeff 0)⁻¹) by rfl,← map_mul,inv_mul_cancel₀ h,map_one]
  exact ⟨-a*b.divX,a,by linear_combination -a*he+hi⟩

private lemma oddShape (p m : ℕ) (H u v r : R) (hp : H.natDegree ≤ p)
    (hn : H ≠ 0) (hr : r ∣ X^m)
    (he : u^2+v^2=r*(X^(2*p+1)*H+H^3)) : False := by
  obtain ⟨n,b,hb,hc⟩ := removeX H hn
  have hn' : b ≠ 0 := by intro e;rw [e,mul_zero] at hb;exact hn hb
  rw [hb,natDegree_mul (pow_ne_zero _ X_ne_zero) hn',natDegree_X_pow] at hp
  let j := 2*(p-n)+1
  let d : R := X^j+b^2
  have hd : Odd d.natDegree := by
    dsimp only [d]
    rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_pow,natDegree_X_pow];dsimp only [j];omega),natDegree_X_pow]
    exact ⟨p-n,rfl⟩
  have hdX : IsCoprime X d := copX d (by
    rw [coeff_zero_eq_eval_zero] at hc ⊢
    dsimp only [d]
    rw [eval_add,eval_pow,eval_X,zero_pow (by dsimp [j];omega),zero_add,eval_pow]
    exact pow_ne_zero _ hc)
  have hdb : IsCoprime b d := by
    dsimp only [d]
    rw [sq]
    exact ((copX b hc).symm.pow_right).add_mul_left_right _
  have hdr : IsCoprime r d := hdX.pow_left.of_isCoprime_of_dvd_left hr
  apply oddBlock d (r*(X^n)^3*b) u v hd ((hdr.mul_left hdX.pow_left.pow_left).mul_left hdb).symm
  rw [he,hb]
  dsimp only [d]
  rw [show 2*p+1=n*2+j by dsimp [j];omega,pow_add,pow_mul]
  ring

-- Raise both arguments together as long as the residual binary form has no nonzero zero.

private lemma raiseGeneral {z w : ℤ[X]} {c b' r : R} {m : ℕ}
    (hl : 0 < l) (hx : 0 < x)
    (hz : Face l x m z c) (hw : Face l x m w b')
    (hc : ∀ a b : R, c*a^2+b'*b^2=0 → a=0 ∧ b=0)
    (hr : Face l x (m+2*d) (z*u^2+w*v^2) r) :
    ∃ a b : R, Face l x d u a ∧ Face l x d v b ∧ c*a^2+b'*b^2=r := by
  have eq (a b : R) (hu : Face l x d u a) (hv : Face l x d v b) : c*a^2+b'*b^2=r := by
    exact ((hz.mul (hu.power 2)).add (hw.mul (hv.power 2))).unique hl hx hr
  suffices (∃ a, Face l x d u a) ∧ ∃ b, Face l x d v b by
    obtain ⟨⟨a,ha⟩,b,hb⟩ := this
    exact ⟨a,b,ha,hb,eq a b ha hb⟩
  clear eq
  induction d generalizing r with
  | zero =>
    exact ⟨hasFace hl (fun _ _ h => False.elim (by omega)),hasFace hl (fun _ _ h => False.elim (by omega))⟩
  | succ d ih =>
    have hlow := hr.lower (show m+2*d < m+2*(d+1) by omega)
    obtain ⟨⟨a,ha⟩,b,hb⟩ := ih hlow
    have hh := ((hz.mul (ha.power 2)).add (hw.mul (hb.power 2))).unique hl hx hlow
    obtain ⟨rfl,rfl⟩ := hc a b hh
    exact ⟨ha.bump hl hx,hb.bump hl hx⟩

private lemma raisedNorm {z w : ℤ[X]} {c r : R} {m : ℕ}
    (hl : 0 < l) (hx : 0 < x)
    (hz : Face l x m z c) (hw : Face l x m w c) (hc : c ≠ 0)
    (hr : Face l x (m+2*d) (z*u^2+w*v^2) r) :
    ∃ a b : R, Face l x d u a ∧ Face l x d v b ∧ c*(a^2+b^2)=r := by
  have ha (a b : R) (he : c*a^2+c*b^2=0) : a=0 ∧ b=0 := by
    rw [← mul_add] at he
    exact normZero a b ((mul_eq_zero.mp he).resolve_left hc)
  obtain ⟨a,b,hu,hv,hh⟩ := raiseGeneral hl hx hz hw ha hr
  exact ⟨a,b,hu,hv,by rw [mul_add];exact hh⟩

private lemma noQuarter (t m : ℕ) (ht : 0 < t) (h : Face (4*t) (2*t) (m*(4*t)+t) u a) :
    a=0 := by
  ext j
  rw [coeff_zero]
  by_contra ha
  obtain ⟨i,hi⟩ := h.place _ ha
  rw [show j*(4*t)+i*(2*t)=(j*4+i*2)*t by ring,
      show m*(4*t)+t=(m*4+1)*t by ring] at hi
  have hi' := Nat.eq_of_mul_eq_mul_right ht hi
  omega

private lemma ground (c : ℤ) (hc : ¬ (3:ℤ) ∣ c) :
    (C (c:K) : R)^2=1 ∧ (C (c:K) : R)^3=C (c:K) ∧ (C (c:K) : R) ≠ 0 := by
  have h : (c:K) ≠ 0 := by simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hc
  have h' := (by decide : ∀ a : ZMod 3, a ≠ 0 → a^2=1) _ h
  have h2 : (C (c:K) : R)^2=1 := by rw [← map_pow,h',map_one]
  exact ⟨h2,by rw [pow_succ,h2,one_mul],C_ne_zero.mpr h⟩

private lemma impossibleLinear (p : ℕ) (H : R) (hd : H.natDegree ≤ p) (c : K) (hc : c ≠ 0) :
    X^(2*p+1)*H+H^3 ≠ X^(3*p+1)*C c := by
  intro h
  have hn : H ≠ 0 := by
    intro h0
    rw [h0,mul_zero,zero_pow (by decide : 3 ≠ 0),zero_add] at h
    exact (mul_ne_zero (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr hc)) h.symm
  obtain ⟨n,B,hB,hcB⟩ := removeX H hn
  have hb : B ≠ 0 := by intro e;rw [e,mul_zero] at hB;exact hn hB
  rw [hB,natDegree_mul (pow_ne_zero _ X_ne_zero) hb,natDegree_X_pow] at hd
  rw [hB,mul_pow,← pow_mul] at h
  have h' : X^(n*3+1) ∣ X^(n*3)*B^3 := by
    rw [show X^(n*3)*B^3=X^(3*p+1)*C c-X^(2*p+1)*(X^n*B) by linear_combination h,
        ← mul_assoc,← pow_add]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  rw [pow_succ X (n*3),mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h'
  exact hcB (X_dvd_iff.mp ((prime_X (R:=K)).dvd_of_dvd_pow h'))

-- The two terms of weight 3p + 3/2 in the cube difference, and the boundary linear term.

private lemma Face.move {d' : ℕ} (h : Face l x d u a) (he : d=d') : Face l x d' u a := he ▸ h

private lemma term (p l x : ℕ) (c : ℤ) :
    Face l x (p*l) (3^p*C c) (X^p*C (c:K)) := by
  simpa only [add_zero] using ((baseThree l x).power p).mul (baseC l x c)

private lemma gap (p t x : ℕ) (c : ℤ) (H I : R) (s : ℤ[X])
    (ht : 0 < t) (hc : ¬ (3:ℤ) ∣ c)
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hx : Face (4*t) x (2*t) X I) :
    Face (4*t) x (3*(p*(4*t))+6*t)
      (16*(3*X+4)*(3^p*C c)^3-s^3)
      (X^(3*p+1)*C (c:K)*I-(X^(2*p+1)*H+H^3)) := by
  let D : ℤ[X] := 3^p*C c
  let U := s-D
  let P := p*(4*t)
  have hD := term p (4*t) x c
  have h3 := baseThree (4*t) x
  have h7 : Face (4*t) x 0 7 1 := by
    simpa only [map_ofNat,Int.cast_ofNat,show (7:K)=1 by decide,map_one] using baseC (4*t) x 7
  have h16 : Face (4*t) x 0 16 1 := by
    simpa only [map_ofNat,Int.cast_ofNat,show (16:K)=1 by decide,map_one] using baseC (4*t) x 16
  have h0 : Face (4*t) x (3*P+6*t) (3^2*7*D^3) 0 :=
    (((h3.power 2).mul h7).mul (hD.power 3)).lower (by dsimp [P];omega)
  have h1 := (((h3.mul h16).mul hx).mul (hD.power 3)).move
    (show 4*t+0+2*t+3*(p*(4*t))=3*P+6*t by dsimp [P];omega)
  have h2 := ((h3.mul (hD.power 2)).mul hu).move
    (show 4*t+2*(p*(4*t))+(p*(4*t)+2*t)=3*P+6*t by dsimp [P];omega)
  have h4 : Face (4*t) x (3*P+6*t) (3*D*U^2) 0 :=
    ((h3.mul hD).mul (hu.power 2)).lower (by dsimp [P];omega)
  have h5 := (hu.power 3).move
    (show 3*(p*(4*t)+2*t)=3*P+6*t by dsimp [P];omega)
  have h := (h0.add h1).sub ((h2.add h4).add h5)
  obtain ⟨hc2,hc3,_⟩ := ground c hc
  simp only [zero_add,add_zero,mul_one,mul_pow,hc2,hc3] at h
  change Face (4*t) x (3*P+6*t) (16*(3*X+4)*D^3-s^3) _
  convert h using 1
  · dsimp only [U,D];ring
  · rw [pow_succ X (3*p),pow_succ X (2*p),mul_comm 3 p,mul_comm 2 p,pow_mul,pow_mul X p 2]
    ring

private lemma restored (k n : ℕ) (s D f a b : ℤ[X]) :
    let z := s^(k+1)
    let w := 3^(2*n+1)*f-z
    f*a^2 + 3*(z-w)*b^2 = 32*(3*X+4)*(s^k*D)^3 - (3^(2*n+1)*f)^3 - (z-w)^3 →
    (z+w)*a^2 + (z-w)*(3^(n+1)*b)^2 =
      2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*D^3-s^3)-3*z*w^2) := by
  intro z w h
  have hB : ((3:ℤ[X])^(n+1)*b)^2=3^(2*n+1)*3*b^2 := by
    rw [mul_pow,← pow_mul,show (n+1)*2=2*n+1+1 by omega,pow_succ _ (2*n+1)]
  rw [hB]
  change f*a^2 + 3*(z-w)*b^2 =
    32*(3*X+4)*(s^k*D)^3 - (3^(2*n+1)*f)^3 - (z-w)^3 at h
  rw [show 3^(2*n+1)*f=z+w by dsimp only [w];ring] at h
  rw [show (s^k)^3*(16*(3*X+4)*D^3-s^3) = (s^k*D)^3*(16*(3*X+4))-z^3 by
    dsimp only [z];rw [pow_succ s k];ring]
  rw [show (z+w)*a^2=3^(2*n+1)*(f*a^2) by dsimp only [w];ring]
  linear_combination (3:ℤ[X])^(2*n+1) * h

private def Pure (r : R) : Prop := ∃ m : ℕ, r ∣ X^m

private lemma Pure.mul (hu : Pure a) (hv : Pure b) : Pure (a*b) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  exact ⟨i+j,by rw [pow_add];exact mul_dvd_mul hi hj⟩

private lemma Pure.power (hu : Pure a) (n : ℕ) : Pure (a^n) := by
  obtain ⟨i,hi⟩ := hu
  exact ⟨i*n,by rw [pow_mul];exact pow_dvd_pow_of_dvd hi _⟩

private lemma Pure.ne (hu : Pure a) : a ≠ 0 := by
  obtain ⟨i,hi⟩ := hu
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ X_ne_zero) hi

private lemma pureTerm (p : ℕ) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c) : Pure (X^p*C (c:K)) := by
  exact ⟨p,C (c:K),by rw [mul_assoc,← sq,(ground c hc).1,mul_one]⟩

private lemma mainsideAny (p k n t x : ℕ) (c : ℤ) (H I W : R) (s w : ℤ[X])
    (ht : 0 < t) (hc : ¬ (3:ℤ) ∣ c)
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hx : Face (4*t) x (2*t) X I)
    (hw : Face (4*t) x (p*(k+1)*(4*t)+t) w W) :
    let z := s^(k+1)
    let Q : R := X^p*C (c:K)
    let M := p*(k+1)*(4*t)
    Face (4*t) x M z (Q^(k+1)) ∧
    Face (4*t) x (M+2*((p*(k+1)+(n+1))*(4*t)+t))
      (2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*z*w^2))
      (-(X^(2*n+1)*(Q^k)^3)*(X^(3*p+1)*C (c:K)*I-(X^(2*p+1)*H+H^3)) +
        X^(2*n+1)*(X*Q^(k+1)*W^2)) := by
  intro z Q M
  have hs : Face (4*t) x (p*(4*t)) s Q := by
    simpa only [sub_add_cancel,zero_add] using
      (hu.lower (show p*(4*t)<p*(4*t)+2*t by omega)).add (term p (4*t) x c)
  have hz : Face (4*t) x M z (Q^(k+1)) := (hs.power (k+1)).move (by dsimp [M];ring)
  refine ⟨hz,?_⟩
  have hleft := (((hs.power k).power 3).mul (gap p t x c H I s ht hc hu hx)).move
    (show 3*(k*(p*(4*t)))+(3*(p*(4*t))+6*t)=3*M+6*t by dsimp [M];ring)
  have h3 := baseThree (4*t) x
  have hright := ((h3.mul hz).mul (hw.power 2)).move
    (show 4*t+M+2*(p*(k+1)*(4*t)+t)=3*M+6*t by dsimp [M];ring)
  have h2 : Face (4*t) x 0 2 (-1) := by
    simpa only [map_ofNat,Int.cast_ofNat,show (2:K) = -1 by decide,map_neg,map_one] using baseC (4*t) x 2
  have h := ((h2.mul (h3.power (2*n+1))).mul (hleft.sub hright)).move
    (show 0+(2*n+1)*(4*t)+(3*M+6*t)=M+2*((p*(k+1)+(n+1))*(4*t)+t) by dsimp [M];ring)
  convert h using 1
  ring

private lemma noHigh (p k n t x : ℕ) (c : ℤ) (s w a b : ℤ[X]) (H : R)
    (ht : 0 < t) (hc : ¬ (3:ℤ) ∣ c)
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hx : 2*t ≤ x) (hit : x=2*t ∨ H ≠ 0)
    (hw : Face (4*t) x (p*(k+1)*(4*t)+t) w 0) :
    let z := s^(k+1)
    (z+w)*a^2 + (z-w)*b^2 ≠
      2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*z*w^2) := by
  intro z he
  let I : R := if x=2*t then 1 else 0
  have hi : Face (4*t) x (2*t) X I := by
    dsimp [I]
    split
    · subst x;exact baseX _ _
    · exact (baseX (4*t) x).lower (by omega)
  obtain ⟨hz,hr⟩ := mainsideAny p k n t x c H I 0 s w ht hc hu hi hw
  rw [← he,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,add_zero] at hr
  have hw' := hw.lower (show p*(k+1)*(4*t) < p*(k+1)*(4*t)+t by omega)
  have hz1 := hz.add hw'
  have hz2 := hz.sub hw'
  rw [add_zero] at hz1
  rw [sub_zero] at hz2
  have hp := pureTerm p c hc
  have hpz := hp.power (k+1)
  have hm : Pure ((X:R)^(2*n+1)) := ⟨_,dvd_refl _⟩
  have hpr := hm.mul ((hp.power k).power 3)
  have hd := capDegree ht hu
  obtain ⟨A,B,hA,hB,hn⟩ := raisedNorm (by omega) (by omega) hz1 hz2 hpz.ne hr
  by_cases heq : x=2*t
  · subst x
    rw [noQuarter _ _ ht hA,noQuarter _ _ ht hB,show I=1 by simp [I],mul_one] at hn
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,mul_zero] at hn
    have h0 := (mul_eq_zero.mp hn.symm).resolve_left (neg_ne_zero.mpr hpr.ne)
    exact impossibleLinear p H hd (c:K) (C_ne_zero.mp (ground c hc).2.2) (sub_eq_zero.mp h0).symm
  · rw [show I=0 by simp [I,heq],mul_zero,zero_sub,neg_mul_neg] at hn
    obtain ⟨M,hM⟩ := hpz.mul hpr
    let Z := (X^p*C (c:K) : R)^(k+1)
    apply oddShape p M H (Z*A) (Z*B) _ hd (hit.resolve_left heq) hM
    dsimp only [Z]
    linear_combination (X^p*C (c:K) : R)^(k+1)*hn

-- Replacing the largest coordinate of a Markoff triple strictly lowers the sum of degrees.

private lemma mulAt0 (a b : R) : (a*b).coeff 0=a.coeff 0*b.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

private lemma markTop (a b c : R) (ha : 0 < a.natDegree) (hb : 0 < b.natDegree)
    (hc : c ≠ 0) (hac : a.natDegree ≤ c.natDegree) (hbc : b.natDegree ≤ c.natDegree)
    (h : a^2+b^2+c^2=a*b*c) : (a*b-c).natDegree < c.natDegree := by
  have hna : a ≠ 0 := by intro e;rw [e,natDegree_zero] at ha;omega
  have hnb : b ≠ 0 := by intro e;rw [e,natDegree_zero] at hb;omega
  have hn := natDegree_add_le (a^2+b^2) (c^2)
  have hn' := natDegree_add_le (a^2) (b^2)
  rw [h,natDegree_mul (mul_ne_zero hna hnb) hc,natDegree_mul hna hnb,natDegree_pow] at hn
  rw [natDegree_pow,natDegree_pow] at hn'
  have hl : a.natDegree+b.natDegree ≤ c.natDegree := by omega
  have he : a^2+b^2=(a*b-c)*c := by linear_combination h
  by_cases hh : a*b-c=0
  · rw [hh,natDegree_zero];omega
  rw [he,natDegree_mul hh hc] at hn'
  omega

private lemma markoff (P Q W : R) (hp : P.coeff 0=0) (hq : Q.coeff 0=0) (hw : W.coeff 0=0)
    (hn : W≠0) (he : P^2+Q^2+W^2=P*Q*W) : False := by
  classical
  have hp' : P ≠ 0 := by
    intro e;rw [e,zero_pow (by decide : 2 ≠ 0),zero_add,zero_mul,zero_mul] at he
    exact hn (normZero Q W he).2
  have hq' : Q ≠ 0 := by
    intro e;rw [e,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,zero_mul] at he
    exact hn (normZero P W he).2
  let Sol (a b c : R) := a.coeff 0=0 ∧ b.coeff 0=0 ∧ c.coeff 0=0 ∧
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^2+b^2+c^2=a*b*c
  let D (n : ℕ) := ∃ a b c : R, a.natDegree+b.natDegree+c.natDegree=n ∧ Sol a b c
  have hx : ∃ n, D n := ⟨_,P,Q,W,rfl,hp,hq,hw,hp',hq',hn,he⟩
  have pos (a : R) (ha : a.coeff 0=0) (hn : a ≠ 0) : 0 < a.natDegree := by
    by_contra! h
    apply hn
    exact (eq_C_of_natDegree_eq_zero (by omega : a.natDegree=0)).trans (by rw [ha,map_zero])
  have descend (a b c : R) (hd : a.natDegree+b.natDegree+c.natDegree=Nat.find hx)
      (hs : Sol a b c) (hac : a.natDegree ≤ c.natDegree)
      (hbc : b.natDegree ≤ c.natDegree) : False := by
    obtain ⟨ha,hb,hc,ha',hb',hc',he⟩ := hs
    have hlt := markTop a b c (pos _ ha ha') (pos _ hb hb') hc' hac hbc he
    have hne : a*b-c ≠ 0 := by
      intro e
      have h : a^2+b^2=0 := by linear_combination he+c*e
      exact ha' (normZero a b h).1
    apply Nat.find_min hx (show a.natDegree+b.natDegree+(a*b-c).natDegree < Nat.find hx by omega)
    exact ⟨a,b,a*b-c,rfl,ha,hb,by rw [coeff_sub,mulAt0,ha,hc,zero_mul,sub_self],
      ha',hb',hne,by linear_combination he⟩
  obtain ⟨a,b,c,hd,ha,hb,hc,ha',hb',hc',he⟩ := Nat.find_spec hx
  by_cases h : a.natDegree ≤ c.natDegree ∧ b.natDegree ≤ c.natDegree
  · exact descend a b c hd ⟨ha,hb,hc,ha',hb',hc',he⟩ h.1 h.2
  rcases le_total a.natDegree b.natDegree with hab|hab
  · exact descend a c b (by omega) ⟨ha,hc,hb,ha',hc',hb',by linear_combination he⟩ hab (by omega)
  · exact descend c b a (by omega) ⟨hc,hb,ha,hc',hb',ha',by linear_combination he⟩ (by omega) hab

private lemma normMark (A B W z : R) (hz : z^2=1) (hw : W.coeff 0=0)
    (hn : W≠0) (he : (z+W)*A^2+(z-W)*B^2=z*W^2) : False := by
  have hz' : z ≠ 0 := by intro h;simp [h] at hz
  have he' : A^2+B^2+z*W*(A^2-B^2)=W^2 := by
    linear_combination z*he - (A^2+B^2-W^2)*hz
  have hv := congrArg (fun a : R => a.coeff 0) he'
  simp only [coeff_add,mulAt0,hw,mul_zero,zero_mul,add_zero,sq] at hv
  obtain ⟨ha,hb⟩ := (by decide : ∀ x y : ZMod 3, x*x+y*y=0 → x=0 ∧ y=0) _ _ hv
  have h3 : (3:R)=0 := by simpa only [map_ofNat,map_zero] using congrArg C (show (3:K)=0 by decide)
  apply markoff (A+B) (A-B) (z*W) (by rw [coeff_add,ha,hb,add_zero])
    (by rw [coeff_sub,ha,hb,sub_self]) (by rw [mulAt0,hw,mul_zero]) (mul_ne_zero hz' hn)
  linear_combination -he' + W^2*hz + (A^2+B^2)*h3

private lemma flipEq (m d : ℕ) (Z W A B L : R)
    (hz : Z.natDegree ≤ m) (hw : W.natDegree ≤ m)
    (ha : A.natDegree ≤ d) (hb : B.natDegree ≤ d)
    (he : (Z+W)*A^2+(Z-W)*B^2=L) :
    (reflect m Z+reflect m W)*(reflect d A)^2+
      (reflect m Z-reflect m W)*(reflect d B)^2=reflect (m+(d+d)) L := by
  have hz1 := (natDegree_add_le Z W).trans (max_le hz hw)
  have hz2 := (natDegree_sub_le Z W).trans (max_le hz hw)
  rw [← he,reflect_add,sq A,sq B,
    reflect_mul _ _ hz1 (natDegree_mul_le.trans (Nat.add_le_add ha ha)),
    reflect_mul _ _ hz2 (natDegree_mul_le.trans (Nat.add_le_add hb hb)),
    reflect_mul _ _ ha ha,reflect_mul _ _ hb hb,reflect_add,reflect_sub,sq,sq]

private lemma atTop (m : ℕ) (A : R) : (reflect m A).coeff 0=A.coeff m := by
  rw [coeff_reflect]
  change A.coeff (if 0 ≤ m then m-0 else 0)=_
  simp

private lemma flipZero (m : ℕ) (Z W A B : R)
    (hz : Z.natDegree ≤ m) (hw : W.natDegree ≤ m)
    (ht : (reflect m Z)^2=1) (hw0 : W.coeff m=0)
    (he : (Z+W)*A^2+(Z-W)*B^2=0) : A=0 ∧ B=0 := by
  let d := max A.natDegree B.natDegree
  have h := flipEq m d Z W A B 0 hz hw (le_max_left ..) (le_max_right ..) he
  have ht' := congrArg (fun a : R => a.coeff 0) ht
  simp only [sq,mulAt0,atTop,coeff_one,ite_true] at ht'
  have hne : Z.coeff m ≠ 0 := by intro e;simp [e] at ht'
  have h0 := congrArg (fun a : R => a.coeff 0) h
  simp only [sq,coeff_add,coeff_sub,mulAt0,atTop,hw0,add_zero,sub_zero,coeff_zero,← mul_add] at h0
  obtain ⟨ha,hb⟩ := (by decide : ∀ x y : ZMod 3, x*x+y*y=0 → x=0 ∧ y=0) _ _
    ((mul_eq_zero.mp h0).resolve_left hne)
  have zA : Z+W ≠ 0 := by
    intro h'
    apply hne
    simpa only [coeff_add,hw0,add_zero,coeff_zero] using congrArg (fun p : R => p.coeff m) h'
  have zB : Z-W ≠ 0 := by
    intro h'
    apply hne
    simpa only [coeff_sub,hw0,sub_zero,coeff_zero] using congrArg (fun p : R => p.coeff m) h'
  rcases le_total A.natDegree B.natDegree with hle|hle
  · rw [show d=B.natDegree from max_eq_right hle,coeff_natDegree,leadingCoeff_eq_zero] at hb
    rw [hb,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
    exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left zA),hb⟩
  · rw [show d=A.natDegree from max_eq_left hle,coeff_natDegree,leadingCoeff_eq_zero] at ha
    rw [ha,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at he
    exact ⟨ha,eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left zB)⟩

private lemma faceDegree {m : ℕ} (hl : 0 < l) (h : Face l x (m*l) u a) : a.natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  obtain ⟨i,hi⟩ := h.place _ hn
  have := Nat.mul_lt_mul_of_pos_right hj hl
  omega

private lemma flipMark (m n : ℕ) (Z W A B : R)
    (hz : Z.natDegree ≤ m) (hw : W.natDegree ≤ m)
    (ht : (reflect m Z)^2=1) (hw0 : W.coeff m=0)
    (ha : A.natDegree ≤ n+1+m) (hb : B.natDegree ≤ n+1+m)
    (he : (Z+W)*A^2+(Z-W)*B^2=Z*(X^(n+1)*W)^2) : W=0 := by
  by_contra hn
  have h := flipEq m (n+1+m) Z W A B _ hz hw ha hb he
  have hX : (X^(n+1) : R).natDegree ≤ n+1 := (natDegree_X_pow _).le
  have hXW := (natDegree_mul_le (p:=(X^(n+1):R)) (q:=W)).trans (Nat.add_le_add hX hw)
  have hx : reflect (n+1) (X^(n+1) : R)=1 := by
    rw [reflect_monomial]
    change (X:R)^(if n+1 ≤ n+1 then n+1-(n+1) else n+1)=_
    simp
  rw [sq (X^(n+1)*W),reflect_mul _ _ hz (natDegree_mul_le.trans (Nat.add_le_add hXW hXW)),
    reflect_mul _ _ hXW hXW,reflect_mul _ _ hX hw,hx,one_mul,← sq] at h
  apply normMark _ _ _ _ ht (by rw [atTop,hw0]) _ h
  intro e
  apply hn
  rw [← reflect_reflect (N:=m) (p:=W),e,reflect_zero]

private lemma flipTerm (p k : ℕ) (c : ℤ) (hc : ¬ (3:ℤ) ∣ c) :
    (reflect (p*(k+1)) ((X^p*C (c:K) : R)^(k+1)))^2=1 := by
  rw [mul_pow,← pow_mul,mul_comm ((X:R)^(p*(k+1))),← map_pow,← reflect_C,reflect_reflect,map_pow]
  rw [← pow_mul,Nat.mul_comm (k+1) 2,pow_mul,(ground c hc).1,one_pow]

private lemma noFirst (p k n l x : ℕ) (c : ℤ) (s w a b : ℤ[X]) (W : R)
    (hl : 0 < l) (hx : 0 < x) (hc : ¬ (3:ℤ) ∣ c)
    (hs : Face l x (p*l) s (X^p*C (c:K)))
    (hu : Face l x (3*(p*l)+l) (16*(3*X+4)*(3^p*C c)^3-s^3) 0)
    (hw : Face l x (p*(k+1)*l) w W) (hw0 : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0) :
    let z := s^(k+1)
    (z+w)*a^2 + (z-w)*b^2 =
      2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*z*w^2) → W=0 := by
  intro z he
  let m := p*(k+1)
  let Z := (X^p*C (c:K) : R)^(k+1)
  have hz : Face l x (m*l) z Z := (hs.power (k+1)).move (by dsimp [m];ring)
  have h3 := baseThree l x
  have h2 : Face l x 0 2 (-1) := by
    simpa only [map_ofNat,Int.cast_ofNat,show (2:K) = -1 by decide,map_neg,map_one] using baseC l x 2
  have hleft : Face l x (3*(m*l)+l) ((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)) 0 := by
    simpa only [mul_zero] using (((hs.power k).power 3).mul hu).move
      (show 3*(k*(p*l))+(3*(p*l)+l)=3*(m*l)+l by dsimp [m];ring)
  have hright := ((h3.mul hz).mul (hw.power 2)).move
    (show l+m*l+2*(p*(k+1)*l)=3*(m*l)+l by dsimp [m];ring)
  have h := ((h2.mul (h3.power (2*n+1))).mul (hleft.sub hright)).move
    (show 0+(2*n+1)*l+(3*(m*l)+l)=m*l+2*((n+1+m)*l) by ring)
  rw [← he,neg_one_mul,zero_sub,neg_mul_neg,
    show X^(2*n+1)*(X*Z*W^2)=Z*(X^(n+1)*W)^2 by
      rw [mul_pow,← pow_mul,show (n+1)*2=2*n+1+1 by omega,pow_succ _ (2*n+1)];ring] at h
  have hzw := faceDegree hl hz
  have hww := faceDegree hl hw
  have hz2 := flipTerm p k c hc
  have hwc : W.coeff m=0 := by
    obtain ⟨r,hr,hr'⟩ := hw.atGrade hl hx 0 m (by rw [zero_mul,add_zero])
    rw [← coeff_zero_eq_eval_zero,hr,pow_succ,mul_dvd_mul_iff_left (by positivity : (3:ℤ)^m ≠ 0)] at hw0
    rw [hr']
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mpr (by simpa using hw0)
  obtain ⟨A,B,hA,hB,hE⟩ := raiseGeneral hl hx (hz.add hw) (hz.sub hw)
    (fun A B => flipZero m Z W A B hzw hww hz2 hwc) h
  exact flipMark m n Z W A B hzw hww hz2 hwc (faceDegree hl hA) (faceDegree hl hB) hE

-- If w reached weight m earlier, the Markoff identity would force its initial form to vanish.

private lemma bound.mono (h : bound l x d u) {y : ℕ} (hxy : x ≤ y) : bound l y d u := by
  intro i j hi
  exact h i j (by have := Nat.mul_le_mul_left i hxy;omega)

private lemma liftW (p k n t x : ℕ) (c : ℤ) (s w a b : ℤ[X])
    (ht : 0 < t) (hx : 2*t ≤ x) (hc : ¬ (3:ℤ) ∣ c)
    (hs : bound (4*t) x (p*(4*t)+2*t) (s-3^p*C c))
    (hall : ∀ i : ℕ, 0 < i → i ≤ w.natDegree → i ∣ t)
    (hw0 : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0) :
    let z := s^(k+1)
    (z+w)*a^2 + (z-w)*b^2 =
      2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*z*w^2) →
    Face (4*t) x (p*(k+1)*(4*t)) w 0 := by
  intro z he
  obtain ⟨y,W,hxy,_,hw,hw'⟩ := edge w (p*(k+1)) t x (p*(k+1)*(4*t)) ht (by omega)
    (by rwa [coeff_zero_eq_eval_zero]) (Nat.mul_le_mul_right (4*t) (Nat.le_succ _))
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) hall
  have hl : 0 < 4*t := by omega
  obtain ⟨H,hH⟩ := hasFace hl (hs.mono hxy)
  have hs' : Face (4*t) y (p*(4*t)) s (X^p*C (c:K)) := by
    simpa only [sub_add_cancel,zero_add] using
      (hH.lower (show p*(4*t)<p*(4*t)+2*t by omega)).add (term p (4*t) y c)
  have hI : ∃ I, Face (4*t) y (2*t) X I := by
    rcases (show 2*t ≤ y by omega).eq_or_lt with hi|hi
    · rw [hi];exact ⟨_,baseX _ _⟩
    · exact ⟨_,(baseX _ _).lower hi⟩
  obtain ⟨I,hi⟩ := hI
  have hG := (gap p t y c H I s ht hc hH hi).lower (show 3*(p*(4*t))+4*t<3*(p*(4*t))+6*t by omega)
  have hzero := noFirst p k n (4*t) y c s w a b W hl (by omega) hc hs' hG hw hw0 he
  rw [← hw'.resolve_right (not_not.mpr hzero),← hzero]
  exact hw

private lemma band (p k n t x : ℕ) (c : ℤ) (s w a b : ℤ[X]) (H : R)
    (ht : 0 < t) (hx : 2*t ≤ x) (hc : ¬ (3:ℤ) ∣ c)
    (hs : bound (4*t) x (p*(4*t)+2*t) (s-3^p*C c))
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hit : x=2*t ∨ H ≠ 0)
    (hall : ∀ i : ℕ, 0 < i → i ≤ w.natDegree → i ∣ t)
    (hw0 : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0) :
    let m := p*(k+1)
    let z := s^(k+1)
    (z+w)*a^2 + (z-w)*b^2 =
      2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*z*w^2) →
    ∃ r j : ℕ, m*(4*t) < j*(4*t)+r*x ∧ j*(4*t)+r*x ≤ m*(4*t)+t ∧
      ¬ (3:ℤ)^(j+1) ∣ w.coeff r := by
  intro m z he
  have hl : 0 < 4*t := by omega
  have hmw : Face (4*t) x (m*(4*t)) w 0 := liftW p k n t x c s w a b ht hx hc hs hall hw0 he
  have hbad : ¬ bound (4*t) x (m*(4*t)+t+1) w := by
    intro hd
    obtain ⟨W,hW⟩ := hasFace hl hd
    apply noHigh p k n t x c s w a b H ht hc hu hx hit _ he
    exact hW.lower (Nat.lt_succ_self _)
  unfold bound at hbad
  push Not at hbad
  obtain ⟨r,j,hle,hnd⟩ := hbad
  refine ⟨r,j,?_,by omega,hnd⟩
  by_contra! h
  exact hnd (hmw.liftBound hl (by omega) _ _ (by omega))

private lemma strictSlope (m t x r j : ℕ) (ht : 0 < t) (hx : 2*t ≤ x)
    (hlo : m*(4*t) < j*(4*t)+r*x) (hhi : j*(4*t)+r*x ≤ m*(4*t)+t) :
    2*t < x ∧ 0 < r ∧ j < m ∧ r ≤ 2*(m-j) := by
  have hr : 0 < r := by
    by_contra! h
    rw [show r=0 by omega,zero_mul,add_zero] at hlo hhi
    have hej : m < j := Nat.lt_of_mul_lt_mul_right hlo
    have := Nat.mul_le_mul_right (4*t) hej
    rw [Nat.succ_mul] at this;omega
  have h := Nat.mul_le_mul_left r hx
  have hd : 2*j+r ≤ 2*m := by
    by_contra! h'
    have hh := Nat.mul_le_mul_right (2*t) h'
    rw [Nat.succ_mul,show 2*m*(2*t)=m*(4*t) by ring,
      show (2*j+r)*(2*t)=j*(4*t)+r*(2*t) by ring] at hh
    omega
  have hx' : 2*t<x := by
    by_contra! h'
    have he := Nat.mul_le_mul_right (2*t) hd
    rw [show 2*m*(2*t)=m*(4*t) by ring,
      show (2*j+r)*(2*t)=j*(4*t)+r*(2*t) by ring] at he
    rw [show x=2*t by omega] at hlo;omega
  exact ⟨hx',hr,by omega,by omega⟩

-- A quadratic contact with odd valuation deficit has no square terms at its top degree.

private lemma quarterUp (m t N : ℕ) (ht : 0 < t) (hN : 0 < N)
    (h : Face (4*t) (N*t) (m*(4*t)) u 0) : ∃ a, Face (4*t) (N*t) (m*(4*t)+t) u a := by
  have hl := h.liftBound (by omega) (by positivity)
  apply hasFace (by omega)
  intro i j he
  rw [show j*(4*t)+i*(N*t)=(j*4+i*N)*t by ring,show m*(4*t)+t=(m*4+1)*t by ring] at he
  have hle : j*4+i*N ≤ m*4 := by have := Nat.lt_of_mul_lt_mul_right he;omega
  apply hl
  rw [show j*(4*t)+i*(N*t)=(j*4+i*N)*t by ring,show m*(4*t)=m*4*t by ring]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hle)

private lemma quarterDegree (m t v : ℕ) (ht : 0 < t) (hv : Odd v) (hvm : v ≤ m)
    (h : Face (4*t) ((2*v+1)*t) (m*(4*t)+t) u a) :
    2*a.natDegree+v < 2*m := by
  obtain ⟨b,hb⟩ := hv
  by_cases ha : a=0
  · rw [ha,natDegree_zero];omega
  obtain ⟨i,hi⟩ := h.place _ (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ha)
  rw [show a.natDegree*(4*t)+i*((2*v+1)*t)=(a.natDegree*4+i*(2*v+1))*t by ring,
    show m*(4*t)+t=(m*4+1)*t by ring] at hi
  have h' := Nat.eq_of_mul_eq_mul_right ht hi
  have hi' : 0 < i := by
    by_contra! h0
    rw [show i=0 by omega,zero_mul] at h'
    omega
  have := Nat.le_mul_of_pos_left (2*v+1) hi'
  omega

private lemma oddGrade (p k n m v : ℕ) (c : ℤ) (H W A B : R) (hc : ¬ (3:ℤ) ∣ c)
    (hm : m=p*(k+1)) (hp : H.natDegree+v=p) (hn : H ≠ 0)
    (hW : 2*W.natDegree+v < 2*m)
    (hA : 2*A.natDegree+v < 2*(m+(n+1))) (hB : 2*B.natDegree+v < 2*(m+(n+1))) :
    let Q := (X^p*C (c:K) : R)
    Q^(k+1)*(A^2+B^2) ≠ X^(2*n+1)*(Q^k)^3*(X^(2*p+1)*H+H^3)+
      X^(2*n+1)*(X*Q^(k+1)*W^2) := by
  intro Q he
  have hq : Q.natDegree=p := by
    dsimp only [Q]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (ground c hc).2.2,natDegree_X_pow,natDegree_C,add_zero]
  have hq' : (Q^(k+1)).natDegree=m := by rw [natDegree_pow,hq,hm,mul_comm]
  have hsh : (X^(2*p+1)*H+H^3).natDegree=2*p+1+H.natDegree := by
    have hr := natDegree_mul (pow_ne_zero (2*p+1) (X_ne_zero (R:=K))) hn
    rw [natDegree_X_pow] at hr
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hr,natDegree_pow];omega),hr]
  have hne : X^(2*p+1)*H+H^3 ≠ 0 := by intro h;rw [h,natDegree_zero] at hsh;omega
  have hl := (natDegree_mul_le (p:=Q^(k+1)) (q:=A^2+B^2)).trans
    (Nat.add_le_add le_rfl (natDegree_add_le _ _))
  rw [hq',natDegree_pow,natDegree_pow] at hl
  have hr := (natDegree_mul_le (p:=(X^(2*n+1):R)) (q:=X*Q^(k+1)*W^2)).trans
    (Nat.add_le_add le_rfl (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)))
  rw [natDegree_X_pow,natDegree_X,hq',natDegree_pow] at hr
  have hQ : Q ≠ 0 := (pureTerm p c hc).ne
  have hip := natDegree_mul (mul_ne_zero (pow_ne_zero (2*n+1) X_ne_zero)
    (pow_ne_zero 3 (pow_ne_zero k hQ))) hne
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ hQ)),
    natDegree_X_pow,natDegree_pow,natDegree_pow,hq,hsh] at hip
  rw [Nat.mul_add,mul_one,mul_comm p k] at hm
  rw [he,natDegree_add_eq_left_of_natDegree_lt (by omega)] at hl
  omega

private lemma noOdd (p k n t v : ℕ) (c : ℤ) (s w a b : ℤ[X]) (H : R)
    (ht : 0 < t) (hc : ¬ (3:ℤ) ∣ c)
    (hu : Face (4*t) ((2*v+1)*t) (p*(4*t)+2*t) (s-3^p*C c) H)
    (hH : H≠0) (hp : H.natDegree+v=p)
    (hw : Face (4*t) ((2*v+1)*t) (p*(k+1)*(4*t)) w 0)
    (hv : Odd v) :
    let z := s^(k+1)
    (z+w)*a^2 + (z-w)*b^2 ≠
      2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*z*w^2) := by
  intro z he
  have hv0 : 0 < v := by obtain ⟨i,hi⟩ := hv;omega
  have hx : 2*t < (2*v+1)*t := Nat.mul_lt_mul_of_pos_right (by omega) ht
  have hI := (baseX (4*t) _).lower hx
  obtain ⟨W,hW⟩ := quarterUp _ _ _ ht (by omega) hw
  obtain ⟨hz,hr⟩ := mainsideAny p k n t _ c H 0 W s w ht hc hu hI hW
  rw [← he,mul_zero,zero_sub,neg_mul_neg] at hr
  have hz1 := hz.add hw
  have hz2 := hz.sub hw
  rw [add_zero] at hz1
  rw [sub_zero] at hz2
  have hl : 0 < 4*t := by omega
  obtain ⟨A,B,hA,hB,hn⟩ := raisedNorm hl (by omega) hz1 hz2
    ((pureTerm p c hc).power (k+1)).ne hr
  have hvm : v ≤ p*(k+1) := (show v ≤ p by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact oddGrade p k n _ v c H W A B hc rfl hp hH (quarterDegree _ _ _ ht hv hvm hW)
    (quarterDegree _ _ _ ht hv (by omega) hA) (quarterDegree _ _ _ ht hv (by omega) hB) hn

private lemma powerShift {U V : ℤ[X]} {A B : R} {P d : ℕ}
    (hs : Face l x P U A) (hd : Face l x P V A) (hu : Face l x (P+d) (U-V) B)
    (q : ℕ) : ∃ a, Face l x (q*P+d) (U^q-V^q) a := by
  induction q with
  | zero =>
    rw [pow_zero,pow_zero,sub_self]
    exact ⟨_,Face.zero _⟩
  | succ q ih =>
    obtain ⟨a,ha⟩ := ih
    have h1 := ((hs.power q).mul hu).move (show q*P+(P+d)=(q+1)*P+d by ring)
    have h2 := (ha.mul hd).move (show q*P+d+P=(q+1)*P+d by ring)
    exact ⟨_,by rw [show U^(q+1)-V^(q+1)=U^q*(U-V)+(U^q-V^q)*V by ring];exact h1.add h2⟩

private lemma positiveCoeff (p k t x r j : ℕ) (c : ℤ) (s : ℤ[X]) (H : R)
    (ht : 0 < t) (hx : 0 < x) (hr : 0 < r)
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hhi : j*(4*t)+r*x ≤ p*(k+1)*(4*t)+t) :
    (3:ℤ)^(j+1) ∣ (s^(k+1)).coeff r := by
  have hd := term p (4*t) x c
  have hs : Face (4*t) x (p*(4*t)) s (X^p*C (c:K)) := by
    simpa only [sub_add_cancel,zero_add] using
      (hu.lower (show p*(4*t)<p*(4*t)+2*t by omega)).add hd
  obtain ⟨a,ha⟩ := powerShift hs hd hu (k+1)
  rw [show (k+1)*(p*(4*t))=p*(k+1)*(4*t) by ring] at ha
  have hz := ha.lower (show p*(k+1)*(4*t)+t<p*(k+1)*(4*t)+2*t by omega)
  have hc := hz.liftBound (by omega) hx r j (by omega)
  have he : (3^p*C c : ℤ[X])^(k+1)=C ((3^p*c : ℤ)^(k+1)) := by simp
  rw [coeff_sub,he,coeff_C,if_neg (by omega),sub_zero] at hc
  exact hc

-- Translate the two weights into integer inequalities for the support of s and f.

private lemma corner (p t x r j : ℕ) (c : ℤ) (s : ℤ[X]) (H : R)
    (ht : 0 < t) (hx : 2*t < x)
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hn : H≠0) (hlo : j*(4*t) < r*x) (hhi : r*x ≤ j*(4*t)+t) :
    ∃ i v : ℕ, 2 ≤ i ∧ i ≤ 2*v ∧ v ≤ p ∧ H.natDegree+v=p ∧
      i*x=(2*v+1)*(2*t) ∧ (3:ℤ)^(p-v) ∣ s.coeff i ∧ ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i := by
  have hne : H.coeff H.natDegree ≠ 0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn
  obtain ⟨i,hi⟩ := hu.place _ hne
  let v := p-H.natDegree
  have hdeg := capDegree ht hu
  have hv : H.natDegree+v=p := by dsimp only [v];omega
  have hi' : i*x=(2*v+1)*(2*t) := by
    conv at hi => rhs;rw [←hv,add_mul]
    rw [show (2*v+1)*(2*t)=v*(4*t)+2*t by ring];omega
  have hip : 0 < i := Nat.pos_of_mul_pos_right (show i*x>0 by rw [hi'];positivity)
  have hi2 : 2 ≤ i := by
    by_contra! h
    rw [show i=1 by omega,one_mul] at hi'
    rw [hi',show r*((2*v+1)*(2*t))=r*(2*v+1)*(2*t) by ring,
        show j*(4*t)=j*2*(2*t) by ring] at hlo hhi
    have h' := Nat.lt_of_mul_lt_mul_right hlo
    have h'' := Nat.mul_le_mul_right (2*t) h'
    rw [Nat.succ_mul] at h'';omega
  have hle : i ≤ 2*v := by
    have h := Nat.mul_lt_mul_of_pos_left hx hip
    rw [hi'] at h
    have := Nat.lt_of_mul_lt_mul_right h
    omega
  refine ⟨i,v,hi2,hle,by omega,hv,hi',?_⟩
  obtain ⟨a,ha,hc⟩ := hu.atGrade (by omega) (by omega) _ _ hi
  rw [coeff_sub,show (3^p*C c : ℤ[X])=C (3^p*c : ℤ) by simp,coeff_C,if_neg (by omega),sub_zero] at ha
  rw [show p-v=H.natDegree by omega,ha]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ,mul_dvd_mul_iff_left (by positivity : (3:ℤ)^H.natDegree ≠ 0)]
  intro h
  apply hne
  rw [hc]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr (by simpa using h)

private lemma strip (t x i r v u : ℕ) (ht : 0 < t) (hi : 0 < i)
    (he : i*x=(2*v+1)*(2*t))
    (hlo : u*(4*t) < r*x) (hhi : r*x ≤ u*(4*t)+t) :
    4*i*u < 2*r*(2*v+1) ∧ 2*r*(2*v+1) ≤ 4*i*u+i := by
  have h := Nat.mul_lt_mul_of_pos_left hlo hi
  have h' := Nat.mul_le_mul_left i hhi
  rw [show i*(r*x)=2*r*(2*v+1)*t by rw [mul_left_comm,he];ring,
    show i*(u*(4*t))=4*i*u*t by ring] at h
  rw [show i*(r*x)=2*r*(2*v+1)*t by rw [mul_left_comm,he];ring,
    show i*(u*(4*t)+t)=(4*i*u+i)*t by ring] at h'
  exact ⟨Nat.lt_of_mul_lt_mul_right h,Nat.le_of_mul_le_mul_right h' ht⟩

private lemma scaledCoeff (e r : ℕ) (f : ℤ[X]) : (3^e*f).coeff r=3^e*f.coeff r := by
  rw [show (3:ℤ[X])^e=C ((3:ℤ)^e) by simp,coeff_C_mul]

private lemma origin (p : ℕ) (c : ℤ) (s : ℤ[X]) (h : (3:ℤ)^(p+1) ∣ s.eval 0-4*3^p*c) :
    (3:ℤ)^(p+1) ∣ (s-3^p*C c).coeff 0 := by
  rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_C]
  rw [show s.eval 0-3^p*c=(s.eval 0-4*3^p*c)+3^(p+1)*c by ring]
  exact dvd_add h (dvd_mul_right _ _)

private lemma separate (p k e t x : ℕ) (c : ℤ) (s f w : ℤ[X]) (H : R)
    (ht : 0 < t) (hx : 0 < x) (hw' : w=3^e*f-s^(k+1))
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hw : Face (4*t) x (p*(k+1)*(4*t)) w 0) :
    let m := p*(k+1)
    ∀ r j : ℕ, 0 < r → j*(4*t)+r*x ≤ m*(4*t)+t →
      ((3:ℤ)^(j+1) ∣ w.coeff r ↔ (3:ℤ)^(j+1) ∣ 3^e*f.coeff r) ∧
      (3:ℤ)^j ∣ 3^e*f.coeff r := by
  intro m r j hr hj
  have hz := positiveCoeff p k t x r j c s H ht hx hr hu hj
  have he : (3:ℤ)^(j+1) ∣ w.coeff r ↔ (3:ℤ)^(j+1) ∣ 3^e*f.coeff r := by
    rw [hw',coeff_sub,scaledCoeff]
    exact dvd_sub_left hz
  refine ⟨he,?_⟩
  by_cases h : j=0
  · simp [h]
  have h0 : (j-1)*(4*t)+r*x ≤ m*(4*t) := by
    have hz' : j*(4*t)=(j-1)*(4*t)+4*t := by
      conv => lhs;rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),Nat.succ_mul (j-1)]
    omega
  have hh := hw.liftBound (by omega) hx r (j-1) (Nat.lt_succ_of_le h0)
  rw [show j-1+1=j by omega,hw',coeff_sub,scaledCoeff] at hh
  exact (dvd_sub_left (dvd_trans (pow_dvd_pow _ (Nat.le_succ j)) hz)).mp hh

private lemma extractF (e j m : ℕ) (b : ℤ) (hj : j < m)
    (hd : (3:ℤ)^j ∣ 3^e*b) (hn : ¬ (3:ℤ)^(j+1) ∣ 3^e*b) :
    e ≤ j ∧ (3:ℤ)^(m-e-(m-j)) ∣ b ∧ ¬ (3:ℤ)^(m-e-(m-j)+1) ∣ b := by
  have he : e ≤ j := by
    by_contra! h
    exact hn (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine ⟨he,?_⟩
  have hh : (3:ℤ)^j=3^e*3^(m-e-(m-j)) := by rw [← pow_add,show e+(m-e-(m-j))=j by omega]
  have hx : (3:ℤ)^e ≠ 0 := by positivity
  rw [hh,mul_dvd_mul_iff_left hx] at hd
  rw [pow_succ,hh,mul_assoc,← pow_succ,mul_dvd_mul_iff_left hx] at hn
  exact ⟨hd,hn⟩

private lemma support (p k e t x i v : ℕ) (c : ℤ) (s f w : ℤ[X]) (H : R)
    (he : e ≤ p*(k+1)) (ht : 0 < t) (hx : 0 < x) (hip : 0 < i)
    (hi : i*x=(2*v+1)*(2*t))
    (hw' : w=3^e*f-s^(k+1))
    (hs : bound (4*t) x (p*(4*t)+2*t) (s-3^p*C c))
    (hu : Face (4*t) x (p*(4*t)+2*t) (s-3^p*C c) H)
    (hw : Face (4*t) x (p*(k+1)*(4*t)) w 0) :
    let δ := p*(k+1)-e
    (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) < i*(2*p+1) → (3:ℤ)^(d+1) ∣ s.coeff a) ∧
    (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1)≤2*i*δ → (3:ℤ)^(d+1) ∣ f.coeff a) := by
  intro δ
  have heq (a d : ℕ) : (2*i*d+a*(2*v+1))*(2*t) = i*(d*(4*t)+a*x) := by
    rw [Nat.mul_add i (d*(4*t)),mul_left_comm i a x,hi];ring
  constructor
  · intro a d ha hh
    have hd := Nat.mul_lt_mul_of_pos_right hh (show 0 < 2*t by omega)
    rw [heq,show i*(2*p+1)*(2*t)=i*(p*(4*t)+2*t) by ring] at hd
    have h := hs a d (Nat.lt_of_mul_lt_mul_left hd)
    rw [coeff_sub,show (3^p*C c : ℤ[X])=C (3^p*c : ℤ) by simp,coeff_C,if_neg (by omega),sub_zero] at h
    exact h
  · intro a d ha hh
    have hd := Nat.mul_le_mul_right (2*t) hh
    rw [heq,show 2*i*δ*(2*t)=i*(δ*(4*t)) by ring] at hd
    have h := Nat.le_of_mul_le_mul_left hd hip
    have hl : (e+d)*(4*t)+a*x ≤ p*(k+1)*(4*t) := by
      have hδ : e+δ=p*(k+1) := by dsimp only [δ];omega
      rw [← hδ,add_mul,add_mul];omega
    have hdiv := hw.liftBound (by omega) hx a (e+d) (Nat.lt_succ_of_le hl)
    have hu' := (separate p k e t x c s f w H ht hx hw' hu hw a (e+d) ha (by omega)).1.mp hdiv
    rw [add_assoc,pow_add,mul_dvd_mul_iff_left (by positivity : (3:ℤ)^e ≠ 0)] at hu'
    exact hu'

set_option maxHeartbeats 800000 in
private lemma shape (p k n : ℕ) (c : ℤ) (s f w a b : ℤ[X])
    (hc : ¬ (3:ℤ) ∣ c) (hs0 : (3:ℤ)^(p+1) ∣ s.eval 0-4*3^p*c)
    (hw' : w=3^(2*n+1)*f-s^(k+1))
    (hw0 : (3:ℤ)^(p*(k+1)+1) ∣ w.eval 0) :
    let m := p*(k+1)
    let δ := m-(2*n+1)
    let z := s^(k+1)
    (z+w)*a^2 + (z-w)*b^2 =
      2*3^(2*n+1)*((s^k)^3*(16*(3*X+4)*(3^p*C c)^3-s^3)-3*z*w^2) →
    2 ≤ p ∧ 2*n+1 < m ∧
    (∃ i v r u : ℕ, 2 ≤ v ∧ v ≤ p ∧ 2 ≤ i ∧ i ≤ 2*v ∧ (i=2 → Even v) ∧
      1 ≤ u ∧ u ≤ δ ∧ 1 ≤ r ∧ r ≤ 2*u ∧
      4*i*u < 2*r*(2*v+1) ∧ 2*r*(2*v+1) ≤ 4*i*u+i ∧
      (3:ℤ)^(p-v) ∣ s.coeff i ∧ ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i ∧
      (3:ℤ)^(δ-u) ∣ f.coeff r ∧ ¬ (3:ℤ)^(δ-u+1) ∣ f.coeff r ∧
      (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) < i*(2*p+1) → (3:ℤ)^(d+1) ∣ s.coeff a) ∧
      (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) ≤ 2*i*δ → (3:ℤ)^(d+1) ∣ f.coeff a)) := by
  intro m δ z he
  let S := s-3^p*C c
  let t := (S.natDegree+w.natDegree+1).factorial
  have ht : 0 < t := Nat.factorial_pos _
  have hall : ∀ i : ℕ, 0 < i → i ≤ w.natDegree → i ∣ t :=
    fun i hi h => Nat.dvd_factorial hi (by omega)
  obtain ⟨x,H,hx,hs,hu,hit⟩ := edge S p t (2*t) (p*(4*t)+2*t) ht (by omega)
    (origin p c s hs0) (by rw [Nat.succ_mul p];omega)
    (dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_left _ _))
    (fun i hi h => Nat.dvd_factorial hi (by omega))
  have hw := liftW p k n t x c s w a b ht hx hc hs hall hw0 he
  obtain ⟨r,j,hlo,hhi,hnd⟩ := band p k n t x c s w a b H ht hx hc hs hu hit hall hw0 he
  obtain ⟨hxt,hr,hjm,hru⟩ := strictSlope _ _ _ _ _ ht hx hlo hhi
  obtain ⟨hd,hj⟩ := separate p k (2*n+1) t x c s f w H ht (by omega) hw' hu hw r j hr hhi
  obtain ⟨hej,hf1,hf2⟩ := extractF _ j _ _ hjm hj (mt hd.mpr hnd)
  let u := m-j
  have hm : m=j+u := by dsimp only [u,m];omega
  have hml : p*(k+1)*(4*t)=j*(4*t)+u*(4*t) := by rw [← add_mul,← hm]
  rw [hml] at hlo hhi
  have hl : u*(4*t) < r*x := by omega
  have hh : r*x ≤ u*(4*t)+t := by omega
  have hn := hit.resolve_left (ne_of_gt hxt)
  obtain ⟨i,v,hi,hiv,hvp,hdeg,hix,hs1,hs2⟩ :=
    corner p t x r u c s H ht hxt hu hn hl hh
  have hev : i=2 → Even v := by
    intro hi2
    apply Nat.not_odd_iff_even.mp
    intro hodd
    have hxt' : x=(2*v+1)*t := by
      rw [hi2,show (2*v+1)*(2*t)=2*((2*v+1)*t) by ring] at hix
      omega
    subst x
    exact noOdd p k n t v c s w a b H ht hc hu hn hdeg hw hodd he
  have hv : 2 ≤ v := by
    by_contra! h
    obtain ⟨b,hb⟩ := hev (by omega)
    omega
  obtain ⟨hlt,hle⟩ := strip t x i r v u ht (by omega) hix hl hh
  refine ⟨by omega,by omega,i,v,r,u,hv,hvp,hi,hiv,hev,by omega,by dsimp [δ];omega,
    hr,hru,hlt,hle,hs1,hs2,hf1,hf2,?_⟩
  exact support p k (2*n+1) t x i v c s f w H (by omega) ht (by omega) (by omega)
    hix hw' hs hu hw

-- Reduction modulo three and the two factorizations.

private noncomputable abbrev red (f : ℤ[X]) := f.map (Int.castRingHom (ZMod 3))

private lemma redNonzero (a : ℤ[X]) (ha : ¬ 3 ∣ a) : red a ≠ 0 := by
  intro e
  apply ha
  rw [show (3:ℤ[X])=C (3:ℤ) by simp,C_dvd_iff_dvd_coeff]
  intro i
  have h := congrArg (fun p : R => p.coeff i) e
  change (a.map _).coeff i=(0:R).coeff i at h
  rw [coeff_map,coeff_zero,Int.coe_castRingHom] at h
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h

private lemma redForm (p k n : ℕ) (c : ℤ) (s f a b : ℤ[X]) :
    let z := s^(k+1)
    let w := 3^(2*n+1)*f-z
    let g := z-w
    f*a^2+3*g*b^2=32*(3*X+4)*(s^k*(3^p*C c))^3-(3^(2*n+1)*f)^3-g^3 →
    0 < p → red f*(red a)^2=((red s)^(k+1))^3 := by
  intro z w g he hp
  have h := congrArg red he
  have h3 : (3:R)=0 := by simpa only [map_ofNat,map_zero] using congrArg C (show (3:K)=0 by decide)
  have h2 : (2:R)= -1 := by simpa only [map_ofNat,map_one,map_neg] using congrArg C (show (2:K)= -1 by decide)
  have hneg (s : R) : (-s)^3 = -(s^3) := by ring
  dsimp only [red,g,w,z] at h ⊢
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_ofNat,h3,zero_pow (by omega : p≠0),zero_pow (by omega : 2*n+1≠0),
    zero_mul,mul_zero,zero_pow (by decide : 3≠0),add_zero,zero_sub,sub_zero,sub_neg_eq_add,← two_mul,h2,
    neg_one_mul,hneg,zero_add] at h
  exact h

private lemma squareOf (f a z : R) (ha : a ≠ 0) (he : f*a^2=z^2) : IsSquare f := by
  obtain ⟨i,j,hi,hj,hg⟩ := extract_gcd a z
  let g := gcd a z
  change a=g*i at hi
  change z=g*j at hj
  have hgi : g ≠ 0 ∧ i ≠ 0 := mul_ne_zero_iff.mp (by rw [← hi];exact ha)
  have h : f*i^2=j^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hgi.1)
    rw [hi,hj] at he
    linear_combination he
  have hcop : IsRelPrime i j := fun _ hx hy => isUnit_of_dvd_unit (dvd_gcd hx hy) hg
  have hdiv : i ∣ j^2 := by rw [← h];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hu := hcop.isCoprime.pow_right.isUnit_of_dvd hdiv
  obtain ⟨r,hr⟩ := (hu.dvd : i ∣ j)
  exact ⟨r,mul_right_cancel₀ (pow_ne_zero 2 hgi.2) (by rw [hr] at h;linear_combination h)⟩

private lemma factored (k n : ℕ) (s D f a b : ℤ[X]) :
    let z := s^(k+1)
    let w := 3^(2*n+1)*f-z
    let g := z-w
    let B := 3^(n+1)*b
    f*a^2+3*g*b^2=32*(3*X+4)*(s^k*D)^3-(3^(2*n+1)*f)^3-g^3 →
    f*(a-B)*(a+B)=32*(3*X+4)*(s^k*D)^3-2*z*(z^2+3*w^2+3*b^2) := by
  intro z w g B he
  have hb : B^2=3^(2*n+1)*3*b^2 := by
    dsimp only [B]
    rw [mul_pow,← pow_mul,show (n+1)*2=2*n+1+1 by omega,pow_succ _ (2*n+1)]
  rw [show f*(a-B)*(a+B)=f*(a^2-B^2) by ring,hb]
  dsimp only [g,w] at he ⊢
  linear_combination he

private lemma factorLarge (k : ℕ) (hk : 0 < k) (s D v : ℤ[X]) :
    32*(3*X+4)*(s^k*D)^3-2*s^(k+1)*v =
    2*s^(k+1)*(16*(3*X+4)*s^(2*k-1)*D^3-v) := by
  rw [mul_pow,← pow_mul,show k*3=k+1+(2*k-1) by omega,pow_add]
  ring

end OddWeights
open OddWeights

-- At power one the factors have prescribed product modulo s.

def H1 : Prop := ∀ (p n : ℕ) (c : ℤ) (s f a b : ℤ[X]),
    let m := p
    let δ := m-(2*n+1)
    let z := s
    let w := 3^(2*n+1)*f-z
    let B := 3^(n+1)*b
    2 ≤ p → 2*n+1 < m → ¬ (3:ℤ) ∣ c →
    ¬ 3 ∣ s → ¬ 3 ∣ f → ¬ 3 ∣ (z-w) → ¬ 3 ∣ a →
    (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c →
    (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) →
    ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
      (3:ℤ)^(m+1) ∣ w.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (val:ℚ)) ∧
      (3:ℤ)^((n+1+m)+1) ∣ a.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
      (3:ℤ)^(m+1) ∣ b.eval 0) →
    (∃ i v r u : ℕ, 2 ≤ v ∧ v ≤ p ∧ 2 ≤ i ∧ i ≤ 2*v ∧ (i=2 → Even v) ∧
      1 ≤ u ∧ u ≤ δ ∧ 1 ≤ r ∧ r ≤ 2*u ∧
      4*i*u < 2*r*(2*v+1) ∧ 2*r*(2*v+1) ≤ 4*i*u+i ∧
      (3:ℤ)^(p-v) ∣ s.coeff i ∧ ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i ∧
      (3:ℤ)^(δ-u) ∣ f.coeff r ∧ ¬ (3:ℤ)^(δ-u+1) ∣ f.coeff r ∧
      (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) < i*(2*p+1) → (3:ℤ)^(d+1) ∣ s.coeff a) ∧
      (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) ≤ 2*i*δ → (3:ℤ)^(d+1) ∣ f.coeff a)) →
    IsSquare (f.map (Int.castRingHom (ZMod 3)) * s.map (Int.castRingHom (ZMod 3))) →
    f*(a-B)*(a+B) ≠ 32*(3*X+4)*(3^p*C c)^3-2*z*(z^2+3*w^2+3*b^2)

-- At even powers f is a square modulo three and s^(k+1) divides the product.

def H2 : Prop := ∀ (p k n : ℕ) (c : ℤ) (s f a b : ℤ[X]),
    let m := p*(k+1)
    let δ := m-(2*n+1)
    let z := s^(k+1)
    let w := 3^(2*n+1)*f-z
    let B := 3^(n+1)*b
    2 ≤ p → 0 < k → (∃ j : ℕ, k+1=2^(j+1)) → 2*n+1 < m → ¬ (3:ℤ) ∣ c →
    ¬ 3 ∣ s → ¬ 3 ∣ f → ¬ 3 ∣ (z-w) → ¬ 3 ∣ a →
    (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c →
    (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) →
    ((∀ j : ℕ, ∃ val : ℤ, w.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
      (3:ℤ)^(m+1) ∣ w.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, a.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(n+1+m) * (val:ℚ)) ∧
      (3:ℤ)^((n+1+m)+1) ∣ a.eval 0) →
    ((∀ j : ℕ, ∃ val : ℤ, b.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (val:ℚ)) ∧
      (3:ℤ)^(m+1) ∣ b.eval 0) →
    (∃ i v r u : ℕ, 2 ≤ v ∧ v ≤ p ∧ 2 ≤ i ∧ i ≤ 2*v ∧ (i=2 → Even v) ∧
      1 ≤ u ∧ u ≤ δ ∧ 1 ≤ r ∧ r ≤ 2*u ∧
      4*i*u < 2*r*(2*v+1) ∧ 2*r*(2*v+1) ≤ 4*i*u+i ∧
      (3:ℤ)^(p-v) ∣ s.coeff i ∧ ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i ∧
      (3:ℤ)^(δ-u) ∣ f.coeff r ∧ ¬ (3:ℤ)^(δ-u+1) ∣ f.coeff r ∧
      (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) < i*(2*p+1) → (3:ℤ)^(d+1) ∣ s.coeff a) ∧
      (∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) ≤ 2*i*δ → (3:ℤ)^(d+1) ∣ f.coeff a)) →
    IsSquare (f.map (Int.castRingHom (ZMod 3))) →
    f*(a-B)*(a+B) ≠ 2*z*(16*(3*X+4)*s^(2*k-1)*(3^p*C c)^3-(z^2+3*w^2+3*b^2))

theorem main : H1 → H2 → OMA.R_mo_446494_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 p k n c s f a b m z w g t hp _ _ hc hs hf hg ha hs0 hk hsg hwg hag hbg he
  have h := restored k n s (3^p*C c) f a b he
  obtain ⟨hp2,he',hshape⟩ := shape p k n c s f w a (3^(n+1)*b) hc hs0 rfl hwg.2 h
  have hfa := redForm p k n c s f a b he hp
  have hpr := factored k n s (3^p*C c) f a b he
  have ha' := redNonzero a ha
  by_cases h0 : k=0
  · subst k
    dsimp only [g,w,z,m] at hg hwg hag hbg
    simp only [Nat.zero_add,mul_one,pow_one,pow_zero,one_mul] at hg hwg hag hbg hshape he' hpr hfa
    have hsq := squareOf (red f*red s) (red a) ((red s)^2) ha' (by linear_combination red s*hfa)
    exact h1 p n c s f a b hp2 he' hc hs hf hg ha hs0 hsg hwg hag hbg hshape hsq hpr
  · have hkp : 0 < k := Nat.pos_of_ne_zero h0
    obtain ⟨j,hj⟩ := hk
    cases j with
    | zero => rw [pow_zero] at hj;omega
    | succ j =>
      have hsq := squareOf (red f) (red a) ((red s)^(2^j*3)) ha' (by
        rw [hfa,hj,pow_succ 2 j,← pow_mul,← pow_mul,show 2^j*2*3=2^j*3*2 by ring])
      rw [factorLarge k hkp] at hpr
      exact h2 p k n c s f a b hp2 hkp ⟨j,hj⟩ he' hc hs hf hg ha hs0 hsg hwg hag hbg hshape hsq hpr
end OMA.R_mo_446494_R3_H2_R1_H2_R1_H2_R1
