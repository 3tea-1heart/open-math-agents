import OMAReductions.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-446494.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step mo-446494.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

/-
For a maximal ratio r/i, stretch by a power of a root of 3 and
compare the surviving coefficients. The central term must tie with
an outer term, and i and r have a common divisor. At m = 4 the
ratio is forced to be 2. Reduction over the dual numbers at a cube
root of 3 then gives two incompatible conditions. The finite part
checks the residues in the kernel. The functional on coefficients
8, 11 and 17 kills every possible first correction to an outer term.

Remove common powers of 3. Newton division on three progressions
bounds the multiplicities of the primitive arm modulo 3. Interpolation
on the thirds grid then rules out degree below 39 and gives a
factorial condition depending on the remaining exponent.

At infinity, subtract the leading multiples of the centre. The
three remaining degrees have sum at least d. A unique largest one
forces the corresponding partial derivative of the cubic to vanish
on its leading vector. At most one of the two remaining derivatives
can vanish, so one can eliminate an arm with nonzero derivative.

The upper half of the quartic in H1 determines a candidate by exact
division. The remaining test asks for a sign obstruction or a mismatch
below degree 2d. When the affine factor is shared, cancel it first.
This gives the norm in H2 with nonsquare discriminant at zero.
The two coefficient tests are the open parts of this reduction.
-/

namespace OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Polynomial Finset

/-- A finite coefficient test for three polynomials. The leading square root
    is chosen positive. The recursion works down from degree n and only
    reads coefficients of B in degrees n through 2*n. -/
def H1 : Prop :=
  ∀ (m : ℕ) (c : ℤ) (z u v : ℤ[X]),
    let d := z.natDegree
    let G := fun f : ℤ[X] =>
      ((∀ j : ℕ, ∃ t : ℤ, f.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (t:ℚ)) ∧
       ∀ j : ℕ, (3:ℤ)^(m+1) ∣ f.eval (3*(j:ℤ))) ∧
      f.natDegree=d ∧ (2*z.leadingCoeff)^2 < f.leadingCoeff^2
    let tail := fun f : ℤ[X] => (C z.leadingCoeff*f-C f.leadingCoeff*z).natDegree
    let bound := fun (i r h : ℕ) (f : ℤ[X]) =>
      ∀ j : ℕ, 0 < j → ∃ l : ℕ, (3:ℤ)^l ∣ f.coeff j ∧ 3*i*m+i*h ≤ r*j+3*i*l
    5 ≤ m → 39 ≤ d → ¬ (3:ℤ) ∣ c → 3 ∣ z →
    (∃ j : ℕ, 5 ≤ j ∧ j ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(j+1)/2) ∣ z.coeff j) →
    (∀ j : ℕ, ∃ a : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (a:ℚ) ∧
      (3:ℤ) ∣ a - ((j:ℤ)+4)*c) →
    (∀ j : ℕ, (3:ℤ)^(m+2) ∣ z.eval (3*(j:ℤ))-3^m*((4+3*(j:ℤ))*c)) →
    G u → G v → ¬ 3 ∣ u →
    ¬ ((3*X+4) ∣ z ∧ ((3*X+4) ∣ u ∨ (3*X+4) ∣ v)) →
    (∃ i j : ℕ, (3:ℤ)^m ∣ 3^i*(i.factorial:ℤ) ∧ (3:ℤ)^(m+1) ∣ 3^j*(j.factorial:ℤ) ∧
      (3:ℤ)^(m+(j+i+i)) ∣ (d.factorial:ℤ)) →
    (∃ i r : ℕ, 0 < i ∧ 3*i < 2*r ∧ ¬ i.Coprime r ∧
      (∃ k ≤ m, (3:ℤ)^k ∣ z.coeff i ∧ ¬ (3:ℤ)^(k+1) ∣ z.coeff i ∧ r=3*(m-k)+1) ∧
      bound i r 1 z ∧ bound i r 0 u ∧ bound i r 0 v) →
    d ≤ tail u+tail v+max (tail u) (tail v) →
    let n := d+d
    let B := (3*u*v)^2-12*z^2*(4*z^2+3*(u^2+v^2))
    let r := Int.sqrt (B.coeff (n+n))
    let Q := Nat.rec (motive:=fun _ => ℤ[X]) (C r*X^n)
      (fun k q => let j := n-(k+1)
                  q+C ((B-q^2).coeff (n+j)/(2*r))*X^j) n
    0 < B.coeff (n+n) → IsSquare (B.coeff (n+n)) → (Q^2-B).natDegree < n →
    (¬ (6*z ∣ Q-3*u*v ∨ 6*z ∣ Q+3*u*v)) ∨
    ∃ i : ℕ, i<n ∧ (Q^2-B).coeff i ≠ (768*z*C (((3:ℤ)^m*c)^3)*(3*X+4)).coeff i

/-- When L divides the centre and a retained arm, cancel L before
    completing the square. Only the two possible square roots of a
    prescribed norm polynomial need to be tested. -/
def H2 : Prop :=
  ∀ (m : ℕ) (c : ℤ) (s a v : ℤ[X]),
    let L : ℤ[X] := 3*X+4
    let z := L*s
    let u := L*a
    let d := z.natDegree
    let G := fun f : ℤ[X] =>
      ((∀ j : ℕ, ∃ t : ℤ, f.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (t:ℚ)) ∧
       ∀ j : ℕ, (3:ℤ)^(m+1) ∣ f.eval (3*(j:ℤ))) ∧
      f.natDegree=d ∧ (2*z.leadingCoeff)^2 < f.leadingCoeff^2
    let tail := fun f : ℤ[X] => (C z.leadingCoeff*f-C f.leadingCoeff*z).natDegree
    let bound := fun (i r h : ℕ) (f : ℤ[X]) =>
      ∀ j : ℕ, 0 < j → ∃ l : ℕ, (3:ℤ)^l ∣ f.coeff j ∧ 3*i*m+i*h ≤ r*j+3*i*l
    5 ≤ m → 39 ≤ d → ¬ (3:ℤ) ∣ c → 3 ∣ z →
    (∃ j : ℕ, 5 ≤ j ∧ j ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(j+1)/2) ∣ z.coeff j) →
    (∀ j : ℕ, ∃ t : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (t:ℚ) ∧
      (3:ℤ) ∣ t - ((j:ℤ)+4)*c) →
    (∀ j : ℕ, (3:ℤ)^(m+2) ∣ z.eval (3*(j:ℤ))-3^m*((4+3*(j:ℤ))*c)) →
    G u → G v → (¬ 3 ∣ u ∨ ¬ 3 ∣ v) →
    (∃ i j : ℕ, (3:ℤ)^m ∣ 3^i*(i.factorial:ℤ) ∧ (3:ℤ)^(m+1) ∣ 3^j*(j.factorial:ℤ) ∧
      (3:ℤ)^(m+(j+i+i)) ∣ (d.factorial:ℤ)) →
    (∃ i r : ℕ, 0 < i ∧ 3*i < 2*r ∧ ¬ i.Coprime r ∧
      (∃ k ≤ m, (3:ℤ)^k ∣ z.coeff i ∧ ¬ (3:ℤ)^(k+1) ∣ z.coeff i ∧ r=3*(m-k)+1) ∧
      bound i r 1 z ∧ bound i r 0 u ∧ bound i r 0 v) →
    d ≤ tail u+tail v+max (tail u) (tail v) →
    let D := a^2-4*s^2
    ¬ IsSquare (D.eval 0) →
    ∀ T : ℤ[X], T^2=9*D*v^2+
      12*s*(C (64*((3:ℤ)^m*c)^3)-s*L^2*(4*s^2+3*a^2)) → ¬ (6*s ∣ T-3*a*v)

open Polynomial Finset
open OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1 (regPow regPoly markTrivial mod3Dvd weightedLift stretchedCoeff stretchX stretchC)
namespace Edge

private abbrev K := ZMod 3
private abbrev F := K[X]
private abbrev S (q : ℕ) := AdjoinRoot ((X:ℤ[X])^q-3)

-- Generalize the fifth-root construction from the ancestor to any positive index.
private lemma rootLift {B : Type} [CommRing B] (q : ℕ) (hq : 0 < q) (b : B) (hb : b^q=3) :
    ∃ (π : S q) (e : S q →+* B), π^q=3 ∧ e π=b ∧
      ∀ x y : S q, π*x=π*y → x=y := by
  let f := (X:ℤ[X])^q-3
  have he : eval₂ (Int.castRingHom B) b f=0 := by
    rw [show f=(X:ℤ[X])^q-3 from rfl,eval₂_sub,eval₂_pow,eval₂_X,
      hb,eval₂_ofNat,sub_self]
  refine ⟨AdjoinRoot.root f,AdjoinRoot.lift _ _ he,?_,AdjoinRoot.lift_root he,?_⟩
  · have h := AdjoinRoot.eval₂_root ((X:ℤ[X])^q-3)
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_ofNat,sub_eq_zero] at h
    exact h
  · intro x y h
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← AdjoinRoot.mk_X,← map_mul,← map_mul,AdjoinRoot.mk_eq_mk,← mul_sub] at h
    obtain ⟨g,hg⟩ := h
    have hx : ¬ (X:ℤ[X]) ∣ f := by
      rw [X_dvd_iff,show f=(X:ℤ[X])^q-3 from rfl,coeff_sub,coeff_zero_eq_eval_zero,
        coeff_zero_eq_eval_zero,eval_pow,eval_X,zero_pow hq.ne']
      norm_num
    have hd : (X:ℤ[X]) ∣ f*g := by rw [← hg];exact dvd_mul_right _ _
    obtain ⟨t,rfl⟩ := (prime_X.dvd_or_dvd hd).resolve_left hx
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨t,?_⟩
    apply mul_left_cancel₀ (X_ne_zero (R:=ℤ))
    linear_combination hg

private lemma ramification (q : ℕ) (hq : 0 < q) :
    ∃ (π : S q) (e : S q →+* K), π^q=3 ∧ e π=0 ∧
      ∀ x y : S q, π*x=π*y → x=y :=
  rootLift q hq 0 (by rw [zero_pow hq.ne'];decide)

private lemma boundedOrder (x : ℤ) (N : ℕ) :
    ∃ k ≤ N, (3:ℤ)^k ∣ x ∧ (k=N ∨ ¬ (3:ℤ)^(k+1) ∣ x) := by
  let P := fun i : ℕ => (3:ℤ)^i ∣ x
  let k := Nat.findGreatest P N
  have hl : k ≤ N := Nat.findGreatest_le _
  refine ⟨k,hl,Nat.findGreatest_spec (Nat.zero_le N) (show P 0 by simp [P]),?_⟩
  by_cases h : k=N
  · exact Or.inl h
  · exact Or.inr (fun e => (Nat.not_succ_le_self k)
      (Nat.le_findGreatest (by omega : k+1 ≤ N) (show P (k+1) from e)))

private def vertex (m h : ℕ) (f : ℤ[X]) (j a : ℕ) : Prop :=
  ∃ k ≤ m, (3:ℤ)^k ∣ f.coeff j ∧ ¬ (3:ℤ)^(k+1) ∣ f.coeff j ∧ a = 3*(m-k)+h

private def point (m : ℕ) (z u v w : ℤ[X]) (j a : ℕ) : Prop :=
  0 < j ∧ 3*j < 2*a ∧
   (vertex m 1 z j a ∨ vertex m 0 u j a ∨ vertex m 0 v j a ∨ vertex m 0 w j a)

private lemma hasPoint {m : ℕ} {z : ℤ[X]} (u v w : ℤ[X])
    (hb : ∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(i+1)/2) ∣ z.coeff i) :
    ∃ j a, point m z u v w j a := by
  obtain ⟨i,hi,hu,h⟩ := hb
  obtain ⟨k,hk,hd,hm⟩ := boundedOrder (z.coeff i) (m+1)
  have ht : k < m+1-(i+1)/2 := by
    by_contra! hle
    exact h (dvd_trans (pow_dvd_pow _ hle) hd)
  exact ⟨i,3*(m-k)+1,by omega,by omega,Or.inl ⟨k,by omega,hd,hm.resolve_left (by omega),rfl⟩⟩

variable {m d a j h : ℕ} {z u v w : ℤ[X]}

private lemma pointBound (hp : point m z u v w j a) : j ≤ 2*m ∧ a ≤ 3*m+1 := by
  obtain ⟨hj,he,hp⟩ := hp
  rcases hp with ⟨k,hk,_,_,e⟩|⟨k,hk,_,_,e⟩|⟨k,hk,_,_,e⟩|⟨k,hk,_,_,e⟩ <;> omega

private lemma maximal (hp : ∃ j a, point m z u v w j a) :
    ∃ d a, point m z u v w d a ∧
      ∀ i r, point m z u v w i r → r*d ≤ a*i := by
  classical
  let T := ((range (2*m+1)) ×ˢ (range (3*m+2))).filter (fun p => point m z u v w p.1 p.2)
  have iffT (i r : ℕ) : (i,r) ∈ T ↔ point m z u v w i r := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · intro h
      have := pointBound h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h⟩
  obtain ⟨j,b,h⟩ := hp
  obtain ⟨⟨d,a⟩,hm,hmax⟩ := exists_max_image T (fun p => (p.2:ℚ)/p.1) ⟨(j,b),(iffT j b).mpr h⟩
  have hp := (iffT d a).mp hm
  refine ⟨d,a,hp,?_⟩
  intro i r hi
  have hq : (r:ℚ)/i ≤ (a:ℚ)/d := hmax (i,r) ((iffT i r).mpr hi)
  have hi' := hi.1
  have hd := hp.1
  have hl := (div_le_div_iff₀ (by positivity : (0:ℚ) < i) (by positivity : (0:ℚ) < d)).mp hq
  exact_mod_cast hl

private def under (m d a h : ℕ) (f : ℤ[X]) : Prop :=
  ∀ i : ℕ, 0 < i → ∃ l : ℕ, (3:ℤ)^l ∣ f.coeff i ∧
    3*d*m+d*h ≤ a*i+3*d*l

private lemma lowerWeight (_hd : 0 < d) (ha : 3*d < 2*a) (hh : h ≤ 1)
    (f : ℤ[X]) (ht : ∀ i r, 0 < i → 3*i < 2*r → vertex m h f i r → r*d ≤ a*i) :
    under m d a h f := by
  intro i hi
  obtain ⟨l,hl,hl',hs⟩ := boundedOrder (f.coeff i) (m+1)
  refine ⟨l,hl',?_⟩
  by_cases hs' : l=m+1
  · subst l
    have h1 : d*h ≤ d := by simpa using Nat.mul_le_mul_left d hh
    nlinarith only [h1,Nat.zero_le (a*i),_hd]
  have h₀ : l ≤ m := by omega
  have h' := hs.resolve_left hs'
  let r := 3*(m-l)+h
  have hm : r*d ≤ a*i := by
    by_cases hh' : 3*i < 2*r
    · exact ht i r hi hh' ⟨l,h₀,hl',h',rfl⟩
    · nlinarith only [Nat.mul_le_mul_right d (le_of_not_gt hh'),Nat.mul_le_mul_right i ha.le]
  have hr : r + 3*l = 3*m + h := by unfold r;omega
  have ht' := congrArg (fun k => k*d) hr
  nlinarith only [hm,ht']


private def surface (m d a h : ℕ) (f : ℤ[X]) (g : F) : Prop :=
  (∀ i : ℕ, g.coeff i ≠ 0 → 0 < i ∧ ∃ l : ℕ, 3*d*m+d*h = a*i+3*d*l ∧
       (3:ℤ)^l ∣ f.coeff i ∧ ¬ (3:ℤ)^(l+1) ∣ f.coeff i) ∧
  (∀ i r : ℕ, 0 < i → vertex m h f i r → r*d=a*i → g.coeff i ≠ 0)

section
variable {R : Type} [CommRing R]
variable (π : R) (e : R →+* K)
variable (reg : ∀ x y : R, π*x=π*y → x=y)
variable (he : e π=0) (hq : π^(3*d)=3)

private noncomputable def scale (y : R) : ℤ[X] →+* R[X] :=
  eval₂RingHom (Int.castRingHom R[X]) (C y*X)

include reg he in
private lemma strip {i j : ℕ} {t y : R} (h : π^i*t=π^j*y) (hle : i ≤ j) :
    e t ≠ 0 ↔ i=j ∧ e y ≠ 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add,mul_assoc] at h
  have h' := regPow π reg i h
  cases s with
  | zero => simp [h']
  | succ s => simp [h',map_mul,map_pow,he]

include reg he hq in
private lemma face (hd : 0 < d) (hh : h ≤ 1)
    (f : ℤ[X]) (c : ℤ) (H : R[X])
    (hf : under m d a h f) (h0 : (3:ℤ)^(m+1) ∣ f.eval 0-3^m*c)
    (hh' : scale (π^a) f=3^m*((c:R[X])+C π^(d*h)*H)) :
    surface m d a h f (H.map e) := by
  have iden (i : ℕ) :
      π^(3*d*m+d*h)*H.coeff i = π^(a*i) * (f.coeff i : R) -
        (3:R)^m*(if i=0 then (c:R) else 0) := by
    have h' := congrArg (fun g : R[X] => g.coeff i) hh'
    have he' : (scale (π^a) f).coeff i=(π^a)^i*(f.coeff i:R) :=
      stretchedCoeff (π^a) f i
    change (scale (π^a) f).coeff i=(3^m*((c:R[X])+C π^(d*h)*H)).coeff i at h'
    rw [he',← pow_mul,← map_ofNat (C : R →+* R[X]) 3,← map_pow,coeff_C_mul,
      coeff_add,show (c:R[X])=C (c:R) by simp,coeff_C,← map_pow,coeff_C_mul] at h'
    rw [pow_add,pow_mul π (3*d) m,hq]
    linear_combination -h'
  have eq (i l : ℕ) (hi : 0 < i) (x : ℤ) (hx : f.coeff i=3^l*x) :
      π^(3*d*m+d*h)*H.coeff i=π^(a*i+3*d*l)*(x:R) := by
    rw [iden i,if_neg hi.ne',mul_zero,sub_zero,hx,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,← hq,← pow_mul,← mul_assoc,← pow_add]
  constructor
  · intro i hi
    rw [coeff_map] at hi
    have hip : 0 < i := by
      by_contra! ht
      obtain rfl := Nat.eq_zero_of_le_zero ht
      obtain ⟨x,hx⟩ := h0
      have h' := congrArg (fun z : ℤ => (z:R)) hx
      push_cast at h'
      have hz := iden 0
      rw [mul_zero,pow_zero,one_mul,if_pos rfl,coeff_zero_eq_eval_zero f,h',← hq,← pow_mul] at hz
      have hb : d*h ≤ d := by simpa using Nat.mul_le_mul_left d hh
      have hlt : 3*d*m+d*h < 3*d*(m+1) := by nlinarith
      exact hlt.ne ((strip π e reg he hz hlt.le).mp hi).1
    obtain ⟨l,⟨x,hx⟩,hl⟩ := hf i hip
    obtain ⟨heq,hn⟩ := (strip π e reg he (eq i l hip x hx) hl).mp hi
    rw [map_intCast] at hn
    refine ⟨hip,l,heq,⟨x,hx⟩,?_⟩
    rintro ⟨b,hb⟩
    rw [hx,pow_succ,mul_assoc] at hb
    exact hn ((mod3Dvd x).mp ⟨b,mul_left_cancel₀ (by positivity : (3:ℤ)^l ≠ 0) hb⟩)
  · rintro i r hip ⟨l,hl,⟨x,hx⟩,hb,hr⟩ hd'
    have hr' : r + 3*l=3*m+h := by omega
    have h' : 3*d*m+d*h=a*i+3*d*l := by
      nlinarith only [hd',congrArg (fun t => t*d) hr']
    rw [coeff_map]
    apply (strip π e reg he (eq i l hip x hx) h'.le).mpr
    refine ⟨h',?_⟩
    rw [map_intCast]
    intro hz
    obtain ⟨b,hb'⟩ := (mod3Dvd x).mpr hz
    exact hb ⟨b,by rw [hx,hb',pow_succ,mul_assoc]⟩

include reg hq in
private lemma scaleLaw {c : ℤ} {H U V W : R[X]}
    (hz : scale (π^a) z=3^m*((c:R[X])+C π^d*H))
    (hu : scale (π^a) u=3^m*U) (hv : scale (π^a) v=3^m*V)
    (hw : scale (π^a) w=3^m*W)
    (hl : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^m*c)^3)*(3*X+4)) :
    ((c:R[X])+C π^d*H)*(U^2+V^2+W^2)+U*V*W+
      4*((c:R[X])^2*C π^d*H+(c:R[X])*(C π^d*H)^2+H^3)
      = 84*(c:R[X])^3+64*(c:R[X])^3*C π^a*X := by
  have hh := congrArg (scale (π^a)) hl
  have hx : scale (π^a) X=C π^a*X := by rw [← map_pow];exact stretchX _
  have hK : scale (π^a) (C (64*((3:ℤ)^m*c)^3))=(64*((3:R[X])^m*c)^3) := by
    rw [show scale (π^a) (C (64*((3:ℤ)^m*c)^3))=(((64*((3:ℤ)^m*c)^3:ℤ)):R[X]) from
      stretchC _ _]
    push_cast
    rfl
  rw [map_add,map_mul,hz,map_add,map_mul,map_ofNat,map_pow,hz,map_mul,map_ofNat,
    map_add,map_add,map_pow,hu,map_pow,hv,map_pow,hw,map_mul,map_ofNat,map_mul,map_mul,hu,hv,hw,
    map_mul,hK,map_add,map_mul,map_ofNat,hx,map_ofNat] at hh
  have hp : (C π : R[X])^(3*d)=3 := by rw [← map_pow,hq,map_ofNat]
  have ht : ((C π:R[X])^d)^3=3 := by rw [← pow_mul,mul_comm d,hp]
  apply regPoly π reg (3*d)
  rw [hp]
  apply regPoly π reg ((3*d)*(m*3))
  rw [pow_mul,hp,pow_mul]
  linear_combination hh - 4*(3^m:R[X])^3*H^3*ht


include reg he hq in
private lemma reduceLaw {c : ℤ} {H U V W : R[X]}
    (hd : 0 < d) (ha : 0 < a)
    (hz : scale (π^a) z=3^m*((c:R[X])+C π^d*H))
    (hu : scale (π^a) u=3^m*U) (hv : scale (π^a) v=3^m*V)
    (hw : scale (π^a) w=3^m*W)
    (hl : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^m*c)^3)*(3*X+4)) :
    C (c:K)*((U.map e)^2+(V.map e)^2+(W.map e)^2)+U.map e*V.map e*W.map e+
      (H.map e)^3=0 := by
  have ht := scaleLaw π reg hq hz hu hv hw hl
  have h := congrArg (mapRingHom e) ht
  have hp : mapRingHom e (C π)=0 := by change (C π).map _ = _;rw [map_C,he,map_zero]
  have h4 : (4:F)=1 := by rw [← map_ofNat (C : K →+* F) 4,show (4:K)=1 by decide,map_one]
  have h84 : (84:F)=0 := by rw [← map_ofNat (C : K →+* F) 84,show (84:K)=0 by decide,map_zero]
  rw [show C (c:K)=(c:F) by simp]
  simp only [map_add,map_mul,map_pow,map_ofNat,map_intCast,hp,h4,h84,zero_pow hd.ne',
    zero_pow ha.ne',zero_mul,one_mul,mul_zero,add_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] at h
  exact h

include reg he hq in
private lemma outer (hd : 0 < d) (f : ℤ[X]) (h : under m d a 0 f)
    (h0 : (3:ℤ)^(m+1) ∣ f.eval 0) :
    ∃ U : R[X], scale (π^a) f=3^m*U ∧ surface m d a 0 f (U.map e) := by
  have hc : (3:ℤ)^(m+1) ∣ f.eval 0-3^m*0 := by simpa
  obtain ⟨U,hU⟩ := weightedLift π (3*d) a (d*0) m f 0 hq (by omega) hc h
  have hsf := face π e reg he hq hd (by decide : 0 ≤ 1) f 0 U h hc hU
  refine ⟨U,?_,hsf⟩
  simp only [Int.cast_zero,mul_zero,pow_zero,one_mul,zero_add] at hU
  exact hU

end

private lemma vanishes {f : ℤ[X]} {g : F} (hs : surface m d a h f g) : g.eval 0=0 := by
  rw [← coeff_zero_eq_eval_zero]
  by_contra hn
  exact (lt_irrefl 0) (hs.1 _ hn).1

private lemma nonzero {H U V W : F} {c : ℤ} (hc : ¬ (3:ℤ) ∣ c)
    (hp : point m z u v w d a)
    (hz : surface m d a 1 z H) (hu : surface m d a 0 u U)
    (hv : surface m d a 0 v V) (hw : surface m d a 0 w W)
    (hl : C (c:K)*(U^2+V^2+W^2)+U*V*W+H^3=0) :
    H ≠ 0 := by
  intro he
  rw [he,zero_pow (by decide : 3 ≠ 0),add_zero] at hl
  obtain ⟨su,sv,sw⟩ := markTrivial _ _ _ _ _ (mt (mod3Dvd c).mpr hc)
    (vanishes hu) (vanishes hv) (vanishes hw) le_rfl hl
  have hd := hp.1
  rcases hp.2.2 with h|h|h|h
  · exact hz.2 d a hd h rfl (by simp [he])
  · exact hu.2 d a hd h rfl (by simp [su])
  · exact hv.2 d a hd h rfl (by simp [sv])
  · exact hw.2 d a hd h rfl (by simp [sw])

private lemma residue {c : ℤ} (hc : ¬ (3:ℤ) ∣ c)
    (hp : point m z u v w d a)
    (ht : ∀ i r, point m z u v w i r → r*d ≤ a*i)
    (hz : (3:ℤ)^(m+1) ∣ z.eval 0-3^m*c)
    (hu : (3:ℤ)^(m+1) ∣ u.eval 0) (hv : (3:ℤ)^(m+1) ∣ v.eval 0)
    (hw : (3:ℤ)^(m+1) ∣ w.eval 0)
    (hl : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^m*c)^3)*(3*X+4)) :
    ∃ H U V W : F, surface m d a 1 z H ∧ surface m d a 0 u U ∧
      surface m d a 0 v V ∧ surface m d a 0 w W ∧ H ≠ 0 ∧
      C (c:K)*(U^2+V^2+W^2)+U*V*W+H^3=0 := by
  have hd := hp.1
  have ha := hp.2.1
  have hs := lowerWeight hd ha le_rfl z (fun i r hi h h' => ht i r ⟨hi,h,Or.inl h'⟩)
  obtain ⟨π,e,hq,he,reg⟩ := ramification (3*d) (by omega)
  obtain ⟨H,hH⟩ := weightedLift π (3*d) a (d*1) m z c hq (by omega) hz hs
  have hH' := face π e reg he hq hd le_rfl z c H hs hz hH
  have us := lowerWeight hd ha (by decide : 0 ≤ 1) u
    (fun i r hi h h' => ht i r ⟨hi,h,Or.inr (Or.inl h')⟩)
  have vs := lowerWeight hd ha (by decide : 0 ≤ 1) v
    (fun i r hi h h' => ht i r ⟨hi,h,Or.inr (Or.inr (Or.inl h'))⟩)
  have ws := lowerWeight hd ha (by decide : 0 ≤ 1) w
    (fun i r hi h h' => ht i r ⟨hi,h,Or.inr (Or.inr (Or.inr h'))⟩)
  obtain ⟨U,hU,hU'⟩ := outer π e reg he hq hd u us hu
  obtain ⟨V,hV,hV'⟩ := outer π e reg he hq hd v vs hv
  obtain ⟨W,hW,hW'⟩ := outer π e reg he hq hd w ws hw
  rw [mul_one] at hH
  have hrel := reduceLaw π e reg he hq hd (by omega : 0 < a) hH hU hV hW hl
  exact ⟨_,_,_,_,hH',hU',hV',hW',nonzero hc hp hH' hU' hV' hW' hrel,hrel⟩

private lemma highCube (i : ℕ) (H : F) (hs : X^(3*i+1) ∣ H^3) :
    X^(i+1) ∣ H := by
  have hp := prime_X (R:=K)
  induction i generalizing H with
  | zero => simpa using hp.dvd_of_dvd_pow (by simpa using hs : X ∣ H^3)
  | succ i ih =>
    obtain ⟨P,rfl⟩ := hp.dvd_of_dvd_pow
      (dvd_trans (dvd_pow_self _ (by omega : 3*(i+1)+1 ≠ 0)) hs)
    rw [mul_pow,show 3*(i+1)+1=3+(3*i+1) by omega,pow_add] at hs
    have h := ih P ((mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hs)
    rw [pow_succ' X (i+1)]
    exact mul_dvd_mul_left _ h

private lemma closePair {H U V W : F} {c : K}
    (hl : C c*(U^2+V^2+W^2)+U*V*W+H^3=0)
    {i : ℕ} (hi : H.coeff i ≠ 0) :
    ∃ j : ℕ, 2*j ≤ 3*i ∧ (U.coeff j ≠ 0 ∨ V.coeff j ≠ 0 ∨ W.coeff j ≠ 0) := by
  by_contra! h
  let b := 3*i/2+1
  have hu : X^b ∣ U := X_pow_dvd_iff.mpr fun j hj => (h j (by dsimp [b] at hj;omega)).1
  have hv : X^b ∣ V := X_pow_dvd_iff.mpr fun j hj => (h j (by dsimp [b] at hj;omega)).2.1
  have hw : X^b ∣ W := X_pow_dvd_iff.mpr fun j hj => (h j (by dsimp [b] at hj;omega)).2.2
  have hd : X^(b*2) ∣ H^3 := by
    rw [pow_mul,show H^3 = -(C c*(U^2+V^2+W^2)+U*V*W) by linear_combination hl]
    apply dvd_neg.mpr
    refine dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_add (pow_dvd_pow_of_dvd hu 2)
      (pow_dvd_pow_of_dvd hv 2)) (pow_dvd_pow_of_dvd hw 2)) _) ?_
    rw [sq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hu hv) _
  have ht : X^(3*i+1) ∣ H^3 :=
    dvd_trans (pow_dvd_pow _ (by dsimp [b];omega)) hd
  exact hi (X_pow_dvd_iff.mp (highCube i H ht) i (by omega))

private lemma recover {H : F} {f : ℤ[X]} (hs : surface m d a h f H)
    (hd : 0 < d) (hh : h ≤ 1) {i : ℕ} (hi : H.coeff i ≠ 0) :
    0 < i ∧ ∃ r, vertex m h f i r ∧ r*d=a*i := by
  obtain ⟨hip,l,he,hl,hn⟩ := hs.1 i hi
  have hu : l ≤ m := by
    by_contra! ht
    have h1 : d*h ≤ d := by simpa using Nat.mul_le_mul_left d hh
    nlinarith only [he,h1,Nat.mul_le_mul_left (3*d) (show m+1 ≤ l from ht),hd,
      Nat.zero_le (a*i)]
  refine ⟨hip,3*(m-l)+h,⟨l,hu,hl,hn,rfl⟩,?_⟩
  have hx := Nat.mul_sub_left_distrib (3*d) m l
  have hy := Nat.mul_le_mul_left (3*d) hu
  nlinarith only [he,show 3*d*(m-l)+3*d*l=3*d*m by omega]

private lemma common {i r j s : ℕ} (hj : 0 < j) (hj' : 2*j ≤ 3*i)
    (hv : vertex m 1 z i r) (hu : vertex m 0 u j s) (he : s*i=r*j) :
    ¬ i.Coprime r ∧ 3 ∣ j := by
  obtain ⟨k,hk,_,_,hr⟩ := hv
  obtain ⟨l,hl,_,_,hs⟩ := hu
  have h3 : Nat.Coprime 3 r := by
    rw [hr,add_comm,mul_comm 3,Nat.coprime_add_mul_right_right];simp
  have h : 3 ∣ r*j := by rw [← he,hs,add_zero]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h' := h3.dvd_of_dvd_mul_left h
  refine ⟨?_,h'⟩
  intro hc
  have hprod : Nat.Coprime (3*i) r := Nat.coprime_mul_iff_left.mpr ⟨h3,hc⟩
  have hmul : 3*i ∣ r*j := by
    rw [← he,hs,add_zero,mul_right_comm 3]
    exact dvd_mul_right _ _
  have := Nat.le_of_dvd hj (hprod.dvd_of_dvd_mul_left hmul)
  omega

private def top (m : ℕ) (z u v w : ℤ[X]) (i r : ℕ) : Prop :=
  point m z u v w i r ∧ vertex m 1 z i r ∧
    ∀ j b, point m z u v w j b → b*i ≤ r*j

private lemma centerTop {i r : ℕ}
    (hp : point m z u v w d a) (ht : ∀ k b, point m z u v w k b → b*d ≤ a*k)
    (hi : 0 < i) (hv : vertex m 1 z i r) (he : r*d=a*i) :
    top m z u v w i r := by
  have hd := hp.1
  have ha := hp.2.1
  have hr : 3*i < 2*r := by
    apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith only [he,Nat.mul_lt_mul_of_pos_right ha hi]
  refine ⟨⟨hi,hr,Or.inl hv⟩,hv,?_⟩
  intro j b h
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [Nat.mul_le_mul_right i (ht j b h),
    congrArg (fun x => x*j) he]

private lemma tie {H U V W : F} {c : K} {i r : ℕ}
    (hd : 0 < d) (hvz : vertex m 1 z i r) (he : r*d=a*i)
    (hu : surface m d a 0 u U) (hv : surface m d a 0 v V) (hw : surface m d a 0 w W)
    (hl : C c*(U^2+V^2+W^2)+U*V*W+H^3=0) (hi : H.coeff i ≠ 0) :
    ¬ i.Coprime r ∧ ∃ j s : ℕ, 0 < j ∧ 3 ∣ j ∧ 2*j ≤ 3*i ∧ s*i=r*j ∧
      (vertex m 0 u j s ∨ vertex m 0 v j s ∨ vertex m 0 w j s) := by
  obtain ⟨j,hj,hq⟩ := closePair hl hi
  have step (f : ℤ[X]) (P : F) (hf : surface m d a 0 f P) (hj0 : P.coeff j ≠ 0) :
      ¬ i.Coprime r ∧ 0 < j ∧ 3 ∣ j ∧ ∃ s, s*i=r*j ∧ vertex m 0 f j s := by
    obtain ⟨hp,s,hs,he'⟩ := recover hf hd (by decide) hj0
    have hm : s*i=r*j := by
      apply Nat.eq_of_mul_eq_mul_left hd
      nlinarith only [congrArg (fun x => x*j) he,congrArg (fun x => x*i) he']
    obtain ⟨hn,h3⟩ := common hp hj hvz hs hm
    exact ⟨hn,hp,h3,s,hm,hs⟩
  rcases hq with h|h|h
  · obtain ⟨hn,hp,h3,s,hm,hs⟩ := step u U hu h
    exact ⟨hn,j,s,hp,h3,hj,hm,Or.inl hs⟩
  · obtain ⟨hn,hp,h3,s,hm,hs⟩ := step v V hv h
    exact ⟨hn,j,s,hp,h3,hj,hm,Or.inr (Or.inl hs)⟩
  · obtain ⟨hn,hp,h3,s,hm,hs⟩ := step w W hw h
    exact ⟨hn,j,s,hp,h3,hj,hm,Or.inr (Or.inr hs)⟩

private lemma forced {c : ℤ} (hc : ¬ (3:ℤ) ∣ c)
    (hb : ∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(i+1)/2) ∣ z.coeff i)
    (hz : (3:ℤ)^(m+1) ∣ z.eval 0-3^m*c)
    (hu : (3:ℤ)^(m+1) ∣ u.eval 0) (hv : (3:ℤ)^(m+1) ∣ v.eval 0)
    (hw : (3:ℤ)^(m+1) ∣ w.eval 0)
    (hl : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^m*c)^3)*(3*X+4)) :
    ∃ i r, top m z u v w i r ∧ ¬ i.Coprime r ∧
       ∃ j s : ℕ, 0 < j ∧ 3 ∣ j ∧ 2*j ≤ 3*i ∧ s*i=r*j ∧
         (vertex m 0 u j s ∨ vertex m 0 v j s ∨ vertex m 0 w j s) := by
  obtain ⟨d,a,hp,ht⟩ := maximal (hasPoint u v w hb)
  obtain ⟨H,U,V,W,hH,hU,hV,hW,hne,hrel⟩ := residue hc hp ht hz hu hv hw hl
  have hi := leadingCoeff_ne_zero.mpr hne
  rw [← coeff_natDegree] at hi
  obtain ⟨hj,r,hr,he⟩ := recover hH hp.1 le_rfl hi
  exact ⟨_,r,centerTop hp ht hj hr he,tie hp.1 hr he hU hV hW hrel hi⟩

private lemma limitFour (i r j s : ℕ) (hi : 0 < i) (hr : 3*i < 2*r)
    (hk : r=1 ∨ r=4 ∨ r=7 ∨ r=10) (hn : ¬ i.Coprime r)
    (hj : 0 < j) (hd : 3 ∣ j) (hj' : 2*j ≤ 3*i)
    (he : s*i=r*j) (hs : s ≤ 12) : r ≤ 2*i := by
  by_contra! ht
  have hi' : i ≤ 4 := by omega
  have hs' : j ≤ 6 := by omega
  interval_cases i <;> rcases hk with rfl|rfl|rfl|rfl <;>
    first | omega | exact hn (by decide)

private lemma topFour {i r j s : ℕ}
    (hz : 3 ∣ z) (hp : top 4 z u v w i r)
    (hn : ¬ i.Coprime r) (hj : 0 < j) (hd : 3 ∣ j) (hj' : 2*j ≤ 3*i)
    (he : s*i=r*j) (ht : vertex 4 0 u j s ∨ vertex 4 0 v j s ∨ vertex 4 0 w j s) :
    (∀ k b, point 4 z u v w k b → b*1 ≤ 2*k) := by
  have hs : s ≤ 12 := by
    rcases ht with ⟨l,hl,_,_,h⟩|⟨l,hl,_,_,h⟩|⟨l,hl,_,_,h⟩ <;> omega
  obtain ⟨k,hk,_,hdv,hr⟩ := hp.2.1
  have hpos : 1 ≤ k := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero (show k ≤ 0 by omega)
    rw [Nat.zero_add,pow_one] at hdv
    exact hdv ((show (3:ℤ) ∣ z.coeff i by
      rw [show (3:ℤ[X])=C 3 by simp,C_dvd_iff_dvd_coeff] at hz
      exact hz _))
  have h := limitFour i r j s hp.1.1 hp.1.2.1 (by omega) hn hj hd hj' he hs
  intro k b hpt
  apply le_of_mul_le_mul_right _ hp.1.1
  nlinarith only [hp.2.2 k b hpt,Nat.mul_le_mul_right k h]

private lemma fourBounds
    (ht : ∀ k b, point 4 z u v w k b → b*1 ≤ 2*k) :
    under 4 1 2 1 z ∧ under 4 1 2 0 u ∧ under 4 1 2 0 v ∧ under 4 1 2 0 w := by
  refine ⟨lowerWeight (by decide) (by decide) le_rfl z ?_,
    lowerWeight (by decide) (by decide) (by decide) u ?_,
    lowerWeight (by decide) (by decide) (by decide) v ?_,
    lowerWeight (by decide) (by decide) (by decide) w ?_⟩ <;>
    intro i b hi hh hm <;> apply ht i b <;> exact ⟨hi,hh,by tauto⟩

private lemma centerSecond {c : ℤ} (hu : under 4 1 2 1 z)
    (hg : ∀ j : ℕ, (3:ℤ)^(4+2) ∣ z.eval (3*(j:ℤ))-3^4*((4+3*(j:ℤ))*c)) :
    (3:ℤ)^4 ∣ z.coeff 2 := by
  let P : ℤ[X] := scale 3 z -
    (C (z.coeff 0) + C (3*z.coeff 1)*X + C (9*z.coeff 2)*X^2)
  have ht : C ((3:ℤ)^6) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h : (scale (3:ℤ) z).coeff i=3^i*z.coeff i := by
      have he := stretchedCoeff (3:ℤ) z i
      rw [Int.cast_id] at he
      exact he
    dsimp only [P]
    rw [coeff_sub,h,coeff_add,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_C_mul_X_pow]
    by_cases hi : i < 3
    · interval_cases i <;> norm_num
    simp only [if_neg (by omega : i ≠ 0),if_neg (by omega : 1 ≠ i),if_neg (by omega : i ≠ 2),
      mul_zero,add_zero,sub_zero]
    obtain ⟨l,hl,hs⟩ := hu i (by omega)
    exact dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 6 ≤ i+l))
      (by rw [pow_add];exact mul_dvd_mul_left _ hl)
  have ht' (j : ℕ) : (3:ℤ)^6 ∣ z.eval (3*(j:ℤ)) -
      (z.coeff 0 + 3*z.coeff 1*j + 9*z.coeff 2*(j:ℤ)^2) := by
    obtain ⟨Q,hQ⟩ := ht
    have e := congrArg (eval (j:ℤ)) hQ
    have he : (scale (3:ℤ) z).eval (j:ℤ)=z.eval (3*(j:ℤ)) := by
      change (eval₂ (Int.castRingHom ℤ[X]) (C 3*X) z).eval (j:ℤ)=_
      rw [show Int.castRingHom ℤ[X]=C by ext; simp,← comp,eval_comp,eval_mul,eval_C,eval_X]
    dsimp only [P] at e
    simp only [eval_sub,he,eval_add,eval_mul,eval_C,eval_X,eval_pow] at e
    exact ⟨_,e⟩
  have e0 := ht' 0
  have e1 := ht' 1
  have e2 := ht' 2
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  norm_num at e0 e1 e2 h0 h1 h2 ⊢
  omega

private def testBase (c e x y z b f g : K) : Prop :=
  c*(x^2+y^2+z^2)=0 ∧ 2*c*(x*b+y*f+z*g)+x*y*z=0 ∧
  c*(b^2+f^2+g^2)+(x*y*g+x*f*z+b*y*z)=0 ∧
  x*f*g+b*y*g+b*f*z+e^3=0 ∧ b*f*g=0

private def kills (k c x y z b f g : K) : Prop :=
  (2*c*b+y*z)+k*(y*g+f*z)=0 ∧
  2*c*x+k*((2*c*b+y*z)+f*g)=0

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma firstCheck (c e x y z b f g : K)
    (hc : c ≠ 0) (he : e ≠ 0) (h : testBase c e x y z b f g) :
    c*e*(e*(x^2+y^2+z^2)+e*(b^2+f^2+g^2)) ≠ 0 ∧
    kills (c*e) c x y z b f g ∧ kills (c*e) c y z x f g b ∧ kills (c*e) c z x y g b f := by
  revert c e x y z b f g
  unfold testBase kills
  unfold K
  decide +kernel

private noncomputable def line (x b : K) : F := C x*X^3+C b*X^6
private noncomputable def jet (p q : K) : F := C p*X^2+C q*X^5
private def pick (k : K) (P : F) : K :=
  P.coeff 8 + k*(P.coeff 11+P.coeff 17)

private lemma pickAdd (k : K) (P Q : F) : pick k (P+Q)=pick k P+pick k Q := by
  simp +decide only [pick,coeff_add];ring

-- Coefficients of the equation at order zero.
private lemma checkEq (c e x y z b f g : K)
    (h : C c*((line x b)^2+(line y f)^2+(line z g)^2)+
      line x b*line y f*line z g+(C e*X^5)^3=0) :
    testBase c e x y z b f g := by
  have h' : C (c*(x^2+y^2+z^2))*X^6 +
      C (2*c*(x*b+y*f+z*g)+x*y*z)*X^9+
      C (c*(b^2+f^2+g^2)+(x*y*g+x*f*z+b*y*z))*X^12+
      C (x*f*g+b*y*g+b*f*z+e^3)*X^15 + C (b*f*g)*X^18=0 := by
    simp only [map_add,map_mul,map_pow,map_ofNat]
    unfold line at h
    linear_combination h
  unfold testBase
  have at' (i : ℕ) := congrArg (fun P : F => P.coeff i) h'
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa +decide only [coeff_add,coeff_C_mul_X_pow,coeff_zero,↓reduceIte,add_zero,zero_add] using at' 6
  · simpa +decide only [coeff_add,coeff_C_mul_X_pow,coeff_zero,↓reduceIte,add_zero,zero_add] using at' 9
  · simpa +decide only [coeff_add,coeff_C_mul_X_pow,coeff_zero,↓reduceIte,add_zero,zero_add] using at' 12
  · simpa +decide only [coeff_add,coeff_C_mul_X_pow,coeff_zero,↓reduceIte,add_zero,zero_add] using at' 15
  · simpa +decide only [coeff_add,coeff_C_mul_X_pow,coeff_zero,↓reduceIte,add_zero,zero_add] using at' 18

private lemma pickJet (k c x y z b f g p q : K)
    (h : kills k c x y z b f g) :
    pick k ((2*C c*line x b+line y f*line z g)*jet p q)=0 := by
  let A := 2*c*x
  let B := 2*c*b+y*z
  let D := y*g+f*z
  let E := f*g
  have hh : (2*C c*line x b+line y f*line z g)*jet p q=
      C (A*p)*X^5 + C (B*p+A*q)*X^8 + C (D*p+B*q)*X^11 +
      C (E*p+D*q)*X^14 + C (E*q)*X^17 := by
    simp only [A,B,D,E,jet,line,map_add,map_mul,map_ofNat]
    ring
  rw [hh]
  simp +decide only [pick,coeff_add,coeff_C_mul_X_pow,↓reduceIte,A,B,D,E,add_zero,zero_add]
  obtain ⟨hu,hv⟩ := h
  linear_combination p*hu + q*hv

private lemma pickBody (k c e x y z b f g : K) :
    pick k (C e*X^5*(line x b^2+line y f^2+line z g^2+4*C c^2))=
      k*(e*(x^2+y^2+z^2)+e*(b^2+f^2+g^2)) := by
  have h : C e*X^5*(line x b^2+line y f^2+line z g^2+4*C c^2) =
      C (4*e*c^2)*X^5 + C (e*(x^2+y^2+z^2))*X^11 +
      C (2*e*(x*b+y*f+z*g))*X^14+C (e*(b^2+f^2+g^2))*X^17 := by
    simp only [line,map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [h]
  simp +decide only [pick,coeff_add,coeff_C_mul_X_pow,↓reduceIte,add_zero,zero_add]

private abbrev J := QuadraticAlgebra F 0 0
private noncomputable def eps : J := ⟨0,1⟩
private noncomputable def base : F →+* J := algebraMap F J

private lemma baseRe (P : F) : (base P).re = P := rfl
private lemma baseIm (P : F) : (base P).im = 0 := rfl
private lemma baseInt (x : ℤ) : base (C (x:K)) = (x:J) := by
  rw [map_intCast,map_intCast]
private lemma epsSq : eps^2=0 := by
  apply QuadraticAlgebra.ext <;> simp [eps,sq,QuadraticAlgebra.mk_mul_mk]
private lemma threeF : (3:F)=0 := by
  rw [← map_ofNat (C : K →+* F) 3,show (3:K)=0 by decide,map_zero]
private lemma threeJ : (3:J)=0 := by rw [← map_ofNat base 3,threeF,map_zero]
private lemma fourJ : (4:J)=1 := by linear_combination threeJ
private lemma epsCube : eps^3=3 := by rw [pow_succ,epsSq,zero_mul,threeJ]

private lemma noLift (c e x y z b f g p q p' q' p'' q'' : K)
    (hc : c ≠ 0) (he : e ≠ 0)
    (hb : C c*((line x b)^2+(line y f)^2+(line z g)^2)+
      line x b*line y f*line z g+(C e*X^5)^3=0)
    (hj : (2*C c*line x b+line y f*line z g)*jet p q +
      (2*C c*line y f+line z g*line x b)*jet p' q' +
      (2*C c*line z g+line x b*line y f)*jet p'' q'' +
      C e*X^5*(line x b^2+line y f^2+line z g^2+4*C c^2) = 0) : False := by
  obtain ⟨hn,hu,hv,hw⟩ := firstCheck _ _ _ _ _ _ _ _ hc he (checkEq _ _ _ _ _ _ _ _ hb)
  have h := congrArg (pick (c*e)) hj
  rw [pickAdd,pickAdd,pickAdd,pickJet _ _ _ _ _ _ _ _ _ _ hu,
    pickJet _ _ _ _ _ _ _ _ _ _ hv,pickJet _ _ _ _ _ _ _ _ _ _ hw,
    pickBody,zero_add,zero_add,zero_add,show pick (c*e) 0=0 by simp [pick]] at h
  exact hn h

private def shaped (U : J) : Prop :=
  ∃ x b p q : K, U.re=line x b ∧ U.im=jet p q

set_option maxHeartbeats 1200000 in
private lemma ruleOut {c e : K} (H U V W : J)
    (hc : c ≠ 0) (he : e ≠ 0)
    (hh : H.re=C e*X^5) (hu : shaped U) (hv : shaped V) (hw : shaped W)
    (hl : (base (C c)+eps*H)*(U^2+V^2+W^2)+U*V*W+
      4*((base (C c))^2*eps*H+base (C c)*(eps*H)^2+H^3)=0) : False := by
  obtain ⟨x,b,p,q,hx,hp⟩ := hu
  obtain ⟨y,f,p',q',hy,hp'⟩ := hv
  obtain ⟨z,g,p'',q'',hz,hp''⟩ := hw
  apply noLift c e x y z b f g p q p' q' p'' q'' hc he
  · rw [fourJ] at hl
    have h := congrArg QuadraticAlgebra.re hl
    simp only [pow_succ,pow_zero,QuadraticAlgebra.re_mul,QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_zero,QuadraticAlgebra.re_one,zero_mul,add_zero,baseRe,
      show eps.re=0 by rfl,hx,hy,hz,hh] at h
    linear_combination h
  · have h := congrArg QuadraticAlgebra.im hl
    simp only [pow_succ,pow_zero,QuadraticAlgebra.im_mul,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_zero,QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat,baseRe,baseIm,show eps.re=0 by rfl,show eps.im=1 by rfl,
      zero_mul,add_zero,mul_zero,one_mul,mul_one,zero_add,hx,hy,hz,hh,hp,hp',hp''] at h
    linear_combination h - (4 * (C e*X^5)^2 * H.im) * threeF

private lemma sharpFour {i r j s : ℕ}
    (hz : 3 ∣ z) (hp : top 4 z u v w i r)
    (hn : ¬ i.Coprime r) (hj : 0 < j) (hd : 3 ∣ j) (hj' : 2*j ≤ 3*i)
    (he : s*i=r*j) (ht : vertex 4 0 u j s ∨ vertex 4 0 v j s ∨ vertex 4 0 w j s)
    (hz2 : (3:ℤ)^4 ∣ z.coeff 2) : ¬ (3:ℤ)^2 ∣ z.coeff 5 := by
  have hs : s ≤ 12 ∧ 3 ∣ s := by
    rcases ht with ⟨l,hl,_,_,h⟩|⟨l,hl,_,_,h⟩|⟨l,hl,_,_,h⟩ <;> omega
  obtain ⟨k,hk,_,hdv,hr⟩ := hp.2.1
  have hpos : 1 ≤ k := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero (show k ≤ 0 by omega)
    rw [Nat.zero_add,pow_one] at hdv
    rw [show (3:ℤ[X])=C 3 by simp,C_dvd_iff_dvd_coeff] at hz
    exact hdv (hz _)
  have hi := hp.1.1
  have hh := hp.1.2.1
  have hu := limitFour i r j s hi hh (by omega) hn hj hd hj' he hs.1
  have hk' : r=1 ∨ r=4 ∨ r=7 ∨ r=10 := by omega
  have hi' : i ≤ 6 := by omega
  have h : i=2 ∧ k=3 ∨ i=5 ∧ k=1 := by
    interval_cases i <;> rcases hk' with rfl|rfl|rfl|rfl <;>
      omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (hdv hz2)
  · exact hdv

section
variable {R : Type} [CommRing R] (π : R) (e : R →+* J)
variable (reg : ∀ x y : R, π*x=π*y → x=y) (he : e π=eps) (hq : π^3=3)

private noncomputable def joint : R[X] →+* J := eval₂RingHom e (base X)

include reg he hq in
private lemma mapped {f : ℤ[X]} {c : ℤ} {t : ℕ} {H : R[X]}
    (ht : t ≤ 1)
    (h0 : (3:ℤ)^5 ∣ f.eval 0-3^4*c)
    (hl : scale (π^2) f=3^4*((c:R[X])+C π^t*H)) :
    e (H.coeff 0)=0 ∧
    ∀ (i l n : ℕ), 0 < i → 12+t+n=2*i+3*l →
      ∀ x : ℤ, f.coeff i=3^l*x → e (H.coeff i)=eps^n*(x:J) := by
  have hd (i : ℕ) : π^(12+t)*H.coeff i = π^(2*i) * (f.coeff i : R) -
        (3:R)^4*(if i=0 then (c:R) else 0) := by
    have h' := congrArg (fun g : R[X] => g.coeff i) hl
    have he' : (scale (π^2) f).coeff i=(π^2)^i*(f.coeff i:R) :=
      stretchedCoeff (π^2) f i
    change (scale (π^2) f).coeff i=(3^4*((c:R[X])+C π^t*H)).coeff i at h'
    rw [he',← pow_mul,← map_ofNat (C : R →+* R[X]) 3,← map_pow,coeff_C_mul,
      coeff_add,show (c:R[X])=C (c:R) by simp,coeff_C,← map_pow,coeff_C_mul] at h'
    rw [pow_add,show 12=3*4 from rfl,pow_mul π 3 4,hq]
    linear_combination -h'
  constructor
  · obtain ⟨x,hx⟩ := h0
    have h' := congrArg (fun z : ℤ => (z:R)) hx
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h'
    have hz := hd 0
    rw [mul_zero,pow_zero,one_mul,if_pos rfl,coeff_zero_eq_eval_zero f,h',← hq,← pow_mul,
      show 3*5=12+t+(3-t) by omega,pow_add π (12+t) (3-t),mul_assoc] at hz
    rw [regPow π reg _ hz,map_mul,map_pow,he,pow_eq_zero_of_le (by omega : 2 ≤ 3-t) epsSq,zero_mul]
  · intro i l n hi hs x hx
    have hz := hd i
    rw [if_neg hi.ne',mul_zero,sub_zero,hx,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      ← hq,← pow_mul,← mul_assoc,← pow_add,← hs,pow_add π (12+t) n,mul_assoc] at hz
    rw [regPow π reg _ hz,map_mul,map_pow,he,map_intCast]

private lemma vanishAbove {f : ℤ[X]} {H : R[X]} {t i l : ℕ}
    (hm : ∀ (i l n : ℕ), 0 < i → 12+t+n=2*i+3*l →
      ∀ x : ℤ, f.coeff i=3^l*x → e (H.coeff i)=eps^n*(x:J))
    (hi : 0 < i) (hd : (3:ℤ)^l ∣ f.coeff i) (hs : 14+t ≤ 2*i+3*l) :
    e (H.coeff i) = 0 := by
  obtain ⟨x,hx⟩ := hd
  rw [hm i l (2*i+3*l-(12+t)) hi (by omega) x hx,
    pow_eq_zero_of_le (by omega : 2 ≤ 2*i+3*l-(12+t)) epsSq,zero_mul]

private noncomputable def realPart : J →+* F where
  toFun := QuadraticAlgebra.re
  map_add' := QuadraticAlgebra.re_add
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by simp [QuadraticAlgebra.re_mul]

private lemma toReal (H : R[X]) :
    (joint e H).re=eval X (H.map (realPart.comp e)) := by
  have h : realPart.comp (joint e)=eval₂RingHom (realPart.comp e) X := by
    apply Polynomial.ringHom_ext
    · intro x
      change realPart (eval₂ e _ (C x))=eval₂ _ _ (C x)
      rw [eval₂_C,eval₂_C];rfl
    · change realPart (eval₂ e (base X) X)=eval₂ _ _ X
      rw [eval₂_X,eval₂_X];rfl
  rw [eval_map]
  exact DFunLike.congr_fun h H

include reg he hq in
private lemma centerShape {c : ℤ} {H : R[X]}
    (hs : under 4 1 2 1 z) (hz2 : (3:ℤ)^4 ∣ z.coeff 2)
    (hz5 : ¬ (3:ℤ)^2 ∣ z.coeff 5)
    (h0 : (3:ℤ)^5 ∣ z.eval 0-3^4*c)
    (hl : scale (π^2) z=3^4*((c:R[X])+C π^1*H)) :
    ∃ b : K, b ≠ 0 ∧ (joint e H).re=C b*X^5 := by
  obtain ⟨h,hm⟩ := mapped π e reg he hq le_rfl h0 hl
  obtain ⟨l,hl',ha⟩ := hs 5 (by decide)
  obtain ⟨x,hx⟩ := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 1 ≤ l)) hl'
  have hn : (x:K) ≠ 0 := by
    intro hn
    obtain ⟨k,hk⟩ := (mod3Dvd x).mpr hn
    exact hz5 ⟨k,by rw [hx,hk,pow_succ (3:ℤ) 1,mul_assoc]⟩
  refine ⟨_,hn,?_⟩
  rw [toReal]
  have hmap : H.map (realPart.comp e) = C (x:F)*X^5 := by
    ext i
    rw [coeff_map,RingHom.comp_apply,coeff_C_mul_X_pow]
    by_cases hi : i=0
    · subst i
      rw [h,map_zero,if_neg (by decide)]
    by_cases hi' : i=5
    · subst i
      rw [hm _ 1 0 (by decide) rfl _ hx,pow_zero,one_mul,map_intCast,if_pos rfl]
    rw [if_neg hi']
    obtain ⟨k,hk,ha⟩ : ∃ k : ℕ, (3:ℤ)^k ∣ z.coeff i ∧ 14 ≤ 2*i+3*k := by
      by_cases hi'' : i=2
      · subst i; exact ⟨4,hz2,by decide⟩
      obtain ⟨k,hk,ha⟩ := hs i (by omega)
      exact ⟨k,hk,by omega⟩
    obtain ⟨y,hy⟩ := hk
    rw [hm _ k (2*i+3*k-13) (by omega) (by omega) y hy,
      map_mul,map_pow,show realPart eps=0 from rfl,zero_pow (by omega),zero_mul]
  rw [hmap,eval_mul,eval_C,eval_pow,eval_X,map_intCast]

include reg he hq in
private lemma outerShape (f : ℤ[X]) (hs : under 4 1 2 0 f)
    (h0 : (3:ℤ)^5 ∣ f.eval 0) :
    ∃ U : R[X], scale (π^2) f=3^4*U ∧ shaped (joint e U) := by
  have h0' : (3:ℤ)^5 ∣ f.eval 0-3^4*0 := by simpa
  obtain ⟨U,hU⟩ := weightedLift π 3 2 0 4 f 0 hq (by decide) h0' hs
  have hm' : scale (π^2) f=3^4*((((0:ℤ)):R[X])+C π^0*U) := hU
  obtain ⟨h,hm⟩ := mapped π e reg he hq (by decide) h0' hm'
  refine ⟨U,by simpa only [Int.cast_zero,pow_zero,one_mul,zero_add] using hm',?_⟩
  have hcoef (i l : ℕ) (hi : 0 < i) (ha : 2*i+3*l ≤ 13) :
      (3:ℤ)^l ∣ f.coeff i := by
    obtain ⟨k,hk,ha'⟩ := hs i hi
    exact dvd_trans (pow_dvd_pow _ (by omega : l ≤ k)) hk
  obtain ⟨p,hp⟩ := hcoef 2 3 (by decide) (by decide)
  obtain ⟨x,hx⟩ := hcoef 3 2 (by decide) (by decide)
  obtain ⟨q,hq'⟩ := hcoef 5 1 (by decide) (by decide)
  have hb : f.coeff 6=3^0*f.coeff 6 := by simp
  let b := f.coeff 6
  have hmap : U.map e =
      C (x:J)*X^3+C (b:J)*X^6 + (C (eps*(p:J))*X^2+C (eps*(q:J))*X^5) := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,coeff_add,coeff_C_mul_X_pow]
    by_cases hi : i=0
    · subst i; simpa +decide using h
    by_cases h2 : i=2
    · subst i; simpa +decide using hm 2 3 1 (by decide) rfl p hp
    by_cases h3 : i=3
    · subst i; simpa +decide using hm 3 2 0 (by decide) rfl x hx
    by_cases h5 : i=5
    · subst i; simpa +decide using hm 5 1 1 (by decide) rfl q hq'
    by_cases h6 : i=6
    · subst i; simpa +decide [b] using hm 6 0 0 (by decide) rfl _ hb
    obtain ⟨l,hl,ha⟩ := hs i (by omega)
    simp only [if_neg h2,if_neg h3,if_neg h5,if_neg h6,add_zero]
    exact vanishAbove e hm (by omega) hl (by omega)
  have hm'' : joint e U=base (line (x:K) (b:K))+eps*base (jet (p:K) (q:K)) := by
    change eval₂ e (base X) U=_
    rw [← eval_map,hmap]
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,line,jet,map_add,map_mul,map_pow,baseInt]
    ring
  refine ⟨x,b,p,q,?_,?_⟩ <;>
    simp only [hm'',QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,baseRe,baseIm,
      show eps.re=0 by rfl,show eps.im=1 by rfl,zero_mul,one_mul,zero_add,add_zero]

include reg he hq in
private lemma useDual {c : ℤ}
    (hc : ¬ (3:ℤ) ∣ c)
    (hz : under 4 1 2 1 z) (hu : under 4 1 2 0 u) (hv : under 4 1 2 0 v)
    (hw : under 4 1 2 0 w) (hz2 : (3:ℤ)^4 ∣ z.coeff 2) (hz5 : ¬ (3:ℤ)^2 ∣ z.coeff 5)
    (h0 : (3:ℤ)^5 ∣ z.eval 0-3^4*c)
    (hu0 : (3:ℤ)^5 ∣ u.eval 0) (hv0 : (3:ℤ)^5 ∣ v.eval 0) (hw0 : (3:ℤ)^5 ∣ w.eval 0)
    (hl : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^4*c)^3)*(3*X+4)) :
    False := by
  obtain ⟨H,hH⟩ := weightedLift π 3 2 1 4 z c hq (by decide) h0 hz
  have hh : scale (π^2) z=3^4*((c:R[X])+C π^1*H) := hH
  obtain ⟨b,hb,hb'⟩ := centerShape π e reg he hq hz hz2 hz5 h0 hh
  obtain ⟨U,hU,hu'⟩ := outerShape π e reg he hq u hu hu0
  obtain ⟨V,hV,hv'⟩ := outerShape π e reg he hq v hv hv0
  obtain ⟨W,hW,hw'⟩ := outerShape π e reg he hq w hw hw0
  apply ruleOut (c:=(c:K)) (e:=b) (joint e H) _ _ _ (mt (mod3Dvd _).mpr hc) hb hb' hu' hv' hw'
  have h := congrArg (joint e) (scaleLaw (m:=4) (d:=1) (a:=2) π reg hq hh hU hV hW hl)
  have hd : joint e (C π)=eps := (eval₂_C e (base X)).trans he
  have h84 : (84:J)=0 := by linear_combination 28*threeJ
  simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat,hd,pow_one,epsSq,h84,
    mul_zero,zero_mul,add_zero] at h
  rw [baseInt]
  exact h

end

-- Assemble the smallest exponent case before descending common factors.
private lemma impossibleFour {c : ℤ} (hc : ¬ (3:ℤ) ∣ c) (hz : 3 ∣ z)
    (hb : ∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*(4-1) ∧ ¬ (3:ℤ)^(4+1-(i+1)/2) ∣ z.coeff i)
    (hg : ∀ j : ℕ, (3:ℤ)^(4+2) ∣ z.eval (3*(j:ℤ))-3^4*((4+3*(j:ℤ))*c))
    (hu : (3:ℤ)^5 ∣ u.eval 0) (hv : (3:ℤ)^5 ∣ v.eval 0) (hw : (3:ℤ)^5 ∣ w.eval 0)
    (hl : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^4*c)^3)*(3*X+4)) :
    False := by
  have h0 : (3:ℤ)^5 ∣ z.eval 0-3^4*c := by
    have h := hg 0
    norm_num at h ⊢
    omega
  obtain ⟨i,r,hp,hn,j,s,hj,hd,hj',he,ht⟩ := forced (m:=4) hc hb h0 hu hv hw hl
  obtain ⟨hs,us,vs,ws⟩ := fourBounds (topFour hz hp hn hj hd hj' he ht)
  have h2 := centerSecond hs hg
  have h5 := sharpFour hz hp hn hj hd hj' he ht h2
  obtain ⟨π,e,hq,he,reg⟩ := rootLift 3 (by decide) eps epsCube
  exact useDual π e reg he hq hc hs us vs ws h2 h5 h0 hu hv hw hl

-- Descending factorials record the evaluations at the preceding grid points.
private lemma newtonTail (m i n : ℕ) (f : ℤ[X])
    (h : ∀ j : ℕ, n ≤ j →
      (3:ℤ)^m ∣ 3^n*(j.descFactorial n : ℤ)*f.eval (3*(j:ℤ)))
    (hu : ¬ (3:ℤ) ∣ f.coeff i) :
    (3:ℤ)^m ∣ 3^(n+i)*((n+i).factorial:ℤ) := by
  induction i generalizing n f with
  | zero =>
    have h' := h n le_rfl
    rw [Nat.descFactorial_self] at h'
    have he : (3:ℤ) ∣ f.coeff 0-f.eval (3*(n:ℤ)) := by
      obtain ⟨g,hg⟩ := X_sub_C_dvd_sub_C_eval (a:=(3:ℤ)*n) (p:=f)
      have e := congrArg (fun p : ℤ[X] => p.coeff 0) hg
      simp only [coeff_sub,coeff_C,↓reduceIte,sub_mul,coeff_C_mul,coeff_X_mul_zero] at e
      exact ⟨-(n:ℤ)*g.coeff 0,by linear_combination e⟩
    have hne : ¬ (3:ℤ) ∣ f.eval (3*(n:ℤ)) := fun hd =>
      hu (by simpa using dvd_add he hd)
    exact (Int.prime_three.pow_dvd_of_dvd_mul_right _ hne h')
  | succ i ih =>
    let a := f.eval (3*(n:ℤ))
    obtain ⟨g,hg⟩ := X_sub_C_dvd_sub_C_eval (a:=(3:ℤ)*n) (p:=f)
    have hnu : ¬ (3:ℤ) ∣ g.coeff i := by
      intro hd
      have e := congrArg (fun p : ℤ[X] => p.coeff (i+1)) hg
      simp only [coeff_sub,coeff_C,if_neg (Nat.succ_ne_zero i),sub_zero,
        sub_mul,coeff_X_mul,coeff_C_mul] at e
      apply hu
      rw [e]
      exact dvd_sub hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [show n+(i+1)=n+1+i by omega]
    apply ih (n+1) g _ hnu
    intro j hj
    have h0 := h n le_rfl
    rw [Nat.descFactorial_self] at h0
    have ha : (3:ℤ)^m ∣ 3^n*(j.descFactorial n:ℤ)*a := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
        ← mul_assoc,mul_right_comm _ _ a]
      exact dvd_mul_of_dvd_left h0 _
    have hd := dvd_sub (h j (by omega)) ha
    rw [← mul_sub] at hd
    have e := congrArg (eval (3*(j:ℤ))) hg
    simp only [eval_sub,eval_C,eval_mul,eval_X] at e
    dsimp only [a] at hd
    rw [e] at hd
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : n ≤ j),pow_succ]
    rw [show 3^n*3*((j-(n:ℤ))*(j.descFactorial n:ℤ))*g.eval (3*(j:ℤ)) =
      3^n*(j.descFactorial n:ℤ)*((3*j-3*n)*g.eval (3*(j:ℤ))) by ring]
    exact hd

private def width (m : ℕ) : ℕ :=
  Nat.find (show ∃ i : ℕ, (3:ℤ)^m ∣ 3^i*(i.factorial:ℤ) from ⟨m,dvd_mul_right _ _⟩)

private lemma width_min {m i : ℕ} (h : (3:ℤ)^m ∣ 3^i*(i.factorial:ℤ)) :
    width m ≤ i := Nat.find_min' _ h

private lemma width_spec (m : ℕ) : (3:ℤ)^m ∣ 3^(width m)*((width m).factorial:ℤ) :=
  Nat.find_spec (show ∃ i : ℕ, (3:ℤ)^m ∣ 3^i*(i.factorial:ℤ) from ⟨m,dvd_mul_right _ _⟩)

private lemma width_bound {m : ℕ} (hm : 5 ≤ m) : 4 ≤ width m ∧ 5 ≤ width (m+1) := by
  constructor
  · by_contra! h
    exact (by decide : ¬ (3:ℤ)^5 ∣ 3^3*(Nat.factorial 3:ℤ))
      (dvd_trans (pow_dvd_pow _ hm) (dvd_trans (width_spec m) (mul_dvd_mul
        (pow_dvd_pow _ (by omega)) (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))))))
  · by_contra! h
    exact (by decide : ¬ (3:ℤ)^6 ∣ 3^4*(Nat.factorial 4:ℤ))
      (dvd_trans (pow_dvd_pow _ (by omega : 6 ≤ m+1)) (dvd_trans (width_spec (m+1)) (mul_dvd_mul
        (pow_dvd_pow _ (by omega)) (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))))))

private noncomputable def residuePoly : ℤ[X] →+* F := mapRingHom (Int.castRingHom K)

private lemma residueCoeff (f : ℤ[X]) (i : ℕ) :
    (residuePoly f).coeff i=0 ↔ 3 ∣ f.coeff i := by
  change (f.map (Int.castRingHom K)).coeff i=0 ↔ _
  rw [coeff_map,eq_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd];simp

private lemma shiftWidth (m : ℕ) (f : ℤ[X]) (k : ℕ)
    (h : ∀ j : ℕ, (3:ℤ)^m ∣ f.eval (3*(j:ℤ)+k)) :
    (X-C (k:K))^(width m) ∣ residuePoly f := by
  rw [X_sub_C_pow_dvd_iff]
  have e : (residuePoly f).comp (X+C (k:K))=residuePoly (taylor (k:ℤ) f) := by
    change (f.map (Int.castRingHom K)).comp _ =
      (taylor (k:ℤ) f).map (Int.castRingHom K)
    rw [taylor_apply,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,
      Polynomial.map_C,eq_intCast,Int.cast_natCast]
  rw [e,X_pow_dvd_iff]
  intro i hi
  rw [residueCoeff]
  by_contra hn
  apply hi.not_ge
  apply width_min
  simpa using newtonTail m i 0 (taylor (k:ℤ) f) (fun j _ =>
    by simpa [taylor_eval] using h j) hn

private def grid (m : ℕ) (f : ℤ[X]) : Prop :=
  (∀ j : ℕ, ∃ t : ℤ, f.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (t:ℚ)) ∧
  ∀ j : ℕ, (3:ℤ)^(m+1) ∣ f.eval (3*(j:ℤ))

private def span (m : ℕ) := width (m+1)+width m+width m

private lemma primitive_rem {f : ℤ[X]} : residuePoly f ≠ 0 ↔ ¬ (3:ℤ[X]) ∣ f := by
  rw [show (3:ℤ[X])=C 3 by simp,C_dvd_iff_dvd_coeff,not_iff_not]
  exact ⟨fun h i => (residueCoeff _ _).mp (by rw [h,coeff_zero]),
    fun h => Polynomial.ext fun i => (residueCoeff _ _).mpr (h i) |>.trans (coeff_zero i).symm⟩

private lemma gridAt {m : ℕ} {f : ℤ[X]} (hf : grid m f) (j : ℕ) : (3:ℤ)^m ∣ f.eval (j:ℤ) := by
  obtain ⟨v,hv⟩ := hf.1 (3*j)
  rw [show ((↑(3*j : ℕ):ℚ)/3) = Int.castRingHom ℚ (j:ℤ) by simp,
    eval₂_at_apply,eq_intCast] at hv
  exact ⟨v,by exact_mod_cast hv⟩

private lemma spanBound {m : ℕ} {f : ℤ[X]} (hf : grid m f) (hu : ¬ 3 ∣ f) :
    span m ≤ (residuePoly f).natDegree := by
  have h0 := shiftWidth (m+1) f 0 (fun j => by simpa using hf.2 j)
  have h1 := shiftWidth m f 1 (fun j => by simpa using gridAt hf (3*j+1))
  have h2 := shiftWidth m f 2 (fun j => by simpa using gridAt hf (3*j+2))
  rw [Nat.cast_zero] at h0
  rw [Nat.cast_one] at h1
  rw [Nat.cast_ofNat] at h2
  have pair (a b : K) (i k : ℕ) (h : a ≠ b) : IsCoprime ((X-C a)^i) ((X-C b)^k) :=
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow
  have hd := ((pair 0 2 (width (m+1)) _ (by decide)).mul_left
    (pair 1 2 (width m) (width m) (by decide))).mul_dvd
    ((pair 0 1 _ _ (by decide)).mul_dvd h0 h1) h2
  have h := natDegree_le_of_dvd hd (primitive_rem.mpr hu)
  have hn (a : K) (k : ℕ) := pow_ne_zero k (X_sub_C_ne_zero a)
  rw [natDegree_mul (mul_ne_zero (hn _ _) (hn _ _)) (hn _ _),natDegree_mul (hn _ _) (hn _ _),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,
    natDegree_X_sub_C,mul_one,mul_one] at h
  exact h

private lemma cost {m : ℕ} {f : ℤ[X]} (hf : grid m f) (hu : ¬ 3 ∣ f) :
    (3:ℤ)^(m+span m) ∣ (f.natDegree.factorial:ℤ) := by
  let i := (residuePoly f).natDegree
  have he : ¬ (3:ℤ) ∣ f.coeff i := by
    rw [← residueCoeff]
    exact leadingCoeff_ne_zero.mpr (primitive_rem.mpr hu)
  have hd := OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1.gridCoeff f m _ i le_rfl hf.1
  exact dvd_trans (pow_dvd_pow _ (Nat.add_le_add_left (spanBound hf hu) m))
    (Int.prime_three.pow_dvd_of_dvd_mul_right _ he hd)

private lemma degree39 {m : ℕ} {f : ℤ[X]} (hm : 5 ≤ m) (hf : grid m f) (hu : ¬ 3 ∣ f) :
    39 ≤ f.natDegree := by
  have h := cost hf hu
  have hw := width_bound hm
  have he : 18 ≤ m+span m := by unfold span;omega
  by_contra! ht
  exact (by decide +kernel : ¬ (3:ℤ)^18 ∣ (Nat.factorial 38:ℤ))
    (dvd_trans (pow_dvd_pow _ he) (dvd_trans h (Nat.cast_dvd_cast
      (Nat.factorial_dvd_factorial (by omega)))))

private def dataZ (m : ℕ) (c : ℤ) (z : ℤ[X]) : Prop :=
  ¬ (3:ℤ) ∣ c ∧ 3 ∣ z ∧ 33 ≤ z.natDegree ∧
  (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(i+1)/2) ∣ z.coeff i) ∧
  (∀ j : ℕ, ∃ v : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (v:ℚ) ∧
    (3:ℤ) ∣ v - ((j:ℤ)+4)*c) ∧
  (∀ j : ℕ, (3:ℤ)^(m+2) ∣ z.eval (3*(j:ℤ))-3^m*((4+3*(j:ℤ))*c))

private def arm (m : ℕ) (z f : ℤ[X]) : Prop :=
  grid m f ∧ f.natDegree=z.natDegree ∧ (2*z.leadingCoeff)^2 < f.leadingCoeff^2

private def equation (m : ℕ) (c : ℤ) (z u v w : ℤ[X]) : Prop :=
  z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^m*c)^3)*(3*X+4)

private lemma downArm {m : ℕ} {z f : ℤ[X]} (hf : arm (m+1) (3*z) (3*f)) : arm m z f := by
  obtain ⟨⟨hg,hg'⟩,hd,hl⟩ := hf
  have deg (p : ℤ[X]) : (3*p).natDegree=p.natDegree := by
    rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,natDegree_C_mul (by decide : (3:ℤ) ≠ 0)]
  rw [deg,deg] at hd
  rw [leadingCoeff_mul,leadingCoeff_mul,show (3:ℤ[X]).leadingCoeff=3 by rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,leadingCoeff_C]] at hl
  refine ⟨⟨fun j => ?_,fun j => ?_⟩,hd,by nlinarith⟩
  · obtain ⟨t,ht⟩ := hg j
    rw [eval₂_mul,eval₂_ofNat,pow_succ'] at ht
    exact ⟨t,mul_left_cancel₀ (by decide : (3:ℚ) ≠ 0) (ht.trans (mul_assoc _ _ _))⟩
  · have h := hg' j
    rw [pow_succ' (3:ℤ) (m+1),eval_mul,eval_ofNat] at h
    exact (mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp h

private lemma downEquation {m : ℕ} {c : ℤ} {z u v w : ℤ[X]}
    (h : equation (m+1) c (3*z) (3*u) (3*v) (3*w)) : equation m c z u v w := by
  unfold equation at h ⊢
  rw [pow_succ'] at h
  simp only [map_mul,map_pow,map_ofNat] at h ⊢
  apply mul_left_cancel₀ (by norm_num : (27:ℤ[X]) ≠ 0)
  linear_combination h

private lemma centerDvd {m : ℕ} {c : ℤ} {z u v w : ℤ[X]}
    (hm : 0 < m) (h : equation m c z u v w) : 3 ∣ z := by
  by_contra hn
  unfold equation at h
  have he := congrArg residuePoly h
  have hz : residuePoly 3=0 := by
    rw [map_ofNat,← map_ofNat (C : K →+* F) 3,show (3:K)=0 by decide,map_zero]
  have h4 : residuePoly 4=1 := by
    rw [map_ofNat,← map_ofNat (C : K →+* F) 4,show (4:K)=1 by decide,map_one]
  rw [map_add,map_mul,map_add,map_mul,h4,map_pow,map_mul,hz,zero_mul,add_zero,one_mul,
    map_mul,hz,zero_mul,add_zero] at he
  have he' : residuePoly (C (64*((3:ℤ)^m*c)^3))=0 := by
    have h3 : (3:F)=0 := (map_ofNat residuePoly 3).symm.trans hz
    simp only [map_mul,map_pow,map_ofNat,h3,zero_pow hm.ne',zero_pow (by decide : 3 ≠ 0),
      zero_mul,mul_zero]
  rw [map_mul,he',zero_mul] at he
  exact mul_ne_zero (primitive_rem.mpr hn) (pow_ne_zero 2 (primitive_rem.mpr hn)) he

private lemma downCenter {m : ℕ} {c : ℤ} {z : ℤ[X]}
    (hm : 4 ≤ m) (h : dataZ (m+1) c (3*z)) (hd : 3 ∣ z) : dataZ m c z := by
  obtain ⟨hc,_,hz,⟨i,hi,hi',he⟩,hg,hg'⟩ := h
  rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,natDegree_C_mul (by decide : (3:ℤ) ≠ 0)] at hz
  rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,coeff_C_mul] at he
  have ht : i ≤ 2*(m-1) := by
    by_contra! h
    rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,C_dvd_iff_dvd_coeff] at hd
    rw [show m+1+1-(i+1)/2=2 by omega,sq] at he
    exact he (mul_dvd_mul_left _ (hd i))
  refine ⟨hc,hd,hz,⟨i,hi,ht,?_⟩,fun j => ?_,fun j => ?_⟩
  · intro hb
    rw [show m+1+1-(i+1)/2=m+1-(i+1)/2+1 by omega,pow_succ'] at he
    exact he (mul_dvd_mul_left _ hb)
  · obtain ⟨t,ht,hv⟩ := hg j
    rw [eval₂_mul,eval₂_ofNat,pow_succ'] at ht
    exact ⟨t,mul_left_cancel₀ (by decide : (3:ℚ) ≠ 0) (ht.trans (mul_assoc _ _ _)),hv⟩
  · have h := hg' j
    rw [show m+1+2=m+2+1 by omega,pow_succ' (3:ℤ) (m+2),eval_mul,eval_ofNat,
      pow_succ' (3:ℤ) m,mul_assoc,← mul_sub] at h
    exact (mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp h

private lemma primitiveMinimal {m : ℕ} {c : ℤ} {z u v w : ℤ[X]}
    (hm : 4 ≤ m) (hz : dataZ m c z)
    (hu : arm m z u) (hv : arm m z v) (hw : arm m z w)
    (hl : equation m c z u v w) :
    ∃ n : ℕ, ∃ t x y b : ℤ[X], 4 ≤ n ∧ n ≤ m ∧ t.natDegree=z.natDegree ∧
      dataZ n c t ∧ arm n t x ∧ arm n t y ∧ arm n t b ∧
      ¬ 3 ∣ x ∧ equation n c t x y b := by
  induction m using Nat.strong_induction_on generalizing z u v w with
  | h m ih =>
    by_cases hu' : 3 ∣ u
    · by_cases hv' : 3 ∣ v
      · by_cases hw' : 3 ∣ w
        · obtain ⟨s,rfl⟩ := hz.2.1
          obtain ⟨a,rfl⟩ := hu'
          obtain ⟨b,rfl⟩ := hv'
          obtain ⟨d,rfl⟩ := hw'
          obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have he := downEquation hl
          have hdk := centerDvd (by omega) he
          have hk : 4 ≤ k := by
            by_contra! ht
            obtain ⟨i,hi,hi',hi''⟩ := hz.2.2.2.1
            rw [show k+1+1-(i+1)/2=2 by omega,sq,
              ← map_ofNat (C : ℤ →+* ℤ[X]) 3,coeff_C_mul] at hi''
            rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,C_dvd_iff_dvd_coeff] at hdk
            exact hi'' (mul_dvd_mul_left _ (hdk i))
          obtain ⟨n,t,x,y,p,h4,hk',hd,ha⟩ := ih k (by omega) hk (downCenter hk hz hdk)
            (downArm hu) (downArm hv) (downArm hw) he
          refine ⟨n,t,x,y,p,h4,by omega,?_,ha⟩
          rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,natDegree_C_mul (by decide : (3:ℤ) ≠ 0),hd]
        · refine ⟨m,z,w,u,v,hm,le_rfl,rfl,hz,hw,hu,hv,hw',?_⟩
          unfold equation at hl ⊢
          linear_combination hl
      · refine ⟨m,z,v,w,u,hm,le_rfl,rfl,hz,hv,hw,hu,hv',?_⟩
        unfold equation at hl ⊢
        linear_combination hl
    · exact ⟨m,z,u,v,w,hm,le_rfl,rfl,hz,hu,hv,hw,hu',hl⟩

private lemma atLeastFive {m : ℕ} {c : ℤ} {z u v w : ℤ[X]} (hm : 4 ≤ m)
    (hz : dataZ m c z) (hu : arm m z u) (hv : arm m z v) (hw : arm m z w)
    (hl : equation m c z u v w) : 5 ≤ m := by
  by_contra! h
  obtain rfl : m=4 := by omega
  have h0 (f : ℤ[X]) (hf : arm 4 z f) : (3:ℤ)^5 ∣ f.eval 0 := by simpa using hf.1.2 0
  exact impossibleFour hz.1 hz.2.1 hz.2.2.2.1 hz.2.2.2.2.2 (h0 u hu) (h0 v hv) (h0 w hw) hl

-- The top half of a polynomial square determines its root up to sign.
-- descend B n r k fills the next k coefficients after the leading coefficient r.
private noncomputable def descend (B : ℤ[X]) (n : ℕ) (r : ℤ) : ℕ → ℤ[X]
  | 0 => C r*X^n
  | k+1 =>
    let q := descend B n r k
    let j := n-(k+1)
    q+C ((B-q^2).coeff (n+j)/(2*r))*X^j

private noncomputable def extract (B : ℤ[X]) (n : ℕ) : ℤ[X] :=
  descend B n (Int.sqrt (B.coeff (n+n))) n

private lemma oneCoefficient {B T Q : ℤ[X]} {n j : ℕ} {r : ℤ}
    (hT : T.natDegree ≤ n) (ht : T.coeff n=r) (hr : r ≠ 0)
    (hj : j < n) (hb : B.coeff (n+j)=(T^2).coeff (n+j))
    (h : ∀ i : ℕ, j < i → Q.coeff i=T.coeff i) :
    (B-Q^2).coeff (n+j)/(2*r) = (T-Q).coeff j := by
  have hq : Q.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [h i (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  have hd : (T-Q).natDegree ≤ j := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_sub,h i hi,sub_self]
  have ha : (T+Q).natDegree ≤ n := natDegree_add_le_of_degree_le hT hq
  rw [coeff_sub,hb,← coeff_sub,sq_sub_sq,
    coeff_mul_add_eq_of_natDegree_le ha hd,coeff_add,h n hj,ht,← two_mul,
    Int.mul_ediv_cancel_left _ (by exact mul_ne_zero (by decide) hr)]

private lemma restoreSign {B T : ℤ[X]} {n : ℕ} {r : ℤ}
    (hT : T.natDegree ≤ n) (ht : T.coeff n=r) (hr : r ≠ 0)
    (hb : ∀ i : ℕ, n ≤ i → B.coeff i=(T^2).coeff i) :
    descend B n r n=T := by
  have step (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : n-k ≤ i) :
      (descend B n r k).coeff i=T.coeff i := by
    induction k generalizing i with
    | zero =>
      rw [descend,coeff_C_mul_X_pow]
      split
      · subst i; exact ht.symm
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    | succ k ih =>
      have h := oneCoefficient (Q:=descend B n r k) (j:=n-(k+1)) hT ht hr
        (by omega) (hb _ (by omega)) (fun j hj => ih (by omega) _ (by omega))
      rw [descend,coeff_add,coeff_C_mul_X_pow,h]
      split
      · subst i; rw [coeff_sub,add_sub_cancel]
      · rw [add_zero]; exact ih (by omega) _ (by omega)
  exact Polynomial.ext fun i => step n le_rfl i (by omega)

private lemma extractSquare {B T : ℤ[X]} {n : ℕ}
    (hT : T.natDegree ≤ n) (ht : T.coeff n ≠ 0)
    (hb : ∀ i : ℕ, n ≤ i → B.coeff i=(T^2).coeff i) :
    extract B n=T ∨ extract B n= -T := by
  unfold extract
  rw [hb (n+n) (by omega),sq,coeff_mul_add_eq_of_natDegree_le hT hT,Int.sqrt_eq]
  by_cases he : 0 ≤ T.coeff n
  · rw [Int.natAbs_of_nonneg he]
    exact Or.inl (restoreSign hT rfl ht hb)
  · rw [← Int.natAbs_neg (T.coeff n),Int.natAbs_of_nonneg (by omega)]
    apply Or.inr
    apply restoreSign (by rwa [natDegree_neg]) (coeff_neg _ _) (neg_ne_zero.mpr ht)
    simpa only [neg_sq]

private lemma topRec (B : ℤ[X]) (n : ℕ) (r : ℤ) (k : ℕ) :
    Nat.rec (motive:=fun _ => ℤ[X]) (C r*X^n)
      (fun k q => let j := n-(k+1)
                  q+C ((B-q^2).coeff (n+j)/(2*r))*X^j) k = descend B n r k := by
  induction k with
  | zero => rw [descend];rfl
  | succ k ih => simp only [ih,descend]

private noncomputable def high (z u v : ℤ[X]) : ℤ[X] :=
  (3*u*v)^2-12*z^2*(4*z^2+3*(u^2+v^2))

private noncomputable def low (m : ℕ) (c : ℤ) (z : ℤ[X]) : ℤ[X] :=
  768*z*C (((3:ℤ)^m*c)^3)*(3*X+4)

private noncomputable def critical (z u v w : ℤ[X]) := 3*(u*v+2*z*w)

private lemma cubicSquare {m : ℕ} {c : ℤ} {z u v w : ℤ[X]}
    (hl : equation m c z u v w) :
    critical z u v w ^ 2=high z u v+low m c z := by
  unfold critical high low
  unfold equation at hl
  rw [map_mul,map_ofNat] at hl
  linear_combination 12*z*hl

private lemma lowDegree (m : ℕ) (c : ℤ) (z : ℤ[X]) (hd : 2 ≤ z.natDegree) :
    (low m c z).natDegree < z.natDegree+z.natDegree := by
  unfold low
  have ha : (3*X+4:ℤ[X]).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by rw [natDegree_ofNat,natDegree_X])
    · rw [natDegree_ofNat];omega
  apply lt_of_le_of_lt natDegree_mul_le
  apply lt_of_le_of_lt (Nat.add_le_add natDegree_mul_le ha)
  rw [natDegree_C,natDegree_mul (by norm_num : (768:ℤ[X]) ≠ 0)
    (show z ≠ 0 by intro hz; rw [hz,natDegree_zero] at hd;omega),natDegree_ofNat]
  omega

private lemma criticalTop {m : ℕ} {z u v w : ℤ[X]} (hu : arm m z u)
    (hv : arm m z v) (hw : arm m z w) :
    (critical z u v w).natDegree ≤ z.natDegree+z.natDegree ∧
    (critical z u v w).coeff (z.natDegree+z.natDegree)=
      3*(u.leadingCoeff*v.leadingCoeff+2*z.leadingCoeff*w.leadingCoeff) := by
  have h1 : u.natDegree ≤ z.natDegree := hu.2.1.le
  have h2 : v.natDegree ≤ z.natDegree := hv.2.1.le
  have h3 : w.natDegree ≤ z.natDegree := hw.2.1.le
  have h4 : (2*z).natDegree ≤ z.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_ofNat,zero_add])
  unfold critical
  constructor
  · apply natDegree_mul_le.trans
    rw [natDegree_ofNat,zero_add]
    exact natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans (Nat.add_le_add h1 h2))
      (natDegree_mul_le.trans (Nat.add_le_add h4 h3))
  · rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,coeff_C_mul,coeff_add,
      coeff_mul_add_eq_of_natDegree_le h1 h2,coeff_mul_add_eq_of_natDegree_le h4 h3,
      ← map_ofNat (C : ℤ →+* ℤ[X]) 2,coeff_C_mul,coeff_natDegree,
      show u.coeff z.natDegree=u.leadingCoeff by rw [← hu.2.1,coeff_natDegree],
      show v.coeff z.natDegree=v.leadingCoeff by rw [← hv.2.1,coeff_natDegree],
      show w.coeff z.natDegree=w.leadingCoeff by rw [← hw.2.1,coeff_natDegree]]

private lemma noncritical {m : ℕ} {z u v w : ℤ[X]} (hu : arm m z u)
    (hv : arm m z v) (hw : arm m z w) :
    (critical z u v w).coeff (z.natDegree+z.natDegree) ≠ 0 ∨
    (critical z u w v).coeff (z.natDegree+z.natDegree) ≠ 0 := by
  rw [(criticalTop hu hv hw).2,(criticalTop hu hw hv).2]
  by_contra! h
  have e : (u.leadingCoeff^2-(2*z.leadingCoeff)^2)*v.leadingCoeff=0 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination u.leadingCoeff*h.1 - 2*z.leadingCoeff*h.2
  have hv' : v.leadingCoeff ≠ 0 := by
    intro h0
    have hv0 := hv.2.2
    rw [h0] at hv0
    nlinarith [sq_nonneg (2*z.leadingCoeff)]
  exact (mul_ne_zero (sub_ne_zero.mpr hu.2.2.ne') hv') e

private lemma determined {m : ℕ} {c : ℤ} {z u v w : ℤ[X]}
    (hd : 2 ≤ z.natDegree) (hu : arm m z u) (hv : arm m z v) (hw : arm m z w)
    (hl : equation m c z u v w)
    (ht : (critical z u v w).coeff (z.natDegree+z.natDegree) ≠ 0) :
    let n := z.natDegree+z.natDegree
    let B := high z u v
    let Q := extract B n
    0 < B.coeff (n+n) ∧ IsSquare (B.coeff (n+n)) ∧
    (6*z ∣ Q-3*u*v ∨ 6*z ∣ Q+3*u*v) ∧
    Q^2-B=low m c z := by
  intro n B Q
  let T := critical z u v w
  have hT : T.natDegree ≤ n := (criticalTop hu hv hw).1
  have hb (i : ℕ) (hi : n ≤ i) : B.coeff i=(T^2).coeff i := by
    have eq : T^2=B+low m c z := cubicSquare hl
    rw [eq,coeff_add,coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (lowDegree m c z hd) hi),add_zero]
  have he : B.coeff (n+n)=T.coeff n*T.coeff n := by
    rw [hb _ (by omega),sq,coeff_mul_add_eq_of_natDegree_le hT hT]
  have hh : Q=T ∨ Q= -T := extractSquare hT ht hb
  have hn : T.coeff n ≠ 0 := ht
  refine ⟨by rw [he,← sq];exact sq_pos_of_ne_zero hn,⟨_,he⟩,?_,?_⟩
  · rcases hh with h|h
    · exact Or.inl ⟨w,by rw [h];dsimp [T,critical];ring⟩
    · exact Or.inr ⟨-w,by rw [h];dsimp [T,critical];ring⟩
  · have h : Q^2=T^2 := by rcases hh with h|h <;> simp only [h,neg_sq]
    rw [h,show T^2=B+low m c z from cubicSquare hl,add_sub_cancel_left]

-- Cancel the top coefficient of each arm against that of the centre.
private noncomputable def tailAt (z u : ℤ[X]) :=
  C z.leadingCoeff*u-C u.leadingCoeff*z

private lemma smallTail {z u : ℤ[X]} (hd : 0 < z.natDegree) (hu : u.natDegree=z.natDegree) :
    (tailAt z u).natDegree < z.natDegree := by
  have h : (tailAt z u).natDegree ≤ z.natDegree := by
    unfold tailAt
    exact natDegree_sub_le _ _ |>.trans (max_le ((natDegree_C_mul_le _ _).trans hu.le)
      (natDegree_C_mul_le _ _))
  rcases h.eq_or_lt with h|h
  · have hn : (tailAt z u).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun e => by
      rw [e,natDegree_zero] at h;omega
    apply False.elim
    apply hn
    rw [← coeff_natDegree,h,tailAt,coeff_sub,coeff_C_mul,coeff_C_mul,
      show u.coeff z.natDegree=u.leadingCoeff by rw [← hu,coeff_natDegree],
      coeff_natDegree,mul_comm,sub_self]
  · exact h

private noncomputable def middle (a b c e : ℤ) (x y t : ℤ[X]) :=
  C (3*a)*(x^2+y^2+t^2)+3*(C b*(y*t)+C c*(x*t)+C e*(x*y))

private noncomputable def linearPart (a b c e : ℤ) (x y t : ℤ[X]) :=
  C (3*(2*a*b+c*e))*x+C (3*(2*a*c+b*e))*y+C (3*(b*c+2*a*e))*t

set_option maxHeartbeats 900000 in
private lemma decompose {z u v w p : ℤ[X]}
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=p) :
    let a := z.leadingCoeff
    let b := u.leadingCoeff
    let c := v.leadingCoeff
    let e := w.leadingCoeff
    let x := tailAt z u
    let y := tailAt z v
    let t := tailAt z w
    ∃ g : ℤ, C (a^3)*p-3*(x*y*t) =
      z*(middle a b c e x y t+z*(linearPart a b c e x y t+C g*z)) := by
  intro a b c e x y t
  refine ⟨a*(4*a^2+3*(b^2+c^2+e^2))+3*b*c*e,?_⟩
  simp only [middle,linearPart,x,y,t,tailAt,a,b,c,e,map_add,map_mul,map_pow,map_ofNat]
  linear_combination -(C z.leadingCoeff)^3*h

private lemma midBound {a b c e : ℤ} {x y t : ℤ[X]} {n : ℕ}
    (hx : x.natDegree ≤ n) (hy : y.natDegree ≤ n) (ht : t.natDegree ≤ n) :
    (middle a b c e x y t).natDegree ≤ 2*n := by
  have h2 (f : ℤ[X]) (h : f.natDegree ≤ n) : (f^2).natDegree ≤ 2*n :=
    by rw [natDegree_pow];omega
  have hc (r : ℤ) (u v : ℤ[X]) (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ n) :
      (C r*(u*v)).natDegree ≤ 2*n := (natDegree_C_mul_le _ _).trans
    (natDegree_mul_le.trans (by omega))
  unfold middle
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_C_mul_le _ _).trans
    exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (h2 _ hx) (h2 _ hy)) (h2 _ ht)
  · rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3]
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (hc _ _ _ hy ht) (hc _ _ _ hx ht)) (hc _ _ _ hx hy)

private lemma constantOf {f : ℤ[X]} (h : f.natDegree ≤ 1) (h1 : f.coeff 1=0) :
    f.natDegree=0 := by
  by_contra hn
  have he : f.natDegree=1 := by omega
  have hf : f ≠ 0 := by intro e;rw [e,natDegree_zero] at hn;contradiction
  exact leadingCoeff_ne_zero.mpr hf (by rw [← coeff_natDegree,he,h1])

private lemma midNonzero {a b c e : ℤ} {x y t : ℤ[X]} (ha : a ≠ 0)
    (hd : x.natDegree+y.natDegree+t.natDegree=1) :
    middle a b c e x y t ≠ 0 := by
  have h2 (f : ℤ[X]) (h : f.natDegree ≤ 1) : (f^2).coeff 2=f.coeff 1 ^ 2 := by
    rw [sq,show 2=1+1 from rfl,coeff_mul_add_eq_of_natDegree_le h h,sq]
  have h3 (f g : ℤ[X]) (h : f.natDegree+g.natDegree ≤ 1) : (f*g).coeff 2=0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  intro h
  have p := congrArg (fun q : ℤ[X] => q.coeff 2) h
  change (middle a b c e x y t).coeff 2=(0:ℤ[X]).coeff 2 at p
  rw [middle,coeff_add,coeff_C_mul,coeff_add,coeff_add,h2 x (by omega),
    h2 y (by omega),h2 t (by omega),← map_ofNat (C : ℤ →+* ℤ[X]) 3,coeff_C_mul,
    coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,h3 y t (by omega),
    h3 x t (by omega),h3 x y (by omega),coeff_zero] at p
  simp only [mul_zero,add_zero] at p
  have hq := (mul_eq_zero.mp p).resolve_left (mul_ne_zero (by decide) ha)
  have hx := constantOf (f:=x) (by omega) (by nlinarith [sq_nonneg (y.coeff 1),sq_nonneg (t.coeff 1)])
  have hy := constantOf (f:=y) (by omega) (by nlinarith [sq_nonneg (x.coeff 1),sq_nonneg (t.coeff 1)])
  have ht := constantOf (f:=t) (by omega) (by nlinarith [sq_nonneg (x.coeff 1),sq_nonneg (y.coeff 1)])
  omega

-- If the product is too short, division by the centre forces an affine
-- product of three tails. Its next coefficient gives a nonzero square.
private lemma tailSum {z x y t p q : ℤ[X]} {a b c e : ℤ}
    (hz : 3 ≤ z.natDegree) (ha : a ≠ 0) (hp : p.natDegree=1)
    (hl : p-3*(x*y*t)=z*(middle a b c e x y t+z*q)) :
    z.natDegree ≤ x.natDegree+y.natDegree+t.natDegree := by
  have hn : z ≠ 0 := by intro e;rw [e,natDegree_zero] at hz;omega
  by_contra! h
  have hs : p-3*(x*y*t)=0 := by
    by_contra hd
    have hd' := natDegree_le_of_dvd (show z ∣ p-3*(x*y*t) from ⟨_,hl⟩) hd
    have ht : (3*(x*y*t)).natDegree < z.natDegree := by
      rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3]
      have hxy := natDegree_mul_le (p:=x) (q:=y)
      have hxyz := natDegree_mul_le (p:=x*y) (q:=t)
      apply (natDegree_C_mul_le _ _).trans_lt
      omega
    exact (lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (by omega : p.natDegree < z.natDegree) ht)).not_ge hd'
  have he := sub_eq_zero.mp hs
  have hne : p ≠ 0 := fun e => by rw [e,natDegree_zero] at hp;omega
  rw [he] at hne hp
  obtain ⟨h3,hp'⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨hxy,ht⟩ := mul_ne_zero_iff.mp hp'
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  rw [natDegree_mul h3 hp',natDegree_ofNat,zero_add,natDegree_mul hxy ht,natDegree_mul hx hy] at hp
  rw [hs,eq_comm] at hl
  have hm := (mul_eq_zero.mp hl).resolve_left hn
  have hm' : z ∣ middle a b c e x y t := ⟨-q,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left hm⟩
  have hle := natDegree_le_of_dvd hm' (midNonzero ha hp)
  have hle' := midBound (a:=a) (b:=b) (c:=c) (e:=e) (x:=x) (y:=y) (t:=t)
    (n:=1) (by omega) (by omega) (by omega)
  omega

private lemma tailLargest {z x y t p : ℤ[X]} {a b c e g : ℤ}
    (hz : 3 ≤ z.natDegree) (hp : p.natDegree=1)
    (ht : t.natDegree < z.natDegree)
    (he : 3*(b*c+2*a*e) ≠ 0)
    (hl : p-3*(x*y*t)=z*(middle a b c e x y t+z*(linearPart a b c e x y t+C g*z))) :
    t.natDegree ≤ max x.natDegree y.natDegree := by
  by_contra! h
  have hx : x.natDegree < t.natDegree := by omega
  have hy : y.natDegree < t.natDegree := by omega
  have hn : z ≠ 0 := by intro e;rw [e,natDegree_zero] at hz;omega
  let P := linearPart a b c e x y t
  have hP : P.natDegree=t.natDegree := by
    unfold P linearPart
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul he]
    rw [natDegree_C_mul he]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
      ((natDegree_C_mul_le _ _).trans_lt hx) ((natDegree_C_mul_le _ _).trans_lt hy))
  let Q := P+C g*z
  have hQ : t.natDegree ≤ Q.natDegree := by
    by_cases hg : g=0
    · simp [Q,hg,hP]
    · have h' : P.natDegree < (C g*z).natDegree := by rw [hP,natDegree_C_mul hg];exact ht
      rw [show Q=P+C g*z from rfl,natDegree_add_eq_right_of_natDegree_lt h',natDegree_C_mul hg]
      exact ht.le
  have hQ' : Q ≠ 0 := by intro e;rw [e,natDegree_zero] at hQ;omega
  have hzQ := natDegree_mul hn hQ'
  have hmid := midBound (a:=a) (b:=b) (c:=c) (e:=e) hx.le hy.le (le_refl t.natDegree)
  have hle : (middle a b c e x y t).natDegree < (z*Q).natDegree := by omega
  have hR := natDegree_add_eq_right_of_natDegree_lt hle
  have hne : middle a b c e x y t+z*Q ≠ 0 :=
    fun hz' => by rw [hz',natDegree_zero] at hR;omega
  have hr := natDegree_mul hn hne
  have ha : (p-3*(x*y*t)).natDegree ≤ max p.natDegree (3*(x*y*t)).natDegree :=
    natDegree_sub_le _ _
  have hxy := natDegree_mul_le (p:=x) (q:=y)
  have hxyz := natDegree_mul_le (p:=x*y) (q:=t)
  have hab := natDegree_mul_le (p:=(3:ℤ[X])) (q:=x*y*t)
  rw [natDegree_ofNat] at hab
  change p-3*(x*y*t)=z*(middle a b c e x y t+z*Q) at hl
  rw [hl,hr,hR] at ha
  omega

private lemma tailBound {m : ℕ} {c : ℤ} {z u v w : ℤ[X]} (hc : ¬ (3:ℤ) ∣ c)
    (hd : 3 ≤ z.natDegree) (hu : arm m z u) (hv : arm m z v) (hw : arm m z w)
    (h : equation m c z u v w)
    (ht : (critical z u v w).coeff (z.natDegree+z.natDegree) ≠ 0) :
    let i := (tailAt z u).natDegree
    let j := (tailAt z v).natDegree
    z.natDegree ≤ i+j+max i j := by
  have ha : z.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun e => by
    rw [e,natDegree_zero] at hd;omega
  have he : c ≠ 0 := fun h => hc (by rw [h];exact dvd_zero _)
  obtain ⟨g,hg⟩ := decompose h
  have hk : (3*X+4:ℤ[X]).natDegree=1 := by
    have h1 : (3*X:ℤ[X]).natDegree=1 := by
      rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,natDegree_C_mul (by decide : (3:ℤ) ≠ 0),natDegree_X]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1,natDegree_ofNat];decide),h1]
  have hp : (C (z.leadingCoeff^3)*(C (64*((3:ℤ)^m*c)^3)*(3*X+4))).natDegree=1 := by
    rw [natDegree_C_mul (pow_ne_zero _ ha),natDegree_C_mul (by positivity),hk]
  have hs := tailSum hd ha hp hg
  rw [(criticalTop hu hv hw).2] at ht
  have hl := tailLargest hd hp (smallTail (by omega) hw.2.1) ht hg
  exact hs.trans (Nat.add_le_add_left hl _)

private lemma factored {m : ℕ} {c : ℤ} {s a v w : ℤ[X]}
    (hm : 5 ≤ m)
    (hz : dataZ m c ((3*X+4)*s)) (hu : arm m ((3*X+4)*s) ((3*X+4)*a))
    (hl : equation m c ((3*X+4)*s) ((3*X+4)*a) v w) :
    let D := a^2-4*s^2
    ¬ IsSquare (D.eval 0) ∧
    ∃ T : ℤ[X], T^2=9*D*v^2+
      12*s*(C (64*((3:ℤ)^m*c)^3)-s*(3*X+4)^2*(4*s^2+3*a^2)) ∧ (6*s ∣ T-3*a*v) := by
  intro D
  have hn : (3*X+4:ℤ[X]) ≠ 0 := by
    intro e
    have h := congrArg (eval (0:ℤ)) e
    norm_num at h
  constructor
  · have hd := OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1.discOrigin m 1 c
      ((3*X+4)*s) ((3*X+4)*a) ⟨by omega,hz⟩ (by rw [mul_one];exact hu.1)
    rw [pow_one] at hd
    rintro ⟨x,hx⟩
    apply hd
    refine ⟨4*x,?_⟩
    unfold D at hx
    simp only [eval_sub,eval_pow,eval_mul,eval_add,eval_ofNat,eval_X,mul_zero,zero_add] at hx ⊢
    linear_combination 16*hx
  · refine ⟨3*(a*v+2*s*w),?_,⟨w,by ring⟩⟩
    unfold equation at hl
    unfold D
    apply mul_left_cancel₀ hn
    linear_combination 12*s*hl

private lemma useCriterion (h : H1) (h₂ : H2) {m : ℕ} {c : ℤ} {z u v w : ℤ[X]}
    (hm : 5 ≤ m) (hz : dataZ m c z) (hu : arm m z u) (hv : arm m z v)
    (hw : arm m z w) (hp : ¬ 3 ∣ u) (hl : equation m c z u v w)
    (ht : (critical z u v w).coeff (z.natDegree+z.natDegree) ≠ 0) : False := by
  have hd := degree39 hm hu.1 hp
  rw [hu.2.1] at hd
  have hc := cost hu.1 hp
  rw [hu.2.1] at hc
  have h0 : (3:ℤ)^(m+1) ∣ z.eval 0-3^m*c := by
    have h' := hz.2.2.2.2.2 0
    rw [Nat.cast_zero,mul_zero,add_zero] at h'
    obtain ⟨a,ha⟩ := h'
    refine ⟨3*a+c,?_⟩
    rw [pow_succ,pow_succ] at ha
    rw [pow_succ]
    linear_combination ha
  have f0 (f : ℤ[X]) (hf : arm m z f) : (3:ℤ)^(m+1) ∣ f.eval 0 := by simpa using hf.1.2 0
  obtain ⟨i,r,H,hn,_⟩ := forced hz.1 hz.2.2.2.1 h0 (f0 u hu) (f0 v hv) (f0 w hw) hl
  have hd' := H.1.1
  have ha := H.1.2.1
  have hz' := lowerWeight hd' ha le_rfl z (fun j b hj hb h' =>
    H.2.2 _ _ ⟨hj,hb,Or.inl h'⟩)
  have hu' := lowerWeight hd' ha (by decide : 0 ≤ 1) u (fun j b hj hb h' =>
    H.2.2 _ _ ⟨hj,hb,Or.inr (Or.inl h')⟩)
  have hv' := lowerWeight hd' ha (by decide : 0 ≤ 1) v (fun j b hj hb h' =>
    H.2.2 _ _ ⟨hj,hb,Or.inr (Or.inr (Or.inl h'))⟩)
  have hdg := tailBound hz.1 (by omega) hu hv hw hl ht
  by_cases hL : (3*X+4) ∣ z ∧ ((3*X+4) ∣ u ∨ (3*X+4) ∣ v)
  · rcases hL with ⟨⟨s,rfl⟩,⟨a,rfl⟩|⟨a,rfl⟩⟩
    · obtain ⟨hnD,T,hT,hdiv⟩ := factored hm hz hu hl
      exact h₂ m c s a v hm hd hz.1 hz.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2 hu hv
        (Or.inl hp) ⟨width m,width (m+1),width_spec m,width_spec _,hc⟩
        ⟨i,r,hd',ha,hn,H.2.1,hz',hu',hv'⟩ hdg hnD T hT hdiv
    · have hl' : equation m c ((3*X+4)*s) ((3*X+4)*a) u w := by
        unfold equation at hl ⊢
        linear_combination hl
      obtain ⟨hnD,T,hT,hdiv⟩ := factored hm hz hv hl'
      refine h₂ m c s a u hm hd hz.1 hz.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2 hv hu
        (Or.inr hp) ⟨width m,width (m+1),width_spec m,width_spec _,hc⟩
        ⟨i,r,hd',ha,hn,H.2.1,hz',hv',hu'⟩ ?_ hnD T hT hdiv
      have swap {D j k : ℕ} (e : D ≤ j+k+max j k) : D ≤ k+j+max k j := by omega
      exact swap hdg
  obtain ⟨hb,hs,hsign,he⟩ := determined (by omega) hu hv hw hl ht
  have test := h m c z u v hm hd hz.1 hz.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2 hu hv hp hL
    ⟨width m,width (m+1),width_spec m,width_spec _,hc⟩ ⟨i,r,hd',ha,hn,H.2.1,hz',hu',hv'⟩ hdg hb hs
  simp only [topRec] at test
  have hg : (extract (high z u v) (z.natDegree+z.natDegree)^2-high z u v).natDegree <
      z.natDegree+z.natDegree := by
    rw [he]
    exact lowDegree _ _ _ (by omega)
  obtain hbad|⟨j,_,hj⟩ := test hg
  · exact hbad hsign
  · exact hj (congrArg (fun p : ℤ[X] => p.coeff j) he)

end Edge
open Edge

theorem main : H1 → H2 → OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h h₂ m c z u v w _ hg hu hv hw du dv dw su sv sw eq
  obtain ⟨hm,hz⟩ := hg
  obtain ⟨n,t,x,y,b,h4,_,_,ht,hx,hy,hb,hp,hl⟩ :=
    primitiveMinimal hm hz ⟨hu,du,su⟩ ⟨hv,dv,sv⟩ ⟨hw,dw,sw⟩ eq
  have h5 := atLeastFive h4 ht hx hy hb hl
  rcases noncritical hx hy hb with h'|h'
  · exact useCriterion h h₂ h5 ht hx hy hb hp hl h'
  · apply useCriterion h h₂ h5 ht hx hb hy hp _ h'
    unfold equation at hl ⊢
    linear_combination hl

end OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

