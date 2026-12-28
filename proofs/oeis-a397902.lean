import OMAStatements.S_oeis_a397902
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum

-- The normalized derivative and fixed point argument follow the first proof.
open PowerSeries
open scoped PowerSeries Classical
noncomputable section

namespace Binary
abbrev R := (ZMod 2)⟦X⟧
abbrev E := expand 2 (by decide : (2:ℕ)≠0) (R := ZMod 2)
lemma two_zero : (2:R)=0 := by
  rw [← map_ofNat (C (R := ZMod 2)) 2,show (2:ZMod 2)=0 by decide,map_zero]

lemma square (v : R) : v^2=E v := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (f := v) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

lemma double_pow (v : R) (k : ℕ) : v^(2*k)=E (v^k) := by
  rw [mul_comm,pow_mul,square]

end Binary

variable {R : Type*} [CommRing R]

abbrev Agree (n : ℕ) (a b : R⟦X⟧) := X^n ∣ a-b

lemma coefficients (n : ℕ) (a b : R⟦X⟧) :
    Agree n a b ↔ ∀ i<n, coeff i a=coeff i b := by
  simp only [Agree,X_pow_dvd_iff,map_sub,sub_eq_zero]

def approx (f : R⟦X⟧ → R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 0
  | n+1 => f (approx f n)

def limit (f : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := mk fun n => coeff n (approx f (n+1))

def Contract (f : R⟦X⟧ → R⟦X⟧) := ∀ n a b, Agree n a b → Agree (n+1) (f a) (f b)

lemma consecutive {f : R⟦X⟧ → R⟦X⟧} (hf : Contract f) (n : ℕ) :
    Agree n (approx f n) (approx f (n+1)) := by
  induction n with
  | zero => simp [Agree]
  | succ n h => exact hf n _ _ h

lemma close {f : R⟦X⟧ → R⟦X⟧} (hf : Contract f) (n : ℕ) :
    Agree n (approx f n) (limit f) := by
  apply (coefficients ..).mpr
  intro i hi
  rw [limit,coeff_mk]
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (((coefficients ..).mp (consecutive hf n)) i hn).symm.trans ih

lemma fixed {f : R⟦X⟧ → R⟦X⟧} (hf : Contract f) : limit f=f (limit f) := by
  ext n
  change coeff n (mk _) = _
  rw [coeff_mk]
  exact (coefficients ..).mp (hf n _ _ (close hf n)) n (by omega)

lemma unique {f : R⟦X⟧ → R⟦X⟧} (hf : Contract f) {a : R⟦X⟧} (ha : a=f a) :
    a=limit f := by
  have h (n : ℕ) : Agree n a (limit f) := by
    induction n with
    | zero => simp [Agree]
    | succ n ih => simpa only [← ha, ← fixed hf] using hf n _ _ ih
  ext n
  exact (coefficients ..).mp (h (n+1)) n (by omega)


variable {S : Type*} [CommRing S]

def deg (j : ℕ) := (j+2)^2
def geom (d : R) : PowerSeries R := mk (d^·)

lemma geom_expand (d : R) : geom d=1+C d*(X*geom d) := by
  ext n
  cases n with
  | zero => simp [geom,coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [geom,coeff_C_mul,coeff_succ_X_mul,pow_succ,mul_comm]

lemma geom_inverse (d : R) : (1-C d*X)*geom d=1 := by
  linear_combination geom_expand d

def qval (f : PowerSeries R) (j : ℕ) : R :=
  coeff (j+1) (f^deg j)-(j+3)*coeff j (f^(deg j-1)*derivative R f)

def diag (f : PowerSeries R) (j : ℕ) : R :=
  qval f j+coeff j (f^deg j*geom (deg j:R))

lemma deg_eq (j : ℕ) : (deg j : R)=1+((j: R)+1)*(j+3) := by
  simp [deg]; ring

lemma derivative_identity (f : PowerSeries R) (j : ℕ) :
    ((j:R)+1)*coeff (j+1) (f^deg j)=
      (deg j:R)*coeff j (f^(deg j-1)*derivative R f) := by
  rw [mul_comm ((j:R)+1),← coeff_derivative,derivative_pow,mul_assoc,
    show (deg j:PowerSeries R)=C (deg j:R) by simp,coeff_C_mul]

lemma qval_mul (f : PowerSeries R) (j : ℕ) :
    (deg j:R)*qval f j=coeff (j+1) (f^deg j) := by
  unfold qval
  linear_combination coeff (j+1) (f^deg j)*deg_eq (R:=R) j +
    ((j:R)+3)*derivative_identity f j

lemma qval_index (f : PowerSeries R) (j : ℕ) :
    ((j:R)+1)*qval f j=coeff j (f^(deg j-1)*derivative R f) := by
  unfold qval
  linear_combination derivative_identity f j+
    coeff j (f^(deg j-1)*derivative R f)*deg_eq (R:=R) j

lemma coeff_geom (f : PowerSeries R) (j : ℕ) (d : R) :
    coeff (j+1) (f*geom d)=coeff (j+1) f+d*coeff j (f*geom d) := by
  have eq : f*geom d=f+C d*(X*(f*geom d)) := by linear_combination f*geom_expand d
  conv_lhs => rw [eq,map_add,coeff_C_mul,coeff_succ_X_mul]

lemma diag_mul (f : PowerSeries R) (j : ℕ) :
    (deg j:R)*diag f j=coeff (j+1) (f^deg j*geom (deg j:R)) := by
  rw [diag,mul_add,qval_mul,coeff_geom]

lemma geom_map (φ : R →+* S) (d : R) :
    map φ (geom d)=geom (φ d) := by ext n; simp [geom]

lemma deriv_map (φ : R →+* S) (f : PowerSeries R) :
    map φ (derivative R f)=derivative S (map φ f) := by
  ext n
  simp only [coeff_map,coeff_derivative,map_mul,map_add,map_one,map_natCast]

lemma diag_map (φ : R →+* S) (f : PowerSeries R) (j : ℕ) :
    diag (map φ f) j=φ (diag f j) := by
  simp only [diag,qval,map_add,map_sub,map_mul,map_natCast,map_ofNat,
    ← coeff_map,map_pow,geom_map,deriv_map]

def unitF (v : PowerSeries R) : PowerSeries R := 1+X*v

lemma unitF_const (v : PowerSeries R) : constantCoeff (unitF v)=1 := by simp [unitF]

lemma top (n : ℕ) (v : PowerSeries R) : coeff n (X^n*v)=constantCoeff v := by
  rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]

lemma lower (j : ℕ) (v : PowerSeries R) : coeff j (X^(j+1)*v)=0 := by
  rw [coeff_X_pow_mul',if_neg (by omega)]

lemma leading {R : Type*} [CommRing R] {v w t : R⟦X⟧}
    (hv : constantCoeff v=1) (hw : constantCoeff w=1)
    {m : ℕ} (ht : v-w=X^m*t) (d : ℕ) :
    ∃ u : R⟦X⟧, v^d-w^d=X^m*u ∧ constantCoeff u=d*constantCoeff t := by
  refine ⟨t*(∑ i ∈ Finset.range d, v^i*w^(d-1-i)),?_,?_⟩
  · rw [← (Commute.all v w).mul_geom_sum₂ d,ht,mul_assoc]
  · simp [hv,hw,mul_comm]

lemma diag_difference {a b t : PowerSeries R} (ha : constantCoeff a=1) (hb : constantCoeff b=1)
    (j : ℕ) (h : a-b=X^(j+1)*t) :
    diag a j-diag b j=constantCoeff t := by
  obtain ⟨u,hu,hu₀⟩ := leading ha hb h (deg j)
  obtain ⟨v,hv,_⟩ := leading ha hb h (deg j-1)
  have raw := congrArg (coeff (j+1)) hu
  rw [map_sub,top,hu₀] at raw
  have low : a^deg j*geom (deg j:R)-b^deg j*geom (deg j:R)=
      X^(j+1)*(u*geom (deg j:R)) := by rw [← sub_mul,hu,mul_assoc]
  have last := congrArg (coeff j) low
  rw [map_sub,lower] at last
  have hd := congrArg (derivative R) h
  simp only [map_sub,Derivation.leibniz,derivative_pow,derivative_X,mul_one,smul_eq_mul] at hd
  have lead : a^(deg j-1)*derivative R a-b^(deg j-1)*derivative R b=
      X^j*(((j+1:ℕ):PowerSeries R)*b^(deg j-1)*t)+
      X^(j+1)*(v*derivative R a+b^(deg j-1)*derivative R t) := by
    calc _ = (a^(deg j-1)-b^(deg j-1))*derivative R a+
          b^(deg j-1)*(derivative R a-derivative R b) := by ring
         _ = _ := by rw [hv,hd]; simp only [Nat.add_sub_cancel]; ring
  have curr := congrArg (coeff j) lead
  rw [map_sub,map_add,top,lower,add_zero] at curr
  simp only [map_mul,map_add,map_one,map_natCast,map_pow,hb,one_pow,mul_one,Nat.cast_succ] at curr
  unfold diag qval
  linear_combination raw+last-((j:R)+3)*curr+constantCoeff t*deg_eq (R:=R) j

def step (v : PowerSeries R) : PowerSeries R :=
  mk fun j => coeff j v-diag (unitF v) j

lemma step_same (j : ℕ) {a b : PowerSeries R} (h : Agree j a b) :
    coeff j (step a)=coeff j (step b) := by
  obtain ⟨t,ht⟩ := h
  have d : unitF a-unitF b=X^(j+1)*t := by
    calc _ = X*(a-b) := by unfold unitF; ring
         _ = _ := by rw [ht,pow_succ']; ring
  have f:=diag_difference (unitF_const a) (unitF_const b) j d
  have e:=congrArg (coeff j) ht
  rw [map_sub,top] at e
  simp only [step,coeff_mk]
  linear_combination e-f

lemma contracting : Contract (step (R:=R)) := by
  intro n a b h
  apply (coefficients ..).mpr
  intro j hj
  apply step_same
  exact (coefficients ..).mpr (fun i hi => (coefficients ..).mp h i (by omega))

def canonical (R : Type*) [CommRing R] : PowerSeries R := limit step

lemma fixed_diag (v : PowerSeries R) :
    v=step v ↔ ∀ j, diag (unitF v) j=0 := by
  constructor
  · intro h j
    have e:=congrArg (coeff j) h
    simp only [step,coeff_mk] at e
    linear_combination e
  · intro h
    ext j
    simp only [step,coeff_mk,h,sub_zero]

lemma canonical_diag (j : ℕ) : diag (unitF (canonical R)) j=0 :=
  (fixed_diag _).mp (fixed contracting) j

lemma canonical_unique {v : PowerSeries R} (h : ∀ j,diag (unitF v) j=0) :
    v=canonical R := unique contracting ((fixed_diag _).mpr h)

lemma unitF_map (φ : R →+* S) (v : PowerSeries R) :
    map φ (unitF v)=unitF (map φ v) := by simp [unitF]

lemma canonical_map (φ : R →+* S) : map φ (canonical R)=canonical S := by
  apply canonical_unique
  intro j
  rw [← unitF_map,diag_map,canonical_diag,map_zero]

abbrev B := (ZMod 2)⟦X⟧
abbrev E := Binary.E
abbrev square := Binary.square
abbrev two_zero := Binary.two_zero

def cat : B := PowerSeries.map (Nat.castRingHom (ZMod 2)) catalanSeries
def target : B := (1+X)^2*cat^3

lemma cat_eq : cat=1+X*cat^2 := by
  have h:=congrArg (PowerSeries.map (Nat.castRingHom (ZMod 2))) catalanSeries_sq_mul_X_add_one
  simpa only [map_add,map_one,map_mul,map_X,map_pow,add_comm,mul_comm,cat] using h.symm

lemma cat_shift : cat+1=X*cat^2 := by linear_combination cat_eq+two_zero

lemma cat_derivative : derivative (ZMod 2) cat=cat^2 := by
  have h:=congrArg (derivative (ZMod 2)) cat_eq
  simpa only [map_add,derivative_one,zero_add,Derivation.leibniz,derivative_pow,
    derivative_X,smul_eq_mul,Nat.cast_ofNat,two_zero,zero_mul,mul_zero,mul_one,add_zero,zero_add] using h

lemma target_derivative : derivative (ZMod 2) target=target*cat := by
  have three : (3:B)=1 := by linear_combination two_zero
  simp only [target,Derivation.leibniz,smul_eq_mul,derivative_pow,Nat.cast_ofNat,two_zero,zero_mul,mul_zero,
    zero_add,add_zero,Nat.reduceSubDiff,cat_derivative,three,one_mul]
  ring

lemma target_const : constantCoeff target=1 := by
  have cc:=congrArg constantCoeff cat_eq
  simp only [map_add,map_mul,map_one,constantCoeff_X,zero_mul,add_zero] at cc
  simp [target,cc]

lemma target_geom : target*geom (1:ZMod 2)=1+(cat+1)^3 := by
  have g : (1+X)*geom (1:ZMod 2)=1 := by
    have h:=geom_inverse (1:ZMod 2)
    simp only [map_one,one_mul] at h
    linear_combination h+(X*geom 1)*two_zero
  have c : (1+X)*cat^3=1+(cat+1)^3 := by
    linear_combination -cat*cat_eq-(cat^2+2*cat+1)*two_zero
  unfold target
  linear_combination ((1+X)*cat^3)*g+c

lemma sparse_power (f : B) {L : ℕ} (hL : 2 ∣ L) (m : ℕ) (hm : 0<m) :
    coeff m (f^(m*L))=0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 2 ∣ m
    · obtain ⟨s,rfl⟩ := h
      rw [Nat.mul_assoc,Binary.double_pow,coeff_expand_mul]
      exact ih s (by omega) (by omega)
    · obtain ⟨t,ht⟩ := hL
      rw [show m*L=2*(m*t) by rw [ht]; ac_rfl,Binary.double_pow]
      exact coeff_expand_of_not_dvd _ _ _ h

lemma odd_shift (f : B) (s m : ℕ) (hs : s%2=1) (hm : m%2=0) :
    coeff m (X^s*E f)=0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_expand_of_not_dvd _ _ _ (by omega)
  · rfl

lemma deg_nat (j : ℕ) : deg j=(j+1)*(j+3)+1 := by unfold deg; ring

lemma target_diag (j : ℕ) : diag target j=0 := by
  by_cases h : j%2=0
  · have hd : 2 ∣ deg j := by
      have e : 2 ∣ j+2 := by omega
      exact e.trans (by unfold deg; exact dvd_pow_self _ (by decide))
    have dz : (deg j:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
    have ji : (j:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (by omega)
    have e:=qval_index target j
    simp only [ji,zero_add,one_mul,target_derivative] at e
    have dpos : 0<deg j := by unfold deg; positivity
    rw [← mul_assoc,← pow_succ,show deg j-1+1=deg j by omega] at e
    have gz : geom (0:ZMod 2)=1 := by simpa only [map_zero,zero_mul,add_zero] using geom_expand (0:ZMod 2)
    rw [diag,e,dz,gz,mul_one,← map_add,← mul_one (target^deg j)] 
    have p : target^deg j*cat+target^deg j=target^deg j*(cat+1) := by ring
    first | rw [mul_one,p] | rw [p]
    obtain ⟨t,ht⟩ := hd
    rw [ht,Binary.double_pow,cat_shift,square]
    have q : E (target^t)*(X*E cat)=X^1*E (target^t*cat) := by rw [map_mul]; ring
    rw [q,odd_shift _ _ _ (by decide) h]
  · have odd : j%2=1 := by omega
    have m : (j+1)%2=0 := by omega
    have l : 2 ∣ j+3 := by omega
    have dm : deg j%2=1 := by rw [deg_nat,Nat.add_mod,Nat.mul_mod,m]; omega
    have one : (deg j:ZMod 2)=1 := by
      rw [← ZMod.natCast_mod (deg j) 2,dm]; rfl
    have e:=diag_mul target j
    rw [one,one_mul,deg_nat,pow_succ,mul_assoc,target_geom,mul_add,mul_one,map_add,
      sparse_power target l _ (by omega),zero_add] at e
    have div : 2 ∣ (j+1)*(j+3) := dvd_mul_of_dvd_right l _
    obtain ⟨t,ht⟩ := div
    rw [ht,Binary.double_pow,cat_shift,square,mul_pow,← map_pow] at e
    have q : E (target^t)*(X^3*E (cat^3))=X^3*E (target^t*cat^3) := by rw [map_mul]; ring
    rw [q,odd_shift _ _ _ (by decide) m] at e
    exact e

lemma target_eq : unitF (canonical (ZMod 2))=target := by
  obtain ⟨v,hv⟩ := X_dvd_iff.mpr (show constantCoeff (target-1)=0 by simp [target_const])
  have e : unitF v=target := by unfold unitF; linear_combination -hv
  rw [← canonical_unique (v:=v) (by intro j; rw [e]; exact target_diag j),e]

def PowerTwo (n : ℕ) := ∃ k : ℕ,n=2^k
def Block (n : ℕ) := ∃ k : ℕ,1<k ∧ (n=2^k ∨ n+1=2^k ∨ n+2=2^k ∨ n+3=2^k)

lemma power_double (m : ℕ) : PowerTwo (2*m) ↔ PowerTwo m := by
  constructor
  · rintro ⟨j,e⟩
    cases j with
    | zero => simp at e
    | succ j => rw [pow_succ] at e; exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j+1,by rw [pow_succ,mul_comm]⟩

lemma cat_bits (n : ℕ) : coeff n cat=if PowerTwo (n+1) then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [if_pos (show PowerTwo (0+1) from ⟨0,rfl⟩)]
      have h:=congrArg constantCoeff cat_eq
      simpa [coeff_zero_eq_constantCoeff_apply] using h
    | succ m =>
      have h:=congrArg (coeff (m+1)) cat_eq
      simp only [map_add,coeff_one,if_neg (by omega : m+1≠0),zero_add,coeff_succ_X_mul,square] at h
      rw [h,coeff_expand]
      by_cases div : 2∣m
      · obtain ⟨r,rfl⟩:=div
        rw [if_pos (dvd_mul_right _ _),Nat.mul_div_right _ (by decide : 0<2),
          ih _ (by omega),show 2*r+1+1=2*(r+1) by omega,power_double]
      · rw [if_neg div,if_neg]
        rintro ⟨j,e⟩
        cases j with
        | zero => simp at e
        | succ j => rw [pow_succ] at e; omega

-- In characteristic two each multiplication by 1+X after squaring
-- duplicates every coefficient. Two such steps give a block of four.
lemma dup (f : B) (n : ℕ) : coeff n ((1+X)*f^2)=coeff (n/2) f := by
  rw [square,add_mul,one_mul,map_add,coeff_expand]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,coeff_expand]
    by_cases d : 2 ∣ n
    · rw [if_neg (by omega : ¬2 ∣ n+1),if_pos d,zero_add,show (n+1)/2=n/2 by omega]
    rw [if_pos (by omega : 2 ∣ n+1),if_neg d,add_zero]

lemma target_parity (n : ℕ) (hn : 2<n) : coeff n target=1 ↔ Block n := by
  have h : cat^3=1+X*(1+X)*cat^4 := by
    linear_combination (cat^2+cat-1+X*cat^2)*cat_eq + (cat-1)*two_zero
  have r : target=1+X^2+X*((1+X)*((1+X)*cat^2)^2) := by
    unfold target
    linear_combination (1+X)^2*h + X*two_zero
  obtain ⟨i,rfl⟩ : ∃ i,n=i+3 := ⟨n-3,by omega⟩
  rw [r,map_add,map_add,coeff_one,coeff_X_pow,if_neg (by omega),if_neg (by omega),
    zero_add,zero_add,coeff_succ_X_mul,dup,dup,cat_bits]
  rw [Ne.ite_eq_left_iff one_ne_zero]
  unfold Block PowerTwo
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+2,by omega,by rw [pow_add]; omega⟩
  rintro ⟨k,hk,e⟩
  obtain ⟨j,rfl⟩ : ∃ j,k=j+2 := ⟨k-2,by omega⟩
  rw [pow_add] at e
  exact ⟨j,by omega⟩

open OMA.S_oeis_a397902

def series (R : Type*) [CommRing R] : PowerSeries R := 1-unitF (canonical R)

lemma one_sub_series {R : Type*} [CommRing R] :
    1-series R=unitF (canonical R) := by unfold series; ring

lemma defines_series : Defines (series ℚ) := by
  constructor
  · simp [series,unitF_const]
  · intro n hn
    obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
    rw [one_sub_series,show j+2-1=j+1 by omega]
    change coeff (j+1) (unitF (canonical ℚ)^deg j*geom (deg j:ℚ))=0
    rw [← diag_mul,canonical_diag,mul_zero]

lemma original_unique {a : ℚ⟦X⟧} (h : Defines a) : a=series ℚ := by
  obtain ⟨az,raw⟩:=h
  obtain ⟨v,hv⟩:=X_dvd_iff.mpr (show constantCoeff (-a)=0 by simp [az])
  have eq : 1-a=unitF v := by unfold unitF; linear_combination hv
  have sol (j : ℕ) : diag (unitF v) j=0 := by
    have z:=raw (j+2) (by omega)
    rw [show j+2-1=j+1 by omega,eq] at z
    have e:=diag_mul (unitF v) j
    change coeff (j+1) (unitF v^deg j*geom (deg j:ℚ))=0 at z
    rw [z] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (show deg j≠0 by unfold deg; positivity))
  rw [canonical_unique sol] at eq
  unfold series
  linear_combination -eq

lemma series_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (series R)=series S := by rw [series,map_sub,map_one,unitF_map,canonical_map,series]

lemma odd_iff (n : ℕ) (hn : 2<n) :
    ((coeff n (series ℤ):ℤ):ZMod 2)=1 ↔ Block n := by
  have h:=congrArg (coeff n) (series_map (Int.castRingHom (ZMod 2)))
  rw [coeff_map,show series (ZMod 2)=1-target by unfold series; rw [target_eq],map_sub,coeff_one,if_neg (by omega : n≠0),zero_sub] at h
  change ((coeff n (series ℤ):ℤ):ZMod 2)= -coeff n target at h
  rw [h,← neg_one_mul,show (-1:ZMod 2)=1 by decide,one_mul]
  exact target_parity n hn

theorem OMA.solution : type_of% @OMA.S_oeis_a397902.main := by
  refine ⟨⟨series ℚ,defines_series,fun _ => original_unique⟩,?_⟩
  intro a h
  exact ⟨series ℤ,(original_unique h).trans (series_map _).symm,odd_iff⟩
