import OMAStatements.S_oeis_a352409
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic

/-! # The integral normalization in Hanna's coefficient conjectures

The exponent D = n(2n+1) is congruent to 1 modulo n+1. The derivative
identity gives a Bézout expression for the integral normalized coefficient
and a second way to compute it in any residue field.
-/


namespace Hanna
open OMA.S_oeis_a352409 PowerSeries
open scoped PowerSeries
noncomputable section

def expnt (n : ℕ) := n*(2*n+1)

def normalized (f : ℤ⟦X⟧) (n : ℕ) : ℤ :=
  coeff (n+1) (f^expnt n) / (expnt n:ℤ)

lemma derivative_identity (f : ℤ⟦X⟧) (n : ℕ) :
    ((n:ℤ)+1)*coeff (n+1) (f^expnt n) =
      (expnt n:ℤ)*coeff n (f^(expnt n-1)*derivative ℤ f) := by
  rw [mul_comm ((n:ℤ)+1),← coeff_derivative,derivative_pow,mul_assoc]
  rw [show (expnt n : ℤ⟦X⟧)=C (expnt n:ℤ) by simp,coeff_C_mul]

lemma exponent_identity (n : ℕ) :
    (expnt n:ℤ)=1+((n:ℤ)+1)*(2*n-1) := by
  simp [expnt]
  ring

lemma normalized_mul (f : ℤ⟦X⟧) {n : ℕ} (_hn : 0<n) :
    (expnt n:ℤ)*normalized f n=coeff (n+1) (f^expnt n) := by
  apply Int.mul_ediv_cancel'
  use coeff (n+1) (f^expnt n) - (2*(n:ℤ)-1)*coeff n (f^(expnt n-1)*derivative ℤ f)
  have h := derivative_identity f n
  have hd := exponent_identity n
  linear_combination -(2*(n:ℤ)-1)*h - coeff (n+1) (f^expnt n)*hd

lemma normalized_derivative (f : ℤ⟦X⟧) {n : ℕ} (hn : 0<n) :
    ((n:ℤ)+1)*normalized f n = coeff n (f^(expnt n-1)*derivative ℤ f) := by
  have h := derivative_identity f n
  rw [← normalized_mul f hn,← mul_assoc,mul_comm ((n:ℤ)+1),mul_assoc] at h
  exact mul_left_cancel₀ (by exact_mod_cast (show expnt n≠0 by simp [expnt,hn.ne'])) h

def catalanZ : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

def F (a : ℤ⟦X⟧) : ℤ⟦X⟧ := 1+X-X^2*a

def target : ℤ⟦X⟧ := F (expand 3 (by decide) catalanZ)

end
end Hanna

/-! # Extracting ternary digits from the Catalan generating series

Multiplication by a series in X³ preserves the three residue classes
of exponents. The identities below describe the classes that survive
in the powers needed for Hanna's normalized coefficient.
-/


namespace Hanna.Ternary
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev R := (ZMod 3)⟦X⟧
abbrev E := expand 3 (by decide : (3:ℕ)≠0) (R := ZMod 3)

lemma cube (f : R) : f^3=E f := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 3) (f := f) 3 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

lemma three_zero : (3:R)=0 := by
  rw [← map_ofNat (C (R := ZMod 3)) 3,show (3:ZMod 3)=0 by decide,map_zero]

lemma shifted (f : R) (k i j : ℕ) (hi : i<3) (hj : j<3) :
    coeff (3*k+i) (X^j*E f) = if i=j then coeff k f else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : i=j
  · subst j
    simp [coeff_expand_mul]
  · simp only [if_neg h]
    split_ifs with le
    · exact coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
    · rfl

def f (c : R) : R := 1+X-X^2*E c
def a (c : R) : R := 1+X^2*E c
def b (c : R) : R := 1+X*E c

-- The Catalan equation gives the same square factor for the two
-- transitions. In either case the remaining power is a cube.
lemma factor (c : R) (hc : c=1+X*c^2) :
    a c * (f c)^2 = (1-X)*E (a c) ∧ b c * (f c)^2 = a c*E (a c) := by
  have h := congrArg E hc
  simp only [map_one,map_add,map_mul,map_pow,expand_X] at h
  have q : (f c)^2 = (1-X)*(a c)^2 := by
    unfold f a
    linear_combination (X-X^2*E c)*three_zero - X^2*h
  have t : b c*(1-X) = (a c)^2 := by
    unfold b a
    linear_combination X*h - X^2*E c*three_zero
  rw [q,← cube (a c)]
  constructor
  · ring
  rw [← mul_assoc,t]
  ring

lemma low (c g : R) (k i : ℕ) (hi : i<2) :
    coeff (3*k+i) (a c * E g) = if i=0 then coeff k g else 0 := by
  rw [a,add_mul,one_mul,mul_assoc,← map_mul,map_add,
    shifted _ _ _ _ (by omega) (by decide),if_neg (by omega),add_zero]
  split
  · subst i; exact coeff_expand_mul _ _ _ _
  exact coeff_expand_of_not_dvd _ _ _ (by omega)

lemma af (c g : R) (k : ℕ) : coeff (3*k+2) (a c * f c * E g) = 0 := by
  have p : a c*f c = E (1+X*c) + X*E (1-X*c^2) := by
    simp only [a,f,map_one,map_add,map_mul,map_sub,map_pow,expand_X]
    ring
  rw [p,add_mul,mul_assoc X,← map_mul,← map_mul,map_add,coeff_succ_X_mul,
    coeff_expand_of_not_dvd (h:=by omega),coeff_expand_of_not_dvd (h:=by omega),add_zero]

lemma deriv_f (c : R) : derivative (ZMod 3) (f c)=b c := by
  have du : derivative (ZMod 3) (E c)=0 := by
    rw [← cube,derivative_pow,show ((3:ℕ):R)=0 from three_zero,zero_mul,zero_mul]
  simp only [f,b,map_sub,map_add,derivative_one,derivative_X,zero_add,
    Derivation.leibniz,smul_eq_mul,du,mul_zero,zero_add,derivative_pow]
  norm_num
  linear_combination -(X*E c)*three_zero


lemma triple_pow (g : R) (k : ℕ) : g^(3*k)=E (g^k) := by
  rw [mul_comm,pow_mul,cube]

lemma sparse (g : R) {L : ℕ} (hL : 3 ∣ L) (k : ℕ) (hk : 0<k) :
    coeff k (g^(k*L))=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 3 ∣ k
    · obtain ⟨s,rfl⟩ := h
      rw [Nat.mul_assoc,triple_pow,coeff_expand_mul]
      exact ih s (by omega) (by omega)
    · obtain ⟨t,ht⟩ := hL
      rw [show k*L=3*(k*t) by rw [ht]; ac_rfl,triple_pow]
      exact coeff_expand_of_not_dvd _ _ _ h

lemma a_descent (c : R) (hc : c=1+X*c^2) {L : ℕ} (hL : L%3=1) (k : ℕ) (hk : 0<k) :
    coeff k (a c*(f c)^(k*L-1))=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have ht : k*L%3=k%3 := by rw [Nat.mul_mod,hL,mul_one,Nat.mod_mod]
    rcases (show 3∣k ∨ k%3=1 ∨ k%3=2 by omega) with h|h|h
    · obtain ⟨s,rfl⟩ := h
      have : 0<s*L := Nat.mul_pos (by omega) (by omega)
      rw [Nat.mul_assoc,show 3*(s*L)-1=2+3*(s*L-1) by omega,pow_add,← mul_assoc,triple_pow,
        (factor c hc).1,mul_assoc,← map_mul,sub_mul,one_mul,map_sub,coeff_expand_mul,
        ih s (by omega) (by omega),← pow_one (X:R),
        show 3*s = 3*s+0 by rfl,shifted _ _ _ _ (by decide) (by decide)]
      simp
    · rw [show k*L-1=3*(k*L/3) by omega,triple_pow]
      nth_rw 1 [show k = 3*(k/3)+1 by omega]
      exact low _ _ _ _ (by decide)
    rw [show k*L-1=1+3*(k*L/3) by omega,pow_add,pow_one,← mul_assoc,triple_pow]
    nth_rw 1 [show k = 3*(k/3)+2 by omega]
    exact af _ _ _

lemma raw_vanish (c : R) (n : ℕ) (hn : n%3=2) :
    coeff (n+1) ((f c)^expnt n)=0 := by
  let k := (n+1)/3
  let L := 2*n-1
  have hk : n+1=3*k := by unfold k; omega
  have hL : 3∣L := by unfold L; omega
  have hD : expnt n=1+(n+1)*L := by
    have h : L+1=2*n := by unfold L; omega
    unfold expnt
    nlinarith
  rw [hD,pow_add,pow_one,hk,Nat.mul_assoc,triple_pow]
  generalize e : f c^(k*L) = g
  have h : coeff k g=0 := e ▸ sparse (f c) hL k (by omega)
  have z (v : R) (i : ℕ) (l : i=1 ∨ i=2) : coeff (3*k) (X^i * E v)=0 :=
    (shifted v k 0 i (by decide) (by omega)).trans (if_neg (by omega))
  rw [f,sub_mul,add_mul,one_mul,mul_assoc,← map_mul,map_sub,map_add,coeff_expand_mul,h,
    z _ 2 (by omega),← pow_one (X:R),z _ 1 (by omega)]
  simp

lemma differentiated_vanish (c : R) (hc : c=1+X*c^2) (n : ℕ)
    (hn : 0<n) (hr : n%3≠2) :
    coeff n ((f c)^(expnt n-1)*derivative (ZMod 3) (f c))=0 := by
  have h : expnt n%3=0 := by
    rw [expnt,Nat.mul_mod]
    rcases (show n%3=0 ∨ n%3=1 by omega) with t|t <;> rw [t] <;> omega
  have p : 0<expnt n := Nat.mul_pos hn (by omega)
  have e : expnt n-1=2+3*(expnt n/3-1) := by omega
  rw [deriv_f,mul_comm,e,pow_add,← mul_assoc,triple_pow,(factor c hc).2,mul_assoc,← map_mul]
  let k := n/3
  have z : n%3+3*k=n := Nat.mod_add_div _ _
  nth_rw 1 [← z]
  rw [add_comm,low _ _ _ _ (by omega)]
  split
  · have q : expnt n/3=k*(2*n+1) := by
      unfold expnt
      conv_lhs => lhs; lhs; rw [show n = 3*k by omega]
      rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    rw [q]
    exact a_descent c hc (by omega) k (by omega)
  rfl

end
end Hanna.Ternary

/-! # OEIS A352408

Paul D. Hanna's coefficient is integral and divisible by three for every
positive index. The proof either extracts the original coefficient or first
differentiates, according to which integer factor is invertible modulo three.
-/

namespace Hanna
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev reduce (p : ℕ) := PowerSeries.map (Int.castRingHom (ZMod p))

lemma reduce_derivative (p : ℕ) (v : ℤ⟦X⟧) :
    reduce p (derivative ℤ v)=derivative (ZMod p) (reduce p v) := by
  ext n
  simp [reduce,coeff_map,coeff_derivative]

lemma coeff_reduce (p : ℕ) (n : ℕ) (v : ℤ⟦X⟧) :
    coeff n (reduce p v)=((coeff n v : ℤ) : ZMod p) := by simp [reduce,coeff_map]

lemma reduce_raw (p : ℕ) (v : ℤ⟦X⟧) (n : ℕ) (hn : 0<n) :
    (expnt n : ZMod p)*(normalized v n : ZMod p)=coeff (n+1) ((reduce p v)^expnt n) := by
  rw [← map_pow,coeff_reduce,← normalized_mul v hn]
  push_cast
  rfl

lemma reduce_diff (p : ℕ) (v : ℤ⟦X⟧) (n : ℕ) (hn : 0<n) :
    ((n:ZMod p)+1)*(normalized v n : ZMod p)=
      coeff n ((reduce p v)^(expnt n-1)*derivative (ZMod p) (reduce p v)) := by
  rw [← reduce_derivative,← map_pow,← map_mul,coeff_reduce,← normalized_derivative v hn]
  push_cast
  rfl

lemma normalized_bezout (v : ℤ⟦X⟧) (n : ℕ) (hn : 0<n) :
    normalized v n=coeff (n+1) (v^expnt n)-
      (2*(n:ℤ)-1)*coeff n (v^(expnt n-1)*derivative ℤ v) := by
  rw [← normalized_mul v hn,← normalized_derivative v hn,exponent_identity]
  ring

/-- Reduction of the normalized integral coefficient depends only on the
reduced series, even when the prime divides the denominator. -/
lemma normalized_congr_of_reduce {p : ℕ} {v w : ℤ⟦X⟧}
    (h : reduce p v=reduce p w) (n : ℕ) (hn : 0<n) :
    (normalized v n:ZMod p)=(normalized w n:ZMod p) := by
  rw [normalized_bezout v n hn,normalized_bezout w n hn]
  push_cast
  have raw (g : ℤ⟦X⟧) : ((coeff (n+1) (g^expnt n):ℤ):ZMod p)=
      coeff (n+1) ((reduce p g)^expnt n) := by rw [← coeff_reduce p,map_pow]
  have diff (g : ℤ⟦X⟧) : ((coeff n (g^(expnt n-1)*derivative ℤ g):ℤ):ZMod p)=
      coeff n ((reduce p g)^(expnt n-1)*derivative (ZMod p) (reduce p g)) := by
    rw [← coeff_reduce p,map_mul,map_pow,reduce_derivative]
  rw [raw v,raw w,diff v,diff w,h]

def cat₃ : Ternary.R := reduce 3 catalanZ

lemma cat₃_eq : cat₃=1+X*cat₃^2 := by
  have h := congrArg (fun g : ℕ⟦X⟧ => reduce 3 (PowerSeries.map (Nat.castRingHom ℤ) g))
    catalanSeries_sq_mul_X_add_one
  simpa only [cat₃,catalanZ,map_add,map_one,map_mul,map_X,map_pow,add_comm,mul_comm] using h.symm

lemma target_reduce : reduce 3 target=Ternary.f cat₃ := by
  simp [target,F,Ternary.f,cat₃,reduce,map_expand]

lemma divisible (n : ℕ) (hn : 0<n) : (3:ℤ) ∣ normalized target n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  by_cases hr : n%3=2
  · have h := reduce_raw 3 target n hn
    rw [target_reduce,Ternary.raw_vanish _ _ hr] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [ZMod.natCast_eq_zero_iff]
    intro hz
    have he := Nat.mod_eq_zero_of_dvd hz
    rw [expnt,Nat.mul_mod,hr] at he
    omega
  · have h := reduce_diff 3 target n hn
    rw [target_reduce,Ternary.differentiated_vanish _ cat₃_eq _ hn hr] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [← Nat.cast_one,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    omega

end
end Hanna

namespace Hanna
open PowerSeries
open scoped PowerSeries
noncomputable section

-- The degree j term of the step depends only on degrees below j.
-- Therefore the series can be built one coefficient at a time.
def step (v : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  mk fun j => coeff j v+normalized (F v) (j+1)

lemma step_same {a b : ℤ⟦X⟧} (j : ℕ) (h : ∀ i<j, coeff i a=coeff i b) :
    coeff j (step a)=coeff j (step b) := by
  obtain ⟨t,ht⟩ : (X:ℤ⟦X⟧)^j ∣ a-b :=
    X_pow_dvd_iff.mpr fun i hi => by simp [h i hi]
  have hd : F a-F b=X^(j+2)*(-t) := by
    calc F a-F b = -X^2*(a-b) := by unfold F; ring
         _ = _ := by rw [ht,pow_add]; ring
  let d := expnt (j+1)
  have p := congrArg (coeff (j+2)) ((Commute.all (F a) (F b)).mul_geom_sum₂ d)
  have leading (m : ℕ) (v : ℤ⟦X⟧) : coeff m (X^m*v)=constantCoeff v := by
    rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
  rw [hd,mul_assoc,leading,map_mul,map_neg,map_sub] at p
  have q : constantCoeff (∑ i ∈ Finset.range d, F a^i * F b^(d-1-i)) = (d:ℤ) := by simp [F]
  rw [q] at p
  unfold d at p
  rw [← normalized_mul (F a) (Nat.succ_pos j),← normalized_mul (F b) (Nat.succ_pos j),
    ← mul_sub,mul_comm] at p
  have u : -constantCoeff t=normalized (F a) (j+1)-normalized (F b) (j+1) :=
    mul_left_cancel₀ (by simp [expnt] <;> omega : (expnt (j+1):ℤ) ≠ 0) p
  have v := congrArg (coeff j) ht
  rw [map_sub,leading] at v
  simp only [step,coeff_mk]
  omega

def build (j : ℕ) : ℤ :=
  coeff j (step (mk fun i => if _h : i < j then build i else 0))
termination_by j
def implicitSeries := mk build

lemma fixed : implicitSeries = step implicitSeries := by
  ext j
  rw [implicitSeries,coeff_mk,build]
  exact step_same j fun i h => by simp [h]

def diagonal (v : ℤ⟦X⟧) := ∀ n : ℕ, coeff (n+1) ((F v)^expnt n)=0

lemma diagonal_iff (v : ℤ⟦X⟧) : diagonal v ↔ v=step v := by
  constructor
  · intro h
    ext j
    simp only [step,coeff_mk]
    have hj := h (j+1)
    simp [normalized,hj]
  · intro h n
    cases n with
    | zero => simp [expnt]
    | succ j =>
      have hj := congrArg (coeff j) h
      simp only [step,coeff_mk] at hj
      rw [← normalized_mul _ (Nat.succ_pos j),show normalized (F v) (j+1)=0 by omega,mul_zero]

lemma implicit_diagonal : diagonal implicitSeries :=
  (diagonal_iff _).mpr fixed

lemma unique_diagonal {v : ℤ⟦X⟧} (hv : diagonal v) : v=implicitSeries :=
  by
  have e := (diagonal_iff _).mp hv
  ext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [e,fixed]; exact step_same j ih

lemma F_reduce {p : ℕ} {a b : ℤ⟦X⟧} (h : reduce p a=reduce p b) :
    reduce p (F a)=reduce p (F b) := by simp only [F,map_add,map_sub,map_pow,map_mul,h]

lemma step_reduce {p : ℕ} {a b : ℤ⟦X⟧} (h : reduce p a=reduce p b) :
    reduce p (step a)=reduce p (step b) := by
  ext j
  simp only [coeff_reduce,step,coeff_mk,Int.cast_add]
  have hcoeff := congrArg (coeff j) h
  simp only [coeff_reduce] at hcoeff
  rw [hcoeff,normalized_congr_of_reduce (F_reduce h) _ (Nat.succ_pos _)]

/-- A candidate that satisfies the iteration modulo p must agree in every
coefficient with the reduction of the unique integral solution. -/
lemma unique_residue (p : ℕ) (v : ℤ⟦X⟧) (hv : reduce p v=reduce p (step v)) :
    reduce p implicitSeries=reduce p v := by
  ext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let u : ℤ⟦X⟧ := mk fun i => if i<j then coeff i implicitSeries else coeff i v
    have hu : ∀ i<j, coeff i implicitSeries=coeff i u := by
      intro i hi
      simp [u,hi]
    have huv : reduce p u=reduce p v := by
      ext i
      by_cases hi : i<j
      · simpa only [coeff_reduce,u,coeff_mk,if_pos hi] using ih i hi
      · simp only [coeff_reduce,u,coeff_mk,if_neg hi]
    calc
      coeff j (reduce p implicitSeries) = coeff j (reduce p (step implicitSeries)) := by
        exact congrArg (fun g => coeff j (reduce p g)) fixed
      _ = coeff j (reduce p (step u)) := by rw [coeff_reduce,coeff_reduce,step_same j hu]
      _ = coeff j (reduce p (step v)) := by rw [step_reduce huv]
      _ = _ := by rw [← hv]

end
end Hanna

/-! # Binary descent for the geometric series

For an odd multiplier L and a positive k, the kth coefficient of
(1−X)⁻⁽ᵏᴸ⁺¹⁾ is even. An even index halves, while an odd index meets
a square, whose odd coefficients vanish in characteristic two.
-/


namespace Hanna.Binary
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev R := (ZMod 2)⟦X⟧
abbrev E := expand 2 (by decide : (2:ℕ)≠0) (R := ZMod 2)
def ones {S : Type*} [Semiring S] : PowerSeries S := mk fun _ => 1
abbrev g : R := ones

lemma ones_eq {S : Type*} [CommRing S] :
    (ones : S⟦X⟧)=1+X*ones := by
  ext n
  cases n with
  | zero => simp [ones]
  | succ n => simp [ones,coeff_succ_X_mul]

lemma two_zero : (2:R)=0 := by
  rw [← map_ofNat (C (R := ZMod 2)) 2,show (2:ZMod 2)=0 by decide,map_zero]

lemma square (v : R) : v^2=E v := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (f := v) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

lemma double_pow (v : R) (k : ℕ) : v^(2*k)=E (v^k) := by
  rw [mul_comm,pow_mul,square]

lemma deriv_g : derivative (ZMod 2) g=g^2 := by
  have h₁ : (1-X)*g=1 := by linear_combination (ones_eq (S := ZMod 2))
  have hd := congrArg (derivative (ZMod 2)) h₁
  simp only [Derivation.leibniz,map_sub,derivative_one,derivative_X,smul_eq_mul] at hd
  linear_combination g*hd - derivative (ZMod 2) g*h₁

lemma g_split : g=E g+X*E g := by
  rw [← square]
  linear_combination -g*(ones_eq (S := ZMod 2)) - (X*g^2)*two_zero

lemma even_digit (v : R) (s : ℕ) :
    coeff (2*s) (g*E v)=coeff s (g*v) := by
  conv_lhs => rw [g_split,add_mul,mul_assoc,← map_mul]
  rw [map_add,coeff_expand_mul]
  have h : coeff (2*s) (X*E (g*v))=0 := by
    rw [← pow_one (X:R),coeff_X_pow_mul']
    split_ifs with h
    · exact coeff_expand_of_not_dvd _ _ _ (by omega)
    · rfl
  rw [h,add_zero]

lemma vanishing {L : ℕ} (hL : L%2=1) (k : ℕ) (hk : 0<k) :
    coeff k (g^(k*L+1))=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 2 ∣ k
    · obtain ⟨s,rfl⟩ := h
      rw [Nat.mul_assoc,pow_succ,double_pow,mul_comm (E _) g,even_digit,mul_comm g,← pow_succ]
      exact ih s (by omega) (by omega)
    · have he : k*L%2=1 := by
        rw [Nat.mul_mod,hL,mul_one,Nat.mod_mod]
        omega
      have ht : 2∣k*L+1 := by omega
      obtain ⟨t,ht⟩ := ht
      rw [ht,double_pow]
      exact coeff_expand_of_not_dvd _ _ _ h

lemma ones_reduce (p : ℕ) : reduce p ones=(ones : (ZMod p)⟦X⟧) := by
  ext n
  simp [ones]

lemma F_ones : reduce 2 (F ones)=g := by
  simp only [F,map_add,map_sub,map_one,map_mul,map_pow,map_X,ones_reduce]
  have h := ones_eq (S := ZMod 2)
  change 1+X-X^2*g=g
  linear_combination -(1+X)*h - (X^2*g)*two_zero

lemma normalized_even (n : ℕ) (hn : 0<n) : (normalized (F ones) n:ZMod 2)=0 := by
  by_cases hr : n%2=1
  · have h := reduce_raw 2 (F ones) n hn
    rw [F_ones] at h
    let L := 2*n-1
    have hd : expnt n=(n+1)*L+1 := by
      have e : 2*n-1+1=2*n := by omega
      have e' := congrArg (fun y : ℕ => n*y) e
      dsimp [expnt,L]
      nlinarith only [e,e']
    rw [hd,vanishing (show L%2=1 by dsimp [L]; omega) (n+1) (by omega)] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [ZMod.natCast_eq_zero_iff]
    intro hz
    have he := Nat.mod_eq_zero_of_dvd hz
    have hm : (n+1)%2=0 := by omega
    rw [Nat.add_mod,Nat.mul_mod,hm,zero_mul] at he
    omega
  · have h := reduce_diff 2 (F ones) n hn
    have hp : 0<expnt n := Nat.mul_pos hn (by omega)
    rw [F_ones,deriv_g,← pow_add,show expnt n-1+2=expnt n+1 by omega,expnt,
      vanishing (show (2*n+1)%2=1 by omega) n hn] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [← Nat.cast_one,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    omega

end
end Hanna.Binary

/-! # The four coefficient congruences for OEIS A352409

The original diagonal equations determine one integral series. Modulo two
it is the geometric series with all coefficients one. Modulo three it is
the Catalan series at X³, equivalently the cube of the Catalan series.
OEIS A039969 is the sequence of Catalan residues modulo three.
-/

namespace Hanna
open PowerSeries
open scoped PowerSeries
noncomputable section

lemma fixed_mod (p : ℕ) (v : ℤ⟦X⟧)
    (h : ∀ n : ℕ, 0<n → (normalized (F v) n : ZMod p)=0) :
    reduce p implicitSeries=reduce p v := by
  apply unique_residue
  ext j
  simp only [coeff_reduce,step,coeff_mk,Int.cast_add,h (j+1) (Nat.succ_pos _),add_zero]

lemma implicit_ternary : reduce 3 implicitSeries=Ternary.E cat₃ := by
  have h := fixed_mod 3 (expand 3 (by decide) catalanZ)
    (fun n hn => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (divisible n hn))
  simpa only [reduce,map_expand,cat₃] using h

lemma implicit_binary : reduce 2 implicitSeries=Binary.g :=
  (fixed_mod 2 Binary.ones Binary.normalized_even).trans (Binary.ones_reduce 2)

lemma implicit_cube : reduce 3 implicitSeries=cat₃^3 :=
  implicit_ternary.trans (Ternary.cube _).symm

lemma implicit_quadratic :
    reduce 3 implicitSeries=1+X^3*(reduce 3 implicitSeries)^2 := by
  have h := congrArg Ternary.E cat₃_eq
  rw [implicit_ternary]
  simpa only [map_one,map_add,map_mul,map_pow,expand_X] using h

lemma implicit_three (n : ℕ) :
    ((coeff (3*n) implicitSeries:ℤ):ZMod 3)=(catalan n:ZMod 3) ∧
    ((coeff (3*n+1) implicitSeries:ℤ):ZMod 3)=0 ∧
    ((coeff (3*n+2) implicitSeries:ℤ):ZMod 3)=0 := by
  rw [← coeff_reduce,← coeff_reduce,← coeff_reduce,implicit_ternary,coeff_expand_mul,
    coeff_expand_of_not_dvd _ _ _ (show ¬3∣3*n+1 by omega),
    coeff_expand_of_not_dvd _ _ _ (show ¬3∣3*n+2 by omega)]
  simp [cat₃,reduce,catalanZ,coeff_map]

lemma implicit_two (n : ℕ) : ((coeff n implicitSeries:ℤ):ZMod 2)=1 := by
  rw [← coeff_reduce,implicit_binary]
  simp [Binary.g,Binary.ones]

end
end Hanna

open Hanna in
theorem OMA.solution : type_of% @OMA.S_oeis_a352409.main := by
  refine ⟨⟨implicitSeries,implicit_diagonal,fun _ h => unique_diagonal h⟩,?_⟩
  intro v hv
  obtain rfl := unique_diagonal (v := v) hv
  refine ⟨implicit_ternary,implicit_cube,implicit_quadratic,?_⟩
  intro n
  obtain ⟨h₀,h₁,h₂⟩ := implicit_three n
  exact ⟨h₀,h₁,h₂,implicit_two n⟩
