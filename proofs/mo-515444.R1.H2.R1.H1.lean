import OMAReductions.R_mo_515444_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
GearoidDC / Codex. Complete cubic classification for shifted Pascal polynomials.
-- uses note #2480633
-- uses note #2478049
The binary tests use kernel reduction. The local argument is uniform in
both coefficients, including negative values. No primality or asymmetry
assumption is needed. The moment infrastructure is reused below.
-/
/-
GearoidDC / Codex, LTS mo-515444.R1.H2, proof of note #2478049. Apache 2.0.
Uses the shifted Pascal reduction of masmt555 (PR #112415) as context.
See also jingmikun's binary criterion (#926777, #926780).
-- uses note #1210098
-- uses note #1210100
Falling factorial work and normalized polynomial adapted from pRizz.
The proof of li adapts Mathlib.Algebra.Polynomial.Sequence.linearIndependent.
Copyright (c) 2025 Julian Berman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Hill, Julian Berman, Austin Letson, Matej Penciak
-/

open Finset Polynomial

-- Adapted from pRizz, LTS mo-515444.R1.H2 notes #1210098 and #1210100.
namespace LiftBell

variable {R : Type*} [CommRing R] [Nontrivial R]

noncomputable def touchard (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n+1), (Nat.stirlingSecond n k : R) • X^k

omit [Nontrivial R] in
private lemma dm (k : ℕ) : (descPochhammer R k).Monic := by
  simpa using (monic_descPochhammer ℤ k).map (algebraMap ℤ R)

private noncomputable def fallingSequence : Polynomial.Sequence R where
  elems' := descPochhammer R
  degree_eq' k :=
    (degree_eq_natDegree (dm k).ne_zero).trans
      (by rw [← descPochhammer_map (algebraMap ℤ R), (monic_descPochhammer ℤ k).natDegree_map, descPochhammer_natDegree])

-- Adapted from Mathlib.Algebra.Polynomial.Sequence.linearIndependent (Apache 2.0)
open Module Submodule
open scoped Function
omit [Nontrivial R] in
private lemma li (S : Polynomial.Sequence R) (h : ∀ i, (S i).Monic) :
    LinearIndependent R S := linearIndependent_iff'.mpr <| fun s g eqzero i hi ↦ by
  by_cases hsupzero : s.sup (fun i ↦ (g i • S i).degree) = ⊥
  · have le_sup := Finset.le_sup hi (f := fun i ↦ (g i • S i).degree)
    have he := congrArg (fun p : R[X] => p.coeff i) (degree_eq_bot.mp (eq_bot_mono le_sup hsupzero))
    have ht := (h i).coeff_natDegree
    rw [S.natDegree_eq] at ht
    simpa [coeff_smul,ht] using he
  have hpairwise : {i | i ∈ s ∧ g i • S i ≠ 0}.Pairwise (Ne on fun i ↦ (g i • S i).degree) := by
    intro x ⟨_, hx⟩ y ⟨_, hy⟩ xney
    have zgx : g x ≠ 0 := fun hh => hx (by rw [hh,zero_smul])
    have zgy : g y ≠ 0 := fun hh => hy (by rw [hh,zero_smul])
    have rx : IsRightRegular (S x).leadingCoeff := by rw [(h _).leadingCoeff]; exact isRegular_one.right
    have ry : IsRightRegular (S y).leadingCoeff := by rw [(h _).leadingCoeff]; exact isRegular_one.right
    change (g x • S x).degree ≠ (g y • S y).degree
    rw [degree_smul_of_isRightRegular_leadingCoeff zgx rx, degree_smul_of_isRightRegular_leadingCoeff zgy ry]; simp [xney]
  obtain ⟨n, hn⟩ : ∃ n, (s.sup fun i ↦ (g i • S i).degree) = n := exists_eq'
  refine degree_ne_bot.mp ?_ eqzero |>.elim
  have hsum := degree_sum_eq_of_disjoint _ s hpairwise
  exact hsum.trans hn |>.trans_ne <| (ne_of_ne_of_eq (hsupzero ·.symm) hn).symm

private noncomputable def fallingBasis : Module.Basis ℕ R R[X] :=
  Basis.mk (li fallingSequence (fun i => dm i)) <| eq_top_iff.mp <| fallingSequence.span (fun k => by
    change IsUnit (descPochhammer R k).leadingCoeff
    rw [dm k]
    exact isUnit_one)

noncomputable def toTouchard : R[X] →ₗ[R] R[X] :=
  fallingBasis.constr R (fun k => X^k)

private theorem toTouchard_falling (k : ℕ) :
    toTouchard (descPochhammer R k) = X^k := by
  have h : fallingBasis (R:=R) k = descPochhammer R k := by
    simp [fallingBasis]; rfl
  rw [← h,toTouchard,Module.Basis.constr_basis]

omit [Nontrivial R] in
private theorem falling_mul_X (k : ℕ) :
    descPochhammer R k * X =
      descPochhammer R (k+1) + (k:R) • descPochhammer R k := by
  rw [descPochhammer_succ_right,smul_eq_C_mul, ← C_eq_natCast]
  ring

theorem falling_expansion (n : ℕ) :
    (X:R[X])^n = ∑ k ∈ range (n+1), (Nat.stirlingSecond n k : R) • descPochhammer R k := by
  induction n with
  | zero => simp [Nat.stirlingSecond_zero]
  | succ n ih =>
    rw [pow_succ,ih,sum_mul]
    simp_rw [smul_mul_assoc,falling_mul_X,smul_add,smul_smul]
    rw [sum_add_distrib, sum_range_succ' (fun k =>
      (Nat.stirlingSecond (n+1) k : R) • descPochhammer R k) (n+1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_smul, add_zero,
      Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, add_smul, sum_add_distrib]
    have hshift :
        ∑ k ∈ range (n+1), ((Nat.stirlingSecond n k:R) * k) • descPochhammer R k =
        ∑ k ∈ range (n+1), ((k+1:R) * (Nat.stirlingSecond n (k+1):R)) •
          descPochhammer R (k+1) := by
      rw [sum_range_succ' (fun k => ((Nat.stirlingSecond n k:R) * k) •
          descPochhammer R k) n,
        sum_range_succ (fun k => ((k+1:R) * (Nat.stirlingSecond n (k+1):R)) •
          descPochhammer R (k+1)) n]
      simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_succ, mul_comm]
    rw [hshift, add_comm]
    simp only [Nat.cast_one]

theorem toTouchard_power (n : ℕ) :
    (toTouchard : R[X] →ₗ[R] R[X]) (X^n) = touchard R n := by
  rw [falling_expansion, map_sum, touchard]
  simp_rw [map_smul,toTouchard_falling]

noncomputable def normalized (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k

theorem normalized_mul_X (R : Type*) [CommRing R] (n : ℕ) :
    X * normalized R n = touchard R (n+1) := by
  rw [normalized,touchard,mul_sum,Finset.sum_range_succ' (fun k =>
    (Nat.stirlingSecond (n+1) k : R) • X^k) (n+1)]
  simp only [Nat.stirlingSecond_succ_zero,Nat.cast_zero,zero_smul,add_zero,smul_eq_C_mul]
  exact sum_congr rfl (fun k _ => by rw [pow_succ']; ring)

noncomputable def E (a : R) : R[X] →ₗ[R] R := (leval a).comp toTouchard

lemma Epow (a : R) (k : ℕ) : E a (X^k) = (touchard R k).eval a := by
  simp [E,toTouchard_power]

lemma step (a : R) (f : R[X]) :
    E a (X * f.comp (X-1)) = a * E a f := by
  have aux (k : ℕ) : E a (descPochhammer R k) = a^k := by
    simp [E,toTouchard_falling]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,mul_add,map_add,map_add,hp,hq,mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,falling_expansion, mul_sum, Polynomial.sum_comp,mul_sum,map_sum,map_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, mul_comp, C_comp, mul_comp, C_comp,
      mul_left_comm X, mul_left_comm X (C _), ← descPochhammer_succ_left]
    simp only [← smul_eq_C_mul, map_smul,aux,smul_eq_mul,pow_succ]
    ring

lemma shift (a : R) (f : R[X]) :
    E a (X * f) = a * E a (f.comp (X+1)) := by
  have h := step a (f.comp (X+1))
  rw [comp_assoc,add_comp,X_comp,one_comp,sub_add_cancel,comp_X] at h
  exact h

end LiftBell

open Polynomial Finset
namespace LiftBell
noncomputable section
variable {R : Type*} [CommRing R] [Nontrivial R]

def h (a : R) : R[X] := X*(X-1)-C (a^2)

theorem identity (a : R) (f : R[X]) :
    E a (h a * f) = a^2 * E a (f.comp (X+2)-f) := by
  rw [h,sub_mul,map_sub,mul_assoc,shift,mul_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right,
    shift,comp_assoc,add_comp,X_comp,one_comp,show (X+1+1:R[X])=X+2 by ring,
    ← smul_eq_C_mul,map_smul,smul_eq_mul,map_sub]
  ring

omit [Nontrivial R] in
lemma move (f : R[X]) : ∃ w, f.comp (X+2)=f+2*w := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hq
    exact ⟨x+y, by rw [add_comp,hx,hy]; ring⟩
  | monomial n c =>
    have hv := sub_dvd_pow_sub_pow (X+2:R[X]) X n
    rw [add_sub_cancel_left] at hv
    obtain ⟨w,hw⟩ := hv
    exact ⟨C c*w, by rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      sub_eq_iff_eq_add.mp hw];ring⟩

lemma scalar (a : R) (k : ℕ) (f : R[X]) :
    E a (2^k * f) = 2^k * E a f := by
  simpa only [smul_eq_C_mul,map_pow,map_ofNat,smul_eq_mul] using
    (E a).map_smul ((2:R)^k) f

theorem precision (a : R) (B q r : R[X]) (hb : B=h a*q+2*r)
    (k : ℕ) (f : R[X]) : (2:R)^((k+1)/2) ∣ E a (B^k*f) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have aux (i : ℕ) (hi : i ≤ k) (g : R[X]) :
          (2:R)^((k+1+1)/2) ∣ E a (2^(if i=k then 1 else k-i) * (B^i*g)) := by
        rw [scalar]
        apply dvd_trans (pow_dvd_pow (2:R) (show (k+1+1)/2 ≤ (if i=k then 1 else k-i) + (i+1)/2 by split <;> omega))
        rw [pow_add]
        exact mul_dvd_mul_left _ (ih i (by omega) g)
      have main (g : R[X]) : (2:R)^((k+1+1)/2) ∣ E a (h a*(B^k*g)) := by
        rw [identity,mul_comp,pow_comp]
        apply dvd_mul_of_dvd_right
        obtain ⟨w,hw⟩ := move B
        obtain ⟨v,hv⟩ := move g
        rw [hw,add_pow,sum_range_succ,add_mul,add_sub_assoc,map_add]
        apply dvd_add
        · rw [sum_mul,map_sum]
          apply Finset.dvd_sum
          intro i hi
          have hil := mem_range.mp hi
          have ht := aux i hil.le (w^(k-i)*(k.choose i:R[X])*g.comp (X+2))
          rw [if_neg hil.ne] at ht
          convert ht using 2
          rw [mul_pow]; ring
        · simpa only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,hv,
            mul_add, add_sub_cancel_left,if_true,pow_one,mul_left_comm (B^k) (2:R[X])] using
              aux k le_rfl v
      rw [show B^(k+1)*f=h a*(B^k*(q*f))+2*(B^k*(r*f)) by
            rw [pow_succ]; nth_rw 1 [show B^k*B*f=B^k*(h a*q+2*r)*f by rw [← hb]];ring,
          map_add]
      exact dvd_add (main _) (by simpa using aux k le_rfl (r*f))

theorem fourth (a : R) (B q r : R[X]) (hb : B=h a*q+2*r)
    (j : ℕ) (f : R[X]) :
    (2:R)^(2*j) ∣ E a (((1+B)^4-1)^j*f) := by
  suffices hh : ∀ n : ℕ, ∀ g : R[X],
      (2:R)^(2*j+(n+1)/2) ∣ E a (((1+B)^4-1)^j*(B^n*g)) by
    simpa using hh 0 f
  clear f
  induction j with
  | zero => simpa using precision a B q r hb
  | succ j ih =>
    intro n g
    let D := (1+B)^4-1
    have d : D^(j+1)*(B^n*g) =
        2^2*(D^j*(B^n*((B+B^3)*g))) +
        2^1*(D^j*(B^(n+2)*(3*g))) +
        D^j*(B^(n+4)*g) := by
      rw [pow_succ D,pow_add,pow_add]
      dsimp [D]; ring
    change _ ∣ E a (D^(j+1)*(B^n*g))
    rw [d,map_add,map_add,scalar,scalar]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · rw [show 2*(j+1)+(n+1)/2=2+(2*j+(n+1)/2) by omega,pow_add]
      exact mul_dvd_mul_left _ (ih _ _)
    · rw [show 2*(j+1)+(n+1)/2=1+(2*j+(n+2+1)/2) by omega,pow_add]
      exact mul_dvd_mul_left _ (ih _ _)
    · rw [show 2*(j+1)+(n+1)/2=2*j+(n+4+1)/2 by omega]
      exact ih _ _
end
end LiftBell

open Finset
namespace LiftBell
lemma carry {s u j : ℕ} (hu : 2^s ∣ u) (hj : 0 < j) :
    2^s ∣ 2^(j-1)*u.choose j := by
  cases u with
  | zero => simp [Nat.choose_eq_zero_of_lt hj]
  | succ u =>
    obtain ⟨k,m,hm,hk⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    have hkj : k ≤ j-1 := by
      have hh := Nat.lt_two_pow_self (n:=k)
      have hd : 2^k ≤ j := Nat.le_of_dvd hj ⟨m,hk⟩
      omega
    suffices hd : 2^s ∣ 2^k * (u+1).choose j from
      hd.trans (mul_dvd_mul_right (pow_dvd_pow _ hkj) _)
    apply (hm.coprime_two_left.pow_left s).dvd_of_dvd_mul_right
    rw [mul_assoc, mul_comm ((u+1).choose j), ← mul_assoc, ← hk, mul_comm]
    cases j with
    | zero => omega
    | succ i =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hu _

theorem obstruction (w : ℕ → ℤ) (w0 : w 0 = 0)
    (w1 : ∃ t : ℤ, w 1 = 8*(2*t+1))
    (w2 : 32 ∣ w 2) (high : ∀ j, 3 ≤ j → (2:ℤ)^(2*j) ∣ w j)
    (u : ℕ) (hu : u ≠ 0) :
    ∑ j ∈ range (u+1), w j * (u.choose j : ℤ) ≠ 0 := by
  obtain ⟨s,m,hm,hs⟩ := Nat.exists_eq_two_pow_mul_odd hu
  have rest : (2:ℤ)^(s+4) ∣ ∑ j ∈ (range (u+1)).erase 1, w j * (u.choose j : ℤ) := by
    refine dvd_sum fun j hj => ?_
    have hj1 := (mem_erase.mp hj).1
    by_cases hj : j = 0
    · simp [hj,w0]
    have hj2 : (2:ℤ)^(4+(j-1)) ∣ w j := by
      by_cases hj' : j = 2
      · subst j; exact w2
      exact (pow_dvd_pow _ (show 4+(j-1) ≤ 2*j by omega)).trans (high j (by omega))
    have hh : (2:ℤ)^s ∣ 2^(j-1)*(u.choose j : ℤ) := by
      exact_mod_cast carry (show 2^s ∣ u from ⟨m,hs⟩) (Nat.pos_of_ne_zero hj)
    obtain ⟨c,hc⟩ := hj2
    rw [hc,pow_add,pow_add]
    convert mul_dvd_mul hh (dvd_mul_right ((2:ℤ)^4) c) using 1
    ring
  intro hz
  rw [← add_sum_erase _ _ (show 1 ∈ range (u+1) by simp; omega), Nat.choose_one_right] at hz
  obtain ⟨l,hl⟩ := rest
  obtain ⟨t,ht⟩ := w1
  obtain ⟨k,hk⟩ := hm
  rw [hl,ht,hs,hk] at hz
  push_cast at hz
  have H : (2:ℤ)^s*8 * (2*(2*t*k+t+k+l)+1) = 0 := by
    rw [pow_add] at hz
    convert hz using 1;ring
  have hn : (2:ℤ)^s*8 ≠ 0 := by positivity
  have := (mul_eq_zero.mp H).resolve_left hn
  omega
end LiftBell

open Polynomial Finset
namespace LiftBell
variable {R : Type*} [CommRing R] [Nontrivial R]

theorem exclude (a : R) (L : R →ₗ[ℤ] ℤ) (P f q r : R[X])
    (hp : P-1=h a*q+2*r)
    (w0 : L (E a f)=0) (w1 : ∃ t : ℤ, L (E a (P^4*f))=8*(2*t+1))
    (w2 : 32 ∣ L (E a (P^8*f))-2*L (E a (P^4*f)))
    (u : ℕ) (hu : u ≠ 0) :
    E a (P^(4*u)*f) ≠ 0 := by
  let D := P^4-1
  let w := fun i : ℕ => L (E a (D^i*f))
  have hz : w 0 = 0 := by simpa [w]
  have ho : ∃ t : ℤ, w 1 = 8*(2*t+1) := by simpa [w,D,sub_mul,w0]
  have ht : 32 ∣ w 2 := by
    have H : D^2*f=P^8*f-(P^4*f+P^4*f)+f := by dsimp [D]; ring
    simpa [w,H,w0,two_mul] using w2
  have hh (i : ℕ) (_ : 3 ≤ i) : (2:ℤ)^(2*i) ∣ w i := by
    have h' := fourth a _ q r hp i f
    rw [add_sub_cancel] at h'
    obtain ⟨y,hy⟩ := h'
    refine ⟨L y, ?_⟩
    change L (E a ((P^4-1)^i*f)) = _
    rw [hy,← Int.cast_ofNat (R:=R) (n:=2),← Int.cast_pow,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
    simp
  intro hv
  apply obstruction w hz ho ht hh u hu
  have eq : L (E a (P^(4*u)*f)) = ∑ j ∈ range (u+1), w j * (u.choose j : ℤ) := by
    rw [pow_mul,show P^4=D+1 by simp [D],add_pow,sum_mul,map_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow,mul_one,mul_comm (D^i),mul_assoc, ← nsmul_eq_mul,map_nsmul,map_nsmul,
      nsmul_eq_mul,mul_comm]

  rw [← eq,hv,map_zero]

theorem period (a : R) (U : R[X]) (k : ℕ)
    (hp : ∀ g, (2:R)^k ∣ E a ((U-1)*g)) (j : ℕ) (f : R[X]) :
    (2:R)^k ∣ E a (U^j*f) - E a f := by
  rw [← map_sub,← sub_one_mul]
  obtain ⟨t,ht⟩ := sub_dvd_pow_sub_pow U 1 j
  rw [one_pow] at ht
  rw [ht,mul_assoc]
  exact hp _

end LiftBell

namespace Cubic
abbrev V := ℤ × ℤ × ℤ
def step (c b : ℤ) (s : ℕ) (v : V) : V :=
  (s-v.2.2,v.1-c*v.2.2,v.2.1-b*v.2.2)
def row (c b : ℤ) (m : ℕ) : ℕ → ℕ → V
  | _, 0 => (0,0,0)
  | j, k+1 => step c b (Nat.stirlingSecond m j) (row c b m (j+1) k)
def T (c b : ℤ) (m : ℕ) := row c b m 0 (m+1)
def ok (N : ℤ) (v : V) : Bool := v.1%N == 0 && v.2.1%N == 0 && v.2.2%N == 0
def Z (N : ℤ) (c b : ℤ) (m : ℕ) := ok N (T c b m)
end Cubic

namespace Cubic
abbrev Pt := ℕ × ℤ × ℤ
def children (n : ℕ) (p : Pt) : List Pt :=
  let (i,c,b) := p
  [(i,c,b),(i,c,b+n),(i,c+n,b),(i,c+n,b+n),
   (i+n,c,b),(i+n,c,b+n),(i+n,c+n,b),(i+n,c+n,b+n)]
def tree (L r : ℕ) (C B : ℤ) : ℕ → List Pt
  | 0 => [(0,C,B),(1,C,B)]
  | k+1 => ((tree L r C B k).flatMap (children (2^(k+1)))).filter fun p =>
     Z (2^(k+2)) p.2.1 p.2.2 (r+L*p.1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma tree9 : tree 9 5 0 1 1 = [] := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma tree7 : tree 7 4 1 0 3 = [(0,7,6),(8,7,14)] := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma tree15 : tree 15 8 0 0 4 = [] := by decide +kernel
def w (c b : ℤ) (m : ℕ) := c*(T c b m).1 - (T c b m).2.1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma ends : ∀ i j : Fin 4,
    let c : ℤ := 7+8*i.val
    let b : ℤ := 6+8*j.val
    w c b 32 % 32 = 8 ∧ w c b 60 % 32 = 16 := by decide +kernel
lemma base7 : ∀ j : Fin 7, Z 2 1 0 j.val = true → j.val=4 := by decide +kernel
lemma base9 : ∀ j : Fin 9, Z 2 0 1 j.val = true → j.val=5 := by decide +kernel
lemma base15 : ∀ j : Fin 15, Z 2 0 0 j.val = true → j.val=8 := by decide +kernel
lemma base6 : ∀ j : Fin 6, Z 2 1 1 j.val = false := by decide +kernel
end Cubic

namespace Cubic
lemma splitDigit (x n : ℤ) (hn : 0 < n) :
    x%(n*2)=x%n ∨ x%(n*2)=x%n+n := by
  have h := Int.mod_mul_right_mod x n 2
  have hl := Int.emod_nonneg x (show n*2≠0 by omega)
  have hu := Int.emod_lt_of_pos x (show 0<n*2 by omega)
  by_cases e : x%(n*2)<n
  · rw [Int.emod_eq_of_lt hl e] at h
    exact .inl h
  · have hh := Int.sub_emod_right (x%(n*2)) n
    rw [Int.emod_eq_of_lt (by omega) (by omega),h] at hh
    omega
lemma grow (i : ℕ) (c b : ℤ) (k : ℕ) :
    (i%2^(k+2),c%2^(k+2),b%2^(k+2)) ∈
      children (2^(k+1)) (i%2^(k+1),c%2^(k+1),b%2^(k+1)) := by
  rw [show k+2=k+1+1 by rfl,pow_succ (2:ℕ) (k+1),pow_succ (2:ℤ) (k+1)]
  have hi : i%(2^(k+1)*2)=i%2^(k+1) ∨ i%(2^(k+1)*2)=i%2^(k+1)+2^(k+1) := by
    exact_mod_cast splitDigit i ((2:ℕ)^(k+1)) (by positivity)
  have hc := splitDigit c (2^(k+1)) (by positivity)
  have hb := splitDigit b (2^(k+1)) (by positivity)
  simp only [children,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,Nat.cast_pow,Nat.cast_ofNat]
  grind
lemma member (L r i : ℕ) (c b : ℤ)
    (test : ∀ k : ℕ, Z (2^(k+2)) (c%2^(k+2)) (b%2^(k+2)) (r+L*(i%2^(k+2)))=true)
    (k : ℕ) : (i%2^(k+1),c%2^(k+1),b%2^(k+1)) ∈ tree L r (c%2) (b%2) k := by
  induction k with
  | zero =>
    simp [tree]
    omega
  | succ k ih =>
    rw [tree]
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,ih,grow i c b k⟩,test k⟩
def rel (l : ℤ) (v w : V) := v.1 ≡ w.1 [ZMOD l] ∧
  v.2.1 ≡ w.2.1 [ZMOD l] ∧ v.2.2 ≡ w.2.2 [ZMOD l]
lemma transfer {l c b d e : ℤ} (hc : c ≡ d [ZMOD l]) (hb : b ≡ e [ZMOD l])
    (m : ℕ) : rel l (T c b m) (T d e m) := by
  suffices ∀ j k, rel l (row c b m j k) (row d e m j k) from this 0 _
  intro j k
  induction k generalizing j with
  | zero => exact ⟨.refl _,.refl _,.refl _⟩
  | succ k ih =>
    obtain ⟨x,y,z⟩ := ih (j+1)
    rw [row,row]
    exact ⟨(Int.ModEq.refl _).sub z,x.sub (hc.mul z),y.sub (hb.mul z)⟩
lemma finalChecks (c b : ℤ) (hc : c%8=7) (hb : b%8=6) :
    w c b 32 % 32 = 8 ∧ w c b 60 % 32 = 16 := by
  let i : Fin 4 := ⟨((c%32)/8).toNat,by omega⟩
  let j : Fin 4 := ⟨((b%32)/8).toNat,by omega⟩
  have h₁ : c ≡ 7+8*i.val [ZMOD 32] := by unfold Int.ModEq;dsimp [i];omega
  have h₂ : b ≡ 6+8*j.val [ZMOD 32] := by unfold Int.ModEq;dsimp [j];omega
  have H (m : ℕ) : w c b m ≡ w (7+8*i.val) (6+8*j.val) m [ZMOD 32] := by
    obtain ⟨x,y,_⟩ := transfer h₁ h₂ m
    exact (h₁.mul x).sub y
  exact ⟨Eq.trans (H 32) (ends i j).1,Eq.trans (H 60) (ends i j).2⟩
end Cubic

open LiftBell Polynomial Finset
namespace Cubic
variable {R : Type*} [CommRing R] [Nontrivial R]
lemma jump (a : R) (P q r : R[X]) (hp : P-1=h a*q+2*r)
    (s : ℕ) (f : R[X]) : (2:R)^(s+2) ∣ E a ((P^(2^(s+2))-1)*f) := by
  let D := P^4-1
  have hh := fourth a _ q r hp
  rw [add_sub_cancel] at hh
  rw [show (2:ℕ)^(s+2)=4*2^s by ring,pow_mul,show P^4=D+1 by simp [D],
    add_pow,sum_range_succ']
  simp only [pow_zero,one_pow,mul_one,Nat.choose_zero_right,Nat.cast_one,add_sub_cancel_right]
  rw [sum_mul,map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [mul_comm (D^_),mul_assoc, ← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  have hc : (2:R)^s ∣ 2^i * ((2^s).choose (i+1):R) := by
    simpa using map_dvd (Nat.castRingHom R) (carry (dvd_refl (2^s)) (Nat.succ_pos i))
  obtain ⟨z,hz⟩ := hc
  obtain ⟨y,hy⟩ := hh (i+1) f
  refine ⟨z*2^i*y,?_⟩
  change _ * E a ((P^4-1)^(i+1)*f) = _
  rw [hy]
  linear_combination 2^i*4*y*hz

lemma prod (a u : R) (L i j : ℕ) :
    E a ((C u * X^L)^i*X^j) = u^i * E a (X^(j+L*i)) := by
  rw [mul_pow,← map_pow,mul_assoc,← pow_mul,← pow_add,add_comm (L*i),
    ← smul_eq_C_mul,map_smul,smul_eq_mul]

lemma descend (a u : R) (L r i : ℕ) (hu : IsUnit u)
    (hp : ∃ q v, C u*X^L-1=h a*q+2*v)
    (hz : E a (X^(r+L*i))=0) (k : ℕ) :
    (2:R)^(k+2) ∣ E a (X^(r+L*(i%2^(k+2)))) := by
  obtain ⟨q,v,hv⟩ := hp
  let P := C u * X^L
  let N := 2^(k+2)
  have H := period a (P^N) (k+2) (jump a P q v hv k) (i/N) (P^(i%N)*X^r)
  rw [← mul_assoc,← pow_mul,← pow_add,add_comm (N*_),
    Nat.mod_add_div,prod,prod,hz,mul_zero,zero_sub,dvd_neg] at H
  exact (hu.pow _).dvd_mul_left.mp H
end Cubic

open LiftBell Polynomial
namespace Cubic
variable {R : Type*} [CommRing R]
def rootEq (a : R) (c b : ℤ) := a^3+(b:R)*a^2+(c:R)*a+1=0
variable {a : R} {c b : ℤ}
lemma parity (ha : rootEq a c b) {i j : ℤ} (hc : c%2=i) (hb : b%2=j) :
    ∃ y : R[X], (C a)^3+C (j:R)*(C a)^2+C (i:R)*C a+1=2*y := by
  have eb : (b:R)=2*((b/2:ℤ):R)+j := by simpa using congrArg (Int.castRingHom R) (show b=2*(b/2)+j by omega)
  have ec : (c:R)=2*((c/2:ℤ):R)+i := by simpa using congrArg (Int.castRingHom R) (show c=2*(c/2)+i by omega)
  unfold rootEq at ha
  rw [eb,ec] at ha
  have H := congrArg (C : R →+* R[X]) ha
  simp only [map_add,map_pow,map_one,map_mul,map_ofNat,map_zero] at H
  refine ⟨-(C ((b/2:ℤ):R)*C a^2+C ((c/2:ℤ):R)*C a),?_⟩
  linear_combination H

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma cert7 (ha : rootEq a c b) (hc : c%2=1) (hb : b%2=0) :
    ∃ q v, X^7-1=h a*q+2*v := by
  obtain ⟨y,hy⟩ := parity ha hc hb
  simp only [Int.cast_zero,Int.cast_one,map_zero,map_one] at hy
  let x := C a
  refine ⟨X^5+X^4+X^3*x^2+X^3+2*X^2*x^2+X^2+X*x^4+3*X*x^2+X+3*x^4+4*x^2+1,y*(X*x^3+3*x^3+5*X*x+x-X-3)+(1+X-2*X*x+x),?_⟩
  unfold h
  rw [map_pow]
  dsimp only [x]
  linear_combination (X*(C a)^3+3*(C a)^3+5*X*(C a)+(C a)-X-3) * hy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma cert9 (ha : rootEq a c b) (hc : c%2=0) (hb : b%2=1) :
    ∃ q v, X^9-C (a^2)=h a*q+2*v := by
  obtain ⟨y,hy⟩ := parity ha hc hb
  simp only [Int.cast_zero,Int.cast_one,map_zero,map_one] at hy
  let x := C a
  refine ⟨X^7+X^6+X^5*x^2+X^5+2*X^4*x^2+X^4+X^3*x^4+3*X^3*x^2+X^3+3*X^2*x^4+4*X^2*x^2+X^2+X*x^6+6*X*x^4+5*X*x^2+X+4*x^6+10*x^4+6*x^2+1,y*(X*x^5+4*x^5-X*x^4-4*x^4+11*X*x^3+14*x^3-12*X*x^2-18*x^2+28*X*x+28*x-39*X-42)+(30*x^2+29*X*x^2+20*X-14*X*x-14*x+21),?_⟩
  unfold h
  rw [map_pow]
  dsimp only [x]
  linear_combination (X*(C a)^5+4*(C a)^5-X*(C a)^4-4*(C a)^4+11*X*(C a)^3+14*(C a)^3-12*X*(C a)^2-18*(C a)^2+28*X*(C a)+28*(C a)-39*X-42) * hy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma cert15 (ha : rootEq a c b) (hc : c%2=0) (hb : b%2=0) :
    ∃ q v, X^15-1=h a*q+2*v := by
  obtain ⟨y,hy⟩ := parity ha hc hb
  simp only [Int.cast_zero,map_zero] at hy
  let x := C a
  refine ⟨X^13+X^12+X^11*x^2+X^11+2*X^10*x^2+X^10+X^9*x^4+3*X^9*x^2+X^9+3*X^8*x^4+4*X^8*x^2+X^8+X^7*x^6+6*X^7*x^4+5*X^7*x^2+X^7+4*X^6*x^6+10*X^6*x^4+6*X^6*x^2+X^6+X^5*x^8+10*X^5*x^6+15*X^5*x^4+7*X^5*x^2+X^5+5*X^4*x^8+20*X^4*x^6+21*X^4*x^4+8*X^4*x^2+X^4+X^3*x^10+15*X^3*x^8+35*X^3*x^6+28*X^3*x^4+9*X^3*x^2+X^3+6*X^2*x^10+35*X^2*x^8+56*X^2*x^6+36*X^2*x^4+10*X^2*x^2+X^2+X*x^12+21*X*x^10+70*X*x^8+84*X*x^6+45*X*x^4+11*X*x^2+X+7*x^12+56*x^10+126*x^8+120*x^6+55*x^4+12*x^2+1,y*(X*x^11+7*x^11+28*X*x^9+56*x^9-X*x^8-7*x^8+126*X*x^7+126*x^7-28*X*x^6-56*x^6+211*X*x^5+127*x^5-126*X*x^4-126*x^4+193*X*x^3+111*x^3-211*X*x^2-127*x^2+192*X*x+138*x-193*X-111)+(55+112*X*x^2+97*X+64*x^2-96*X*x-69*x),?_⟩
  unfold h
  rw [map_pow]
  dsimp only [x]
  linear_combination (X*(C a)^11+7*(C a)^11+28*X*(C a)^9+56*(C a)^9-X*(C a)^8-7*(C a)^8+126*X*(C a)^7+126*(C a)^7-28*X*(C a)^6-56*(C a)^6+211*X*(C a)^5+127*(C a)^5-126*X*(C a)^4-126*(C a)^4+193*X*(C a)^3+111*(C a)^3-211*X*(C a)^2-127*(C a)^2+192*X*(C a)+138*(C a)-193*X-111) * hy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma cert6 (ha : rootEq a c b) (hc : c%2=1) (hb : b%2=1) :
    ∃ q v, X^6-1=h a*q+2*v := by
  obtain ⟨y,hy⟩ := parity ha hc hb
  simp only [Int.cast_one,map_one] at hy
  let x := C a
  refine ⟨X^4+X^3+X^2*x^2+X^2+2*X*x^2+X+x^4+3*x^2+1,y*(x^3-x^2+3*X*x+3*x-3-3*X)+(1+2*X*x^2+2*X+x^2),?_⟩
  unfold h
  rw [map_pow]
  dsimp only [x]
  linear_combination ((C a)^3-(C a)^2+3*X*(C a)+3*(C a)-3-3*X) * hy
end Cubic

open LiftBell Polynomial Finset
namespace Cubic
variable {R : Type*} [CommRing R] {a : R} {c b : ℤ}
def pack (a : R) (v : V) := (v.1:R)+(v.2.1:R)*a+(v.2.2:R)*a^2
lemma forward (ha : rootEq a c b) (s : ℕ) (v : V) :
    pack a (step c b s v)=(s:R)+a*pack a v := by
  simp [pack,step]
  unfold rootEq at ha
  linear_combination -(v.2.2:R)*ha
lemma horner (ha : rootEq a c b) (m j k : ℕ) :
    pack a (row c b m j k) = ∑ i ∈ range k,(Nat.stirlingSecond m (j+i):R)*a^i := by
  induction k generalizing j with
  | zero => simp [pack,row]
  | succ k ih =>
    rw [row,forward ha,ih,Finset.sum_range_succ',mul_sum,add_comm]
    simp only [add_zero,pow_zero,mul_one]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show j+1+i=j+(i+1) by omega,pow_succ];ring
structure Coords (a : R) where
  x : R →ₗ[ℤ] ℤ
  y : R →ₗ[ℤ] ℤ
  z : R →ₗ[ℤ] ℤ
  read : ∀ v, (x (pack a v),y (pack a v),z (pack a v))=v
lemma init (c b : ℤ) :
    T c b 4=(b-6,c*(b-6),7-c+b*(b-6)) := by
  simp [T,row,step,Nat.stirlingSecond]
  constructor <;> ring
variable [Nontrivial R]
lemma unpack (ha : rootEq a c b) (m : ℕ) :
    E a (X^m)=pack a (T c b m) := by
  rw [Epow,touchard,eval_finsetSum,T,horner ha]
  simp [smul_eq_C_mul]
lemma digits (ha : rootEq a c b) (D : Coords a) (k m : ℕ)
    (hd : (2:R)^k ∣ E a (X^m)) :
    ok (2^k) (T c b m)=true := by
  obtain ⟨t,ht⟩ := hd
  rw [unpack ha] at ht
  have H (L : R →ₗ[ℤ] ℤ) : L (pack a (T c b m)) % 2^k=0 := by
    apply Int.emod_eq_zero_of_dvd
    refine ⟨L t,?_⟩
    rw [ht,← Int.cast_ofNat (R:=R) (n:=2),← Int.cast_pow,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
    simp
  rw [← D.read (T c b m)]
  simp only [ok,H,beq_self_eq_true,Bool.and_self]
end Cubic

open Polynomial LiftBell
namespace Cubic
variable {R : Type*} [CommRing R] [Nontrivial R] {a : R} {c b : ℤ}

lemma reduced (ha : rootEq a c b) (D : Coords a) (k m : ℕ)
    (hd : (2:R)^k ∣ E a (X^m)) :
    Z (2^k) (c%2^k) (b%2^k) m=true := by
  have H := digits ha D k m hd
  have Hc : c ≡ c%2^k [ZMOD 2^k] := (Int.emod_emod _ _).symm
  have Hb : b ≡ b%2^k [ZMOD 2^k] := (Int.emod_emod _ _).symm
  obtain ⟨x,y,z⟩ := transfer Hc Hb m
  unfold Int.ModEq at x y z
  unfold Z ok
  rw [← x,← y,← z]
  exact H

lemma short (ha : rootEq a c b) (D : Coords a) (m L : ℕ) {u : R}
    (hp : ∃ q v, C u*X^L-1=h a*q+2*v)
    (hz : E a (X^m)=0) : Z 2 (c%2) (b%2) (m%L)=true := by
  obtain ⟨q,v,hv⟩ := hp
  have H := period a (C u * X^L) 1
    (fun g => by simpa using precision a _ q v hv 1 g) (m/L) (X^(m%L))
  rw [prod,Nat.mod_add_div,hz,mul_zero,zero_sub,dvd_neg] at H
  simpa only [pow_one] using reduced ha D 1 _ H

lemma deep (ha : rootEq a c b) (D : Coords a) (m L r : ℕ) {u : R}
    (hu : IsUnit u) (hp : ∃ q v, C u*X^L-1=h a*q+2*v)
    (hz : E a (X^m)=0) (hr : m%L=r) (k : ℕ) :
    ((m/L)%2^(k+1),c%2^(k+1),b%2^(k+1)) ∈ tree L r (c%2) (b%2) k := by
  refine member L r (m/L) c b (fun j => reduced ha D _ _ ?_) k
  apply descend a u L r (m/L) hu hp _ j
  rwa [← hr,Nat.mod_add_div]

lemma finish (ha : rootEq a c b) (D : Coords a)
    (hp : ∃ q v, X^7-1=h a*q+2*v)
    (hc : c%8=7) (hb : b%8=6) (i : ℕ) (hz : E a (X^(4+7*(4*i)))=0) :
    4+7*(4*i)=4 ∧ b=6 ∧ c=7 := by
  let L : R →ₗ[ℤ] ℤ := c • D.x - D.y
  have he (m : ℕ) : L (E a (X^m))=w c b m := by
    rw [unpack ha]
    have H := D.read (T c b m)
    exact congrArg (fun v : V => c*v.1-v.2.1) H
  by_cases e : i=0
  · subst i
    change E a (X^4)=0 at hz
    rw [unpack ha] at hz
    have H := D.read (T c b 4)
    rw [hz,map_zero,map_zero,map_zero,init] at H
    simp only [Prod.mk.injEq] at H
    have eb : b=6 := by omega
    rw [eb] at H
    simp at H
    exact ⟨rfl,eb,by omega⟩
  obtain ⟨q,v,hv⟩ := hp
  obtain ⟨hw,ht⟩ := finalChecks c b hc hb
  exfalso
  refine exclude a L (X^7) (X^4) q v hv ?_ ?_ ?_ i e ?_
  · rw [he,w,init];simp
  · rw [← pow_mul,← pow_add,he]
    change ∃ t : ℤ, w c b 32 = 8*(2*t+1)
    exact ⟨(w c b 32)/16,by omega⟩
  · rw [← pow_mul,← pow_mul,← pow_add,← pow_add,he,he]
    change 32 ∣ w c b 60-2*w c b 32
    omega
  · rwa [← pow_mul,← pow_add,add_comm]
end Cubic

open LiftBell Polynomial
namespace Cubic
theorem classify {R : Type} [CommRing R] [Nontrivial R] {c b : ℤ} (a : R)
    (ha : rootEq a c b) (D : Coords a) (m : ℕ) (hz : E a (X^m)=0) :
    m=4 ∧ b=6 ∧ c=7 := by
  rcases show c%2=0 ∨ c%2=1 by omega with hc|hc <;>
    rcases show b%2=0 ∨ b%2=1 by omega with hb|hb
  · have hp : ∃ q v, C (1:R)*X^15-1=h a*q+2*v := by
      simpa only [map_one,one_mul] using cert15 ha hc hb
    have H := short ha D m 15 hp hz
    rw [hc,hb] at H
    have hr := base15 ⟨m%15,by omega⟩ H
    have G := deep ha D m 15 8 isUnit_one hp hz hr 4
    rw [hc,hb,tree15] at G
    exact absurd G (List.not_mem_nil)
  · let z := -(a^2+(b:R)*a+c)
    have hinv : z*a=1 := by
      unfold rootEq at ha
      dsimp [z]
      linear_combination -ha
    have hu : IsUnit (z^2) := (show IsUnit z from ⟨⟨z,a,hinv,by rwa [mul_comm]⟩,rfl⟩).pow _
    have hp : ∃ q v, C (z^2)*X^9-1=h a*q+2*v := by
      obtain ⟨q,v,he⟩ := cert9 ha hc hb
      refine ⟨C (z^2)*q,C (z^2)*v,?_⟩
      have hh : C (z^2)*C (a^2)=1 := by rw [← map_mul,← mul_pow,hinv,one_pow,map_one]
      linear_combination C (z^2)*he + hh
    have H := short ha D m 9 hp hz
    rw [hc,hb] at H
    have hr := base9 ⟨m%9,by omega⟩ H
    have G := deep ha D m 9 5 hu hp hz hr 1
    rw [hc,hb,tree9] at G
    exact absurd G List.not_mem_nil
  · have hp : ∃ q v, C (1:R)*X^7-1=h a*q+2*v := by
      simpa only [map_one,one_mul] using cert7 ha hc hb
    have H := short ha D m 7 hp hz
    rw [hc,hb] at H
    have hr : m%7=4 := base7 ⟨m%7,by omega⟩ H
    have G := deep ha D m 7 4 isUnit_one hp hz hr 3
    rw [hc,hb,tree7] at G
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at G
    norm_num at G
    have he : m=4+7*(4*(m/28)) := by omega
    rw [he] at hz ⊢
    exact finish ha D (cert7 ha hc hb) (by omega) (by omega) _ hz
  · have hp : ∃ q v, C (1:R)*X^6-1=h a*q+2*v := by
      simpa only [map_one,one_mul] using cert6 ha hc hb
    have H := short ha D m 6 hp hz
    rw [hc,hb,base6 ⟨m%6,by omega⟩] at H
    contradiction
end Cubic

open Polynomial LiftBell Finset
namespace Cubic
lemma fromInt (g : ℤ[X]) (i : ℤ) : AdjoinRoot.mk g (C i)=i := by
  have H := C_eq_intCast (R:=ℤ) i
  rw [Int.cast_id] at H
  rw [H,map_intCast]
noncomputable def coords {g : ℤ[X]} (hm : g.Monic) (hg : g.degree=3) :
    Coords (AdjoinRoot.root g) where
  x := (lcoeff ℤ 0).comp (AdjoinRoot.modByMonicHom hm)
  y := (lcoeff ℤ 1).comp (AdjoinRoot.modByMonicHom hm)
  z := (lcoeff ℤ 2).comp (AdjoinRoot.modByMonicHom hm)
  read := by
    rintro ⟨i,j,k⟩
    let f : ℤ[X] := C i+C j*X+C k*X^2
    have H : pack (AdjoinRoot.root g) (i,j,k) = AdjoinRoot.mk g f := by
      simp only [f,pack,fromInt,map_add,map_mul,map_pow,AdjoinRoot.mk_X]
    have hl : f.degree < g.degree := by
      rw [hg]
      unfold f
      compute_degree!
    simp only [H,LinearMap.comp_apply,AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hm).mpr hl,lcoeff_apply]
    simp only [f,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow]
    norm_num

lemma specialize (n : ℕ) (b c : ℤ)
    (hd : X^3+C b*X^2+C c*X+1 ∣ normalized ℤ n)
    (classify : ∀ {R : Type} [CommRing R] [Nontrivial R] (a : R),
      rootEq a c b → Coords a → E a (X^(n+1))=0 → n+1=4 ∧ b=6 ∧ c=7) :
    n=3 ∧ b=6 ∧ c=7 := by
  let g : ℤ[X] := X^3+C b*X^2+C c*X+1
  have hg : g.degree=3 := by unfold g;compute_degree!
  have hm : g.Monic := by
    refine monic_of_degree_le 3 (by simpa using hg.le) ?_
    simp only [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
    norm_num
  let := AdjoinRoot.nontrivial g (by rw [hg];decide)
  let a := AdjoinRoot.root g
  have ha : rootEq a c b := by
    have H := AdjoinRoot.mk_self (f:=g)
    change AdjoinRoot.mk g (X^3+C b*X^2+C c*X+1)=0 at H
    simpa only [rootEq,a,fromInt,map_add,map_one,map_mul,map_pow,AdjoinRoot.mk_X]
      using H
  have hdiv : g ∣ touchard ℤ (n+1) := by
    rw [← normalized_mul_X];exact dvd_mul_of_dvd_right hd _
  obtain ⟨q,hq⟩ := hdiv
  have H : AdjoinRoot.mk g (touchard ℤ (n+1))=0 := by
    rw [hq,map_mul,AdjoinRoot.mk_self,zero_mul]
  have hz : E a (X^(n+1))=0 := by
    rw [Epow,touchard,eval_finsetSum]
    simpa [touchard,smul_eq_C_mul,C_eq_natCast,AdjoinRoot.mk_X,a] using H
  obtain ⟨he,hb,hc⟩ := classify a ha (coords hm hg) hz
  exact ⟨by omega,hb,hc⟩
end Cubic

open LiftBell Polynomial Finset
namespace Cubic
theorem cubic (n : ℕ) (b c : ℤ)
    (hd : X^3+C b*X^2+C c*X+1 ∣ normalized ℤ n) : n=3 ∧ b=6 ∧ c=7 := by
  apply specialize n b c hd
  intro R _ _ a ha D hz
  exact classify a ha D (n+1) hz

theorem cubic_iff (n : ℕ) (b c : ℤ) :
    X^3+C b*X^2+C c*X+1 ∣ normalized ℤ n ↔ n=3 ∧ b=6 ∧ c=7 := by
  refine ⟨cubic n b c,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  apply dvd_of_eq
  simp [normalized,sum_range_succ,Nat.stirlingSecond]
  ring
end Cubic

theorem OMA.solution : OMA.R_mo_515444_R1_H2_R1.H1 := by
  intro n b c hn _ _ hd
  have H := Cubic.cubic n b c hd
  omega
