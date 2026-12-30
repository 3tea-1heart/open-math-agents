import OMAStatements.S_oeis_a338184
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
open OMA.S_oeis_a338184 PowerSeries Finset Filter
noncomputable section
abbrev R := PowerSeries ℤ
abbrev S := PowerSeries (ZMod 2)

def D (A : R) (n : ℕ) := ∏ k ∈ range n, (1+X^(k+1)*A)
def W (A : R) (n : ℕ) :=
  (-1:R)^n*X^(n*(n+1)/2)*A^(n+1)*Ring.inverse (D A (n+1))
def V (A : R) (n : ℕ) := W A n * (1+X^(n+1)*A)

-- Removing the last denominator factor gives a two-term recursion.
lemma dropLast (A n) :
    V A n = (-1:R)^n*X^(n*(n+1)/2)*A^(n+1)*Ring.inverse (D A n) := by
  have u (j) : IsUnit (D A j) := isUnit_iff_constantCoeff.mpr (by simp [D])
  have e : Ring.inverse (D A (n+1)) * (1+X^(n+1)*A) = Ring.inverse (D A n) := by
    apply (u n).mul_right_cancel
    rw [mul_assoc,mul_comm (1+_),← show D A (n+1) = D A n*(1+X^(n+1)*A)
      from prod_range_succ _ _,Ring.inverse_mul_cancel _ (u _),Ring.inverse_mul_cancel _ (u _)]
  rw [V,W,mul_assoc,e]
lemma start (A) : V A 0 = A := by rw [dropLast]; simp [D]
lemma step (A n) : V A (n+1) = -(X^(n+1)*A)*W A n := by
  have e : (n+1)*(n+1+1)/2 = n*(n+1)/2+(n+1) := by
    rw [show (n+1)*(n+1+1)=n*(n+1)+2*(n+1) by ring,Nat.add_mul_div_left _ _ (by omega)]
  rw [dropLast,e,pow_add,W]
  ring

lemma twice (A) (h : rhsSeries A=1) (m) :
    coeff m A + coeff m (1:R) = 2*coeff m (∑ n ∈ range (m+1), V A n) := by
  have e := congrArg (coeff m) h
  rw [rhsSeries,coeff_mk] at e
  have a (n) : W A n = V A n + V A (n+1) := by rw [step,V]; ring
  change ∑ n ∈ range (m+1), coeff m (W A n) = _ at e
  have b : coeff m (V A (m+1)) = 0 := by
    rw [step,neg_mul,map_neg,mul_assoc,coeff_X_pow_mul',if_neg (by omega),neg_zero]
  simp only [a,map_add,sum_add_distrib] at e
  rw [sum_range_succ' (fun n => coeff m (V A n)),sum_range_succ _ m,b,start] at e
  rw [map_sum,sum_range_succ',start]
  omega

-- Tilt the nth term by X^(j*n). Each increment of j exposes
-- one Euler factor, with the boundary term past the requested degree.
lemma euler (t : ℕ → S) (z : t 0 = 1)
    (h : ∀ n, t (n+1)*(1-X^(n+1)) = -(X^(n+1))*t n) (m : ℕ) :
    coeff m (∑ n ∈ range (m+1), t n) = coeff m (pentagonalSeries (ZMod 2)) := by
  let U (j n : ℕ) := t n*((X:S)^j)^n
  let F j := ∑ n ∈ range (m+1), U j n
  have recu (j n) : U j (n+1) - U (j+1) (n+1) = -(X^(j+1))*U (j+1) n := by
    unfold U
    rw [pow_succ X j,mul_pow,mul_pow]
    linear_combination (X^j)^(n+1)*h n
  have shift (j) : F j - (1-X^(j+1))*F (j+1) = X^((j+1)*(m+1))*t m := by
    have a := sum_congr (s₁:=range m) rfl (fun n _ => recu j n)
    rw [sum_sub_distrib,← mul_sum] at a
    have b : F j - F (j+1) = -(X^(j+1))*∑ n ∈ range m, U (j+1) n := by
      unfold F
      rw [sum_range_succ',sum_range_succ' (U (j+1)),show U j 0=U (j+1) 0 by simp [U],
        add_sub_add_right_eq_sub,a]
    have c : F (j+1) = (∑ n ∈ range m, U (j+1) n) + t m*(X^(j+1))^m :=
      sum_range_succ _ _
    rw [pow_mul X (j+1)]
    linear_combination b + X^(j+1)*c
  let P (j) := ∏ n ∈ range j, (1-(X:S)^(n+1))
  have eq (j) : coeff m (∑ n ∈ range (m+1), t n) = coeff m (P j*F j) := by
    induction j with
    | zero => simp [F,P,U]
    | succ j ih =>
      rw [ih,show P (j+1)=P j*(1-X^(j+1)) from prod_range_succ _ _,mul_assoc]
      apply sub_eq_zero.mp
      rw [← map_sub,← mul_sub,shift,mul_left_comm,coeff_X_pow_mul',if_neg (by nlinarith)]
  obtain ⟨j,b,l⟩ := ((tendsto_finset_range.eventually
    (coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) m)).and (eventually_gt_atTop m)).exists
  rw [eq j,← b]
  unfold F
  rw [mul_sum,map_sum,sum_eq_single_of_mem 0 (by simp)]
  · simp [U,P,z]
  intro i _ hi
  rw [show P j*U j i = P j*t i*X^(j*i) by unfold U; rw [pow_mul,mul_assoc],
    coeff_mul_X_pow',if_neg (by have := Nat.pos_of_ne_zero hi; nlinarith)]

theorem OMA.solution : type_of% @OMA.S_oeis_a338184.main := by
  intro A h n hn
  let red := PowerSeries.map (Int.castRingHom (ZMod 2))
  have two : (2:S)=0 := by
    rw [show (2:S)=C 2 from rfl,show (2:ZMod 2)=0 by decide,map_zero]
  have a : red A = 1 := by
    ext i
    apply sub_eq_zero.mp
    rw [← map_sub]
    have g : red A-1=red (A-1) := by rw [map_sub,map_one]
    rw [g,coeff_map,map_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by have := twice A h i; omega)
  let t (i : ℕ) := red (V A i)
  have z : t 0=1 := by unfold t;rw [start,a]
  have q (i) : t (i+1)*(1-X^(i+1)) = -(X^(i+1))*t i := by
    have hx : red X=X := map_X _
    unfold t
    rw [step,V,map_mul,map_neg,map_mul,map_pow,hx,a,mul_one,map_mul,map_add,map_one,
      map_mul,map_pow,hx,a,mul_one]
    linear_combination (X^(2*(i+1))*red (W A i))*two
  have g := euler t z q n
  unfold t at g
  rw [← map_sum,coeff_map] at g
  have b : IsGenPentagonal n ↔ n ∈ Set.range pentagonal := by
    constructor
    · rintro ⟨k,e⟩
      exact ⟨k,by have := two_mul_natCast_pentagonal k;omega⟩
    rintro ⟨k,rfl⟩
    exact ⟨k,two_mul_natCast_pentagonal k⟩
  have p := twice A h n
  rw [coeff_one,if_neg (by omega)] at p
  have u : ((2:ℕ):ℤ) ∣ coeff n (∑ i ∈ range (n+1), V A i) ↔ ¬IsGenPentagonal n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 2,b]
    exact (congrArg (· = 0) g).to_iff.trans (coeff_pentagonalSeries_eq_zero_iff _)
  rw [add_zero] at p
  rw [p]
  generalize coeff n (∑ i ∈ range (n+1), V A i) = k at u ⊢
  norm_num at u
  have v : (2*k%4=2 ↔ ¬2 ∣ k) ∧ (2*k%4=0 ↔ 2 ∣ k) := by omega
  simpa only [u,not_not] using v
