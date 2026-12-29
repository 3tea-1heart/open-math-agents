import OMAStatements.S_oeis_a361281
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
The congruences were conjectured by Peter Bala on March 12, 2023 in OEIS
A361281 (OEIS Foundation, CC BY-SA 4.0).
Source: https://oeis.org/A361281/internal
Proof credit: @grp06.

The term of index n-j in the exponential contributes the factor
x^(n-j) G^(n*(n-j))/(n-j)!. After multiplication by n!, this yields the
falling factorial n!/(n-j)! times the degree-j coefficient of F times
G^(n*(n-j)). After writing G = 1 + H, only powers
H^i with i ≤ j contribute to degree j. The outer falling factorial supplies
the factor i! needed to turn the binomial coefficient into a polynomial
in the exponent. A falling factorial is the evaluation of a polynomial.
This gives its congruence for every index j, including the terms that
vanish on the smaller side and can therefore be dropped after the shift.
-/

section

open Finset PowerSeries OMA.S_oeis_a361281


variable {k x y : ℕ}

lemma falling (h : (x : ZMod k) = y) (j : ℕ) :
    (x.descFactorial j : ZMod k) = y.descFactorial j := by
  simpa only [descPochhammer_eval_eq_descFactorial] using
    congrArg ((descPochhammer (ZMod k) j).eval) h

lemma weighted {j i : ℕ} (n : ℕ) (hi : i ≤ j) (h : (x : ZMod k) = y) :
    (n.descFactorial j : ZMod k) * x.choose i =
      (n.descFactorial j : ZMod k) * y.choose i := by
  obtain ⟨q, hq⟩ :=
    (Nat.factorial_dvd_factorial hi).trans (Nat.factorial_dvd_descFactorial n j)
  have factor (t : ℕ) :
      (n.descFactorial j : ZMod k) * (t.choose i : ZMod k) =
        (q : ZMod k) * (t.descFactorial i : ZMod k) := by
    rw [hq, Nat.descFactorial_eq_factorial_mul_choose t i]
    push_cast
    ring
  rw [factor x, factor y, falling h i]


-- The same argument handles the sequence itself and arbitrary series F,G.
lemma periodic (f : ℕ → ℕ → ZMod k)
    (hf : ∀ n j u v : ℕ, (u : ZMod k) = v →
      (n.descFactorial j : ZMod k) * f j u = (n.descFactorial j : ZMod k) * f j v)
    (h : (x : ZMod k) = y) :
    ∑ j ∈ range (x+1), (x.descFactorial j : ZMod k) * f j (x*(x-j)) =
    ∑ j ∈ range (y+1), (y.descFactorial j : ZMod k) * f j (y*(y-j)) := by
  refine sum_congr_of_eq_on_inter (fun j _ hj => ?_) (fun j _ hj => ?_) (fun j hx hy => ?_)
  · simp only [mem_range] at hj
    simp [falling h,Nat.descFactorial_eq_zero_iff_lt.mpr (show y < j by omega)]
  · simp only [mem_range] at hj
    simp [falling h.symm,Nat.descFactorial_eq_zero_iff_lt.mpr (show x < j by omega)]
  · rw [falling h]
    apply hf
    simp only [Nat.cast_mul,Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hx)),
      Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hy)),h]

lemma expandCoeff (F H : PowerSeries ℤ) (hH : constantCoeff H = 0) (m j : ℕ) :
    coeff j (F * (1+H)^m) =
      ∑ i ∈ range (j+1), (m.choose i : ℤ) * coeff j (F * H^i) := by
  rw [add_comm 1 H,add_pow]
  simp only [one_pow,mul_one,mul_sum,map_sum]
  refine sum_congr_of_eq_on_inter (fun i _ hi => ?_) (fun i _ hi => ?_) (fun i _ _ => ?_)
  · simp only [mem_range] at hi
    rw [← map_natCast (PowerSeries.C (R := ℤ)) (m.choose i),← mul_assoc,coeff_mul_C]
    have ho : (j : ℕ∞) < (F * H^i).order :=
      (show (j : ℕ∞) < (i : ℕ∞) from Nat.cast_lt.mpr (by omega : j < i)).trans_le
        ((le_order_pow_of_constantCoeff_eq_zero i hH).trans
          ((le_add_of_nonneg_left (zero_le : 0 ≤ F.order)).trans (le_order_mul _ _)))
    rw [coeff_of_lt_order _ ho,zero_mul]
  · simp only [mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (show m < i by omega)]
  · rw [← map_natCast (PowerSeries.C (R := ℤ)) (m.choose i),← mul_assoc,coeff_mul_C,mul_comm]

lemma a_eq (h : (x : ZMod k) = y) : (a x : ZMod k) = a y := by
  simp only [a,Nat.cast_sum,Nat.cast_mul]
  exact periodic (fun j m => m.choose j) (fun n _ _ _ => weighted n le_rfl) h

theorem OMA.solution : type_of% @OMA.S_oeis_a361281.main := by
  refine ⟨?_,fun n k => a_eq (by simp),?_,?_⟩
  · intro F G hG n k
    simp only [scaledCoeff,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    refine periodic (fun j m => ((coeff j (F * G^m) : ℤ) : ZMod k)) ?_ (by simp)
    intro b j u v h
    let H := G - 1
    have hH : constantCoeff H = 0 := by simp [H,hG,constantCoeff_one]
    rw [show G = 1 + H by rw [add_comm];exact (sub_add_cancel _ _).symm]
    simp only [expandCoeff F H hH,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum,← mul_assoc]
    refine sum_congr rfl fun i hi => ?_
    rw [weighted b (Nat.lt_succ_iff.mp (mem_range.mp hi)) h]
  · intro n
    rw [a_eq (ZMod.natCast_mod n 4).symm]
    have h := Nat.mod_lt n (by decide : 0 < 4)
    generalize n % 4 = r at h ⊢
    interval_cases r <;> decide
  · intro n
    rw [a_eq (show ((5*n+2 : ℕ) : ZMod 5) = ((2 : ℕ) : ZMod 5) by
      rw [← ZMod.natCast_mod,show (5*n+2)%5 = 2 by omega])]
    decide

end
