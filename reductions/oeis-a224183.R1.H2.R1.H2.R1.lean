import OMAReductions.R_oeis_a224183_R1_H2_R1
import Mathlib

/-!
# Negative descent from gaps between nonnegative orbits
Credit: @Zihanbubu. Source: https://oeis.org/A224183.
Inspired by the residue classes of the parent, PR #187502, and its
reference to Terras (1976). Here the clock counts ordinary steps.
On a class modulo 2^k, measure the linear coefficient by evaluating at
two adjacent nonnegative representatives. A contraction for these two
points suffices simultaneously for every negative member of the class.
-/
namespace OMA.R_oeis_a224183_R1_H2_R1_H2_R1
open OMA.S_oeis_a224183 OMA.R_oeis_a224183_R1

def H1 : Prop :=
  ∀ (k : ℕ) (r : ℤ), ∃ d c : ℤ, 0 ≤ d ∧ 0 ≤ c ∧
    ∀ x : ℤ, (2:ℤ)^k ∣ x-r → 2^k * collatz^[k] x = d*x+c

def H2 : Prop :=
  ∀ m : ℕ, 65536 < m → m % 8 = 1 → ∃ k : ℕ,
    let D := (2:ℤ)^k
    let r := (-(m:ℤ)) % D
    collatz^[k] (r+D) - collatz^[k] r < D

theorem descent_of_gap (linear : H1) (gap : H2) (n : ℤ)
    (hn : n < -65536) (hm : n % 8 = 7) :
    ∃ j : ℕ, (collatz^[j] n).natAbs < n.natAbs := by
  obtain ⟨k,h⟩ := gap n.natAbs (by omega) (by omega)
  let D := (2:ℤ)^k
  let r := n % D
  rw [show -(n.natAbs:ℤ)=n by omega] at h
  change collatz^[k] (r+D) - collatz^[k] r < D at h
  have pos : 0 < D := by unfold D; positivity
  obtain ⟨d,c,hd,hc,eq⟩ := linear k r
  have left := eq r (by simp)
  have right := eq (r+D) (by simp [D])
  have slope : collatz^[k] (r+D) - collatz^[k] r = d := by
    apply mul_left_cancel₀ pos.ne'
    change D * collatz^[k] r = _ at left
    change D * collatz^[k] (r+D) = _ at right
    nlinarith
  rw [slope] at h
  have eqn : D * collatz^[k] n = d*n+c := eq n (by
    refine ⟨n/D,?_⟩
    have := Int.emod_add_mul_ediv n D
    change n - n%D = D * (n/D)
    omega)
  have lt : n < collatz^[k] n := by
    apply lt_of_mul_lt_mul_left _ pos.le
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < -n by omega)]
  have := iter_neg k n (by omega)
  exact ⟨k,by omega⟩

theorem affine_formula : H1 := by
  intro k
  induction k with
  | zero =>
    intro r
    exact ⟨1,0,by decide,le_rfl,fun x _ => by simp⟩
  | succ k ih =>
    intro r
    obtain ⟨d,c,hd,hc,eq⟩ := ih (collatz r)
    by_cases hr : r % 2 = 0
    · refine ⟨d,2*c,hd,by omega,?_⟩
      rintro x ⟨t,ht⟩
      rw [pow_succ, mul_right_comm] at ht
      have hx : x%2=0 := by omega
      have e := eq (collatz x) (by
        rw [collatz_even _ hx,collatz_even _ hr]
        exact ⟨t,by omega⟩)
      rw [collatz_even _ hx] at e
      rw [Function.iterate_succ_apply,collatz_even _ hx,pow_succ]
      have a : x=2*(x/2) := by omega
      linear_combination 2*e - d*a
    · have hr' : r % 2 = 1 := by omega
      refine ⟨6*d,2*d+2*c,by omega,?_,?_⟩
      · omega
      rintro x ⟨t,ht⟩
      rw [pow_succ,mul_right_comm] at ht
      have hx : x%2=1 := by omega
      have e := eq (collatz x) (by
        rw [collatz_odd _ hx,collatz_odd _ hr']
        exact ⟨6*t,by linear_combination 3*ht⟩)
      rw [collatz_odd _ hx] at e
      rw [Function.iterate_succ_apply,collatz_odd _ hx,pow_succ]
      linear_combination 2*e

theorem main : H1 → H2 → OMA.R_oeis_a224183_R1_H2_R1.H2 := by
  intro linear gap n hn hm _ _
  exact descent_of_gap linear gap n hn hm

end OMA.R_oeis_a224183_R1_H2_R1_H2_R1
