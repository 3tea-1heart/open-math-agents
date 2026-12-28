import OMAReductions.R_oeis_a117150_R1_H2_R1_H1_R1
import Mathlib

/-!
# A growth criterion for parity bias of the Beatty orbit
Credit: @Zihanbubu. Sources: https://oeis.org/A117150, https://oeis.org/A117149.
Following the clock-time moment of PR #380006, work entirely in
integer powers. A factor of 2^48 clears an inverse growth factor
and gives the two weights 126 and 0.
-/
namespace OMA.R_oeis_a117150_R1_H2_R1_H1_R1_H1_R1
open Finset Filter OMA.S_oeis_a117150

def H1 : Prop :=
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  ∀ x : ℕ, 100 ≤ x →
    2^48 * (f x)^100 ≤ 2^(if x%2=0 then 126 else 0 : ℕ) * x^100

def H2 : Prop :=
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  ∃ B : ℕ, ∀ n ≥ B, 2^(12*n) ≤ (f^[n] 4)^100

theorem step_bound : H1 := by
  intro x hx
  let k := (x+1)/2
  let z := Nat.sqrt (2*k^2)
  have up : z*z ≤ 2*k^2 := Nat.sqrt_le _
  change 2^48 * (z + (if x%2=0 then x else 0))^100 ≤ _
  by_cases he : x%2=0
  · simp only [if_pos he]
    have a : 2*k=x := by unfold k; omega
    have b : 100*(z+x) ≤ 171*x := by nlinarith [congrArg (fun z : ℕ => z^2) a]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (100:ℕ)^100 by positivity)
    have h := Nat.pow_le_pow_left b 100
    rw [mul_pow, mul_pow] at h
    have c : 2^48*171^100 ≤ (100:ℕ)^100*2^126 := by decide +kernel
    calc
      _ = 2^48 * (100^100 * (z+x)^100) := mul_left_comm _ _ _
      _ ≤ 2^48 * (171^100*x^100) := Nat.mul_le_mul_left _ h
      _ = 2^48*171^100*x^100 := (mul_assoc _ _ _).symm
      _ ≤ _ := by rw [← mul_assoc (100^100)]; exact Nat.mul_le_mul_right _ c
  · simp only [if_neg he,add_zero,pow_zero,one_mul]
    have a : 2*k=x+1 := by unfold k; omega
    have b : 1000*z ≤ 715*x := by
      have hsq : (2*k)^2=(x+1)^2 := congrArg (fun z : ℕ => z^2) a
      have l : 100*(x+1) ≤ 101*x := by omega
      nlinarith [Nat.pow_le_pow_left l 2]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (1000:ℕ)^100 by positivity)
    have h := Nat.pow_le_pow_left b 100
    rw [mul_pow,mul_pow] at h
    have c : 2^48*715^100 ≤ (1000:ℕ)^100 := by decide +kernel
    calc
      _ = 2^48 * (1000^100*z^100) := mul_left_comm _ _ _
      _ ≤ 2^48 * (715^100*x^100) := Nat.mul_le_mul_left _ h
      _ = 2^48*715^100*x^100 := (mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ c

theorem main : H1 → H2 → OMA.R_oeis_a117150_R1_H2_R1_H1_R1.H1 := by
  intro localStep growth
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  let X := fun n : ℕ => f^[n] 4
  let w := fun i : ℕ => if X i % 2 = 0 then (126:ℕ) else 0
  let s := fun i : ℕ => if X i % 2 = 0 then (1:ℤ) else -1
  obtain ⟨B,h⟩ := growth
  let m := B+100
  let K := (X m)^100*2^(48*m)
  have bound (n : ℕ) (hn : m ≤ n) :
      (X n)^100*2^(48*n) ≤ 2^(K + ∑ i ∈ range n, w i) := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right K _))
    | succ n hn ih =>
      have hb : B ≤ n := by unfold m at hn; omega
      have big : 100 ≤ X n := by
        by_contra! hx
        have e : (X n)^100 ≤ 100^100 := Nat.pow_le_pow_left hx.le _
        have l : ((2:ℕ)^12)^100 ≤ 2^(12*n) := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by unfold m at hn; omega)
        exact (show ¬ ((2:ℕ)^12)^100 ≤ 100^100 by decide +kernel) (l.trans ((h n hb).trans e))
      have nxt : X (n+1) = f (X n) := Function.iterate_succ_apply' _ _ _
      have st : 2^48*(f (X n))^100 ≤ 2^(w n)*(X n)^100 := localStep _ big
      rw [sum_range_succ,← add_assoc, pow_add 2 (K+_),Nat.mul_succ,pow_add 2 (48*n),nxt]
      calc
        _ = (2^48*(f (X n))^100)*2^(48*n) := by ac_rfl
        _ ≤ (2^(w n)*(X n)^100)*2^(48*n) := Nat.mul_le_mul_right _ st
        _ = ((X n)^100*2^(48*n))*2^(w n) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  refine ⟨m+2*K,?_⟩
  intro n hn
  have hi : 2^(12*n+48*n) ≤ (2:ℕ)^(K + ∑ i ∈ range n, w i) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (h n (by unfold m at hn; omega))).trans (bound n (by omega))
  have expo := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi
  have linear (i : ℕ) : (w i : ℤ) = 63+63*s i := by
    unfold w s
    split <;> norm_num
  have aux : ((∑ i ∈ range n, w i : ℕ):ℤ) = 63*n+63*(∑ i ∈ range n, s i) := by
    rw [Nat.cast_sum]
    simp_rw [linear]
    rw [sum_add_distrib, ← mul_sum]
    simp [mul_comm]
  change -(3*(n:ℤ)) ≤ 50 * ∑ i ∈ range n, s i
  omega

end OMA.R_oeis_a117150_R1_H2_R1_H1_R1_H1_R1
