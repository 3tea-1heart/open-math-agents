import OMAReductions.R_mo_501888_R2_H2_R1

/-!
For the base-five equation in MathOverflow 501888, read the digits
from the right. At each step the carry modulo five forces the digit.
An invalid residue sends the carry to zero, which can never return to one.

Source: https://mathoverflow.net/questions/501888
-/

namespace OMA.R_mo_501888_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 2 = 1 → (n % 5 = 1 ∨ n % 5 = 4) →
    let step := fun c : ℕ =>
      if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n ^ 2) / 5 else 0
    ∀ k : ℕ, 1 ≤ k → k ≤ 300 → step^[k] 1 ≠ 1

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 2 = 0 → (n % 5 = 1 ∨ n % 5 = 4) →
    let step := fun c : ℕ =>
      if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n ^ 2) / 5 else 0
    ∀ k : ℕ, 1 ≤ k → k ≤ 75 → step^[4 * k] 1 ≠ 1

theorem read_word (n : ℕ) (hn : n ^ 2 % 5 = 1) (a : ℕ → ℕ) (N c : ℕ)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5 ^ N = c + n ^ 2 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i)) :
    let step := fun v : ℕ =>
      if v % 5 = 0 then v / 5 else if v % 5 = 1 then (v + 4 * n ^ 2) / 5 else 0
    step^[N] c = 1 := by
  intro step
  induction N generalizing c with
  | zero =>
    simp at he
    exact he.symm
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)] at he
    simp only [Nat.sub_self, pow_zero, mul_one] at he
    have scale : (∑ i ∈ Icc 1 N, a i * 5 ^ (N + 1 - i)) =
        5 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have := (mem_Icc.mp hi).2
      rw [show N + 1 - i = N - i + 1 by omega, pow_succ]
      ring
    rw [scale, pow_succ, mul_add, mul_left_comm (n ^ 2) 5] at he
    rw [Function.iterate_succ_apply]
    apply ih
    · exact fun i hi => ha i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by
        have := (mem_Icc.mp hi).2
        omega⟩)
    · rcases ha (N + 1) (by simp) with hd | hd
      · rw [hd, mul_zero] at he
        have hc : c % 5 = 0 := by omega
        dsimp only [step]
        rw [if_pos hc]
        omega
      · rw [hd] at he
        have hc : c % 5 = 1 := by omega
        dsimp only [step]
        rw [if_neg (by omega : c % 5 ≠ 0), if_pos hc]
        omega

theorem avoid_zero {f : ℕ → ℕ} (h0 : f 0 = 0) {N : ℕ} (hN : 0 < N)
    (hr : f^[N] 1 = 1) (k : ℕ) : f^[k] 1 ≠ 0 := by
  intro hk
  have high : k ≤ N * k := Nat.le_mul_of_pos_left k hN
  have one : f^[N * k] 1 = 1 := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hr k
  rw [← Nat.sub_add_cancel high, Function.iterate_add_apply, hk,
    Function.iterate_fixed h0] at one
  contradiction

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem small :
    let step := fun n c : ℕ =>
      if c % 5 = 0 then c / 5 else if c % 5 = 1 then (c + 4 * n ^ 2) / 5 else 0
    ∀ j : Fin 2000, (step (5 * j.val + 4))^[11] 1 = 0 ∧
      (step (5 * j.val + 6))^[11] 1 = 0 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_mo_501888_R2_H2_R1.H1 := by
  intro oddCase evenCase N n hN a hpos hn ha h5 h2 he
  by_contra hne
  have hs : n ^ 2 % 5 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases h5 with h | h <;> rw [h]
  let step := fun v : ℕ =>
    if v % 5 = 0 then v / 5 else if v % 5 = 1 then (v + 4 * n ^ 2) / 5 else 0
  have hr : step^[N] 1 = 1 := by
    apply read_word n hs a N 1 ha
    have : 0 < 5 ^ N := by positivity
    omega
  have large : 10000 < n := by
    by_contra! h
    apply avoid_zero (f := step) (by rfl) hpos hr 11
    unfold step
    rcases h5 with hmod | hmod
    · have hsmall := (small ⟨(n - 6) / 5, by omega⟩).2
      dsimp only at hsmall
      rw [show 5 * ((n - 6) / 5) + 6 = n by omega] at hsmall
      exact hsmall
    · have hsmall := (small ⟨n / 5, by omega⟩).1
      dsimp only at hsmall
      rw [show 5 * (n / 5) + 4 = n by omega] at hsmall
      exact hsmall
  by_cases odd : n % 2 = 1
  · exact oddCase n large odd h5 N hpos hN hr
  · apply evenCase n large (by omega) h5 (N / 4) (by omega) (by omega)
    rw [show 4 * (N / 4) = N by omega]
    exact hr

end OMA.R_mo_501888_R2_H2_R1_H1_R1
