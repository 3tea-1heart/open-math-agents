import OMAReductions.R_oeis_a383730_R2_H2_R1_H1_R1
import Mathlib

/-!
# Sparse variation of the bidirectional Recamán walk
Credit: @Zihanbubu. Source: https://oeis.org/A383730.
Uses @Qwert-ly's step and fallback identities in R2 and the
triangular clock bound proved in the parent reduction.

Add back the signed schedule. The resulting coordinate can move
only on a first visit. Sampling the original walk at m+1 arbitrary
ordered times costs at most 4m(m+1) in variation from this correction.
-/

namespace OMA.R_oeis_a383730_R2_H2_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a383730
open OMA.R_oeis_a383730_R2_H2_R1_H1_R1 (blocks clock mono_sites)

def H1 : Prop :=
  ∀ m n : ℕ, n < m*(m+1)/2 → t (n+1) ≤ m

def H2 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M, ∃ f : ℕ → ℕ, Monotone f ∧ f m ≤ m*(m+1)/2 ∧
    K*(m+1)^2 < ∑ j ∈ range m, (a (f (j+1)) - a (f j)).natAbs

theorem main : H1 → H2 → OMA.R_oeis_a383730_R2_H2_R1_H1_R1.H1 := by
  intro size mesh K
  obtain ⟨M, hM⟩ := mesh (2*K+4)
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨f, hf, cap, hv⟩ := hM m hm
  let T := fun r : ℕ => r*(r+1)/2
  let P := fun n : ℕ => ∑ i ∈ range n, (t (i+1) : ℤ) * (-1)^i
  let X := fun n => a n + P n
  let C := fun n => (pre n).toFinset.card
  have inc : StrictMono T := blocks.1
  have bound (n : ℕ) (h : n ≤ T m) : (P n).natAbs ≤ 2*(m+1) := by
    obtain ⟨r, h₁, h₂⟩ := blocks.2 n
    have hr := inc.le_iff_le.mp (show T r ≤ T m from h₁.trans h)
    exact (clock r n h₁ h₂).trans (by omega)
  have one (n : ℕ) (h : n < T m) :
      (X (n+1)-X n).natAbs + 2*m*C n ≤ 2*m*C (n+1) := by
    have hp : P (n+1) = P n + (t (n+1) : ℤ) * (-1)^n := by
      simp only [P, sum_range_succ]
    by_cases old : a (n+1) ∈ pre n
    · have ex : X (n+1) = X n := by
        simp only [X, hp, OMA.R_oeis_a383730_R2.fallback n old]
        ring
      rw [ex, sub_self, Int.natAbs_zero, zero_add]
      exact Nat.mul_le_mul_left _ (mono_sites (Nat.le_succ n))
    have ec : C (n+1) = C n + 1 := by
      simp [C, OMA.R_oeis_a383730_R2_H2_R1.extend, old]
    have ed : (a (n+1)-a n).natAbs = t (n+1) := by
      rw [OMA.R_oeis_a383730_R2.step]
      split <;> simp [Int.natAbs_mul, Int.natAbs_pow]
    have ep : (P (n+1)-P n).natAbs = t (n+1) := by
      simp [hp, Int.natAbs_mul, Int.natAbs_pow]
    rw [ec, Nat.mul_add, Nat.mul_one]
    have hs := size m n h
    unfold X
    omega
  have interval (i j : ℕ) (hij : i ≤ j) (hj : j ≤ T m) :
      (X j-X i).natAbs + 2*m*C i ≤ 2*m*C j := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have u := ih (by omega)
      have v := one j (by omega)
      omega
  have sample (j : ℕ) (hj : j ≤ m) :
      (∑ l ∈ range j, (a (f (l+1)) - a (f l)).natAbs) ≤
        2*m*C (f j) + j*(4*(m+1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : f (j+1) ≤ T m := (hf hj).trans cap
      have hi : f j ≤ f (j+1) := hf (Nat.le_succ j)
      have b := bound _ (hi.trans he)
      have c := bound _ he
      have g := interval _ _ hi he
      unfold X at g
      have r := ih (by omega)
      rw [sum_range_succ, Nat.succ_mul j (4*(m+1))]
      omega
  have u := sample m le_rfl
  by_contra! h
  have z : C (f m) ≤ K*(m+1) := (mono_sites cap).trans h
  have e := Nat.mul_le_mul_left (2*m) z
  nlinarith [Nat.zero_le (K*(m+1))]

end OMA.R_oeis_a383730_R2_H2_R1_H1_R1_H1_R1
