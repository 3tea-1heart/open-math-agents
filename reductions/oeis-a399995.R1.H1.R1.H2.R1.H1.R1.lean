import OMAReductions.R_oeis_a399995_R1_H1_R1_H2_R1
import Mathlib

/-!
# Completed triples and nonempty remainders at record times
Credit: @Zihanbubu.
Uses the transfer lemma of @shika198610 in PR #388070.
Source: https://oeis.org/A399995, including the million-term table by
Sean A. Irvine. Finite data guided the choice of shift, not the proof.

Each value supplies disjoint triples of visits and at most one
nonempty remainder. Count pairs of a remainder and a marked slot,
allowing six marks per complete triple, one per position and 32 extra.
The proposed product estimate forgets the order of visits and does
not distinguish the two sizes of nonempty remainders in its first factor.
-/

namespace OMA.R_oeis_a399995_R1_H1_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a399995

def H1 : Prop :=
  ∀ l : List ℕ,
    let c := fun i : ℕ => (l.take i).count (l.getD i 0)
    let T := (l.toFinset.filter fun x => l.count x % 3 ≠ 0).card
    let G := ∑ x ∈ l.toFinset, l.count x / 3
    l.length + (∑ i ∈ range l.length, if c i % 3 = 0 then 1 else 0) =
      (∑ i ∈ range l.length, if c i % 3 = 1 then 1 else 0) + 2*T + 3*G

def H2 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 0 < r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    let T := (l.toFinset.filter fun x => l.count x % 3 ≠ 0).card
    let G := ∑ x ∈ l.toFinset, l.count x / 3
    (24*r + 14*max 1 (r/22-3) + 196)^2 ≤ 784*T*(6*G + r + 32)

theorem triples : H1 := by
  intro l
  have h := OMA.R_oeis_a399995_R1_H1_R1_H2_R1.transfer
    (fun n => 1 + if n % 3 = 0 then 1 else 0)
    (fun n => if n % 3 = 1 then 1 else 0)
    (fun n => 2 * (if n % 3 ≠ 0 then 1 else 0) + 3 * (n / 3))
    rfl (by intro n; split_ifs <;> omega) l
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  dsimp only
  simpa only [add_assoc, ← sum_filter, sum_const, smul_eq_mul, mul_one] using h

private lemma length_eq (n : ℕ) : (lists n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lists, ih]

private lemma paired (T G r q : ℕ)
    (h : (24*r + 14*q + 196)^2 ≤ 784*T*(6*G + r + 32)) :
    24*r + 14*q + 196 ≤ 7*(4*T + (6*G + r + 32)) := by
  have bound (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
    rcases le_total a b with ab | ab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ab
      nlinarith
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ab
      nlinarith
  have upper : 784*T*(6*G+r+32) ≤ (7*(4*T + (6*G+r+32)))^2 := by
    nlinarith only [bound (4*T) (6*G+r+32)]
  by_contra! lt
  have bad := Nat.pow_lt_pow_left lt (by decide : (2:ℕ) ≠ 0)
  exact (not_le_of_gt bad) (h.trans upper)

theorem main : H1 → H2 → OMA.R_oeis_a399995_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ r hr record high
  have eq := h₁ (lists (r-1))
  have h := h₂ r hr record high
  dsimp only at h eq ⊢
  have est := paired _ _ _ _ h
  have len : (lists (r-1)).length = r := by rw [length_eq]; omega
  omega

end OMA.R_oeis_a399995_R1_H1_R1_H2_R1_H1_R1
