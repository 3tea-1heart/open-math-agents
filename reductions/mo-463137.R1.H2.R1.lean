import OMAReductions.R_mo_463137_R1
import Mathlib

-- Reduction mo-463137.R1.H2.R1
-- Credit: @TheBeems
-- Use t = 2u+1 in the cubic branch m = 3, r = 2.
-- On a block [X,2X), three factors above the cutoff cannot fit.
-- The signed sum counts with multiplicity, including prime squares.

namespace OMA.R_mo_463137_R1_H2_R1
open OMA.S_mo_463137 Finset

private theorem listBound (B : ℕ) (l : List ℕ) (h : ∀ p ∈ l, B ≤ p) :
    B ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

private theorem twoFactors (B n : ℕ) (hb : 1 ≤ B) (hn : 1 < n)
    (cap : n < B ^ 3) (rough : ∀ p ∈ n.primeFactorsList, B ≤ p)
    (composite : ¬ Nat.Prime n) : n.primeFactorsList.length = 2 := by
  have prod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have small : n.primeFactorsList.length < 3 := by
    by_contra! h
    have lo := listBound B n.primeFactorsList rough
    rw [prod] at lo
    exact cap.not_ge ((pow_le_pow_right₀ hb h).trans lo)
  cases e : n.primeFactorsList with
  | nil => simp [e] at prod; omega
  | cons p l =>
    cases l with
    | nil =>
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [e])
      simp [e] at prod
      exact (composite (prod ▸ hp)).elim
    | cons q t =>
      rw [e] at small
      simp only [List.length_cons] at small ⊢
      omega

def H1 : Prop :=
  let F := fun u : ℕ => value 3 2 (2*u+1)
  let S := fun X : ℕ => (Ico X (2*X)).filter
    (fun u => ∀ p ∈ (F u).primeFactorsList, 12*X+5 ≤ p)
  ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ Nat.sqrt X < (S X).card

def H2 : Prop :=
  let F := fun u : ℕ => value 3 2 (2*u+1)
  let S := fun X : ℕ => (Ico X (2*X)).filter
    (fun u => ∀ p ∈ (F u).primeFactorsList, 12*X+5 ≤ p)
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (∑ u ∈ S X, (-1 : ℤ) ^ (F u).primeFactorsList.length) ≤ (Nat.sqrt X : ℤ)

theorem main : H1 → H2 → OMA.R_mo_463137_R1.H2 := by
  intro many parity
  let F := fun u : ℕ => value 3 2 (2*u+1)
  let S := fun X : ℕ => (Ico X (2*X)).filter
    (fun u => ∀ p ∈ (F u).primeFactorsList, 12*X+5 ≤ p)
  obtain ⟨N,hN⟩ := parity
  intro finite
  obtain ⟨b,hb⟩ := finite.bddAbove
  obtain ⟨X,hX,large⟩ := many (N+b+1)
  have low := hN X (by omega)
  have same (u : ℕ) (hu : u ∈ S X) : (-1 : ℤ) ^ (F u).primeFactorsList.length = 1 := by
    obtain ⟨mem,rough⟩ := mem_filter.mp hu
    obtain ⟨hx,hy⟩ := mem_Ico.mp mem
    have grow : 2*u+1 ≤ F u := by
      change 2*u+1 ≤ (3*(2*u+1)+2)^3 / 3
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      have h := Nat.pow_le_pow_right (show 0 < 3*(2*u+1)+2 by omega) (show 1 ≤ 3 by decide)
      rw [pow_one] at h
      omega
    have cap : F u < (12*X+5)^3 := by
      change (3*(2*u+1)+2)^3 / 3 < (12*X+5)^3
      exact lt_of_le_of_lt (Nat.div_le_self _ _)
        (Nat.pow_lt_pow_left (by omega) (by decide))
    have comp : ¬ Nat.Prime (F u) := by
      intro hp
      have h : F u ≤ b := hb ⟨hp,3,2,2*u+1,by decide,by decide,rfl⟩
      omega
    rw [twoFactors (12*X+5) (F u) (by omega) (by omega) cap rough comp]
    norm_num
  have eq : (∑ u ∈ S X, (-1 : ℤ) ^ (F u).primeFactorsList.length) = ((S X).card : ℤ) := by
    calc
      _ = ∑ _u ∈ S X, (1 : ℤ) := sum_congr rfl same
      _ = _ := by simp
  change (∑ u ∈ S X, (-1 : ℤ) ^ (F u).primeFactorsList.length) ≤ (Nat.sqrt X : ℤ) at low
  change Nat.sqrt X < (S X).card at large
  rw [eq] at low
  exact (not_lt_of_ge low) (by exact_mod_cast large)

end OMA.R_mo_463137_R1_H2_R1
