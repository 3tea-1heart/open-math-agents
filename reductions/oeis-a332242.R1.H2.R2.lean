import OMAReductions.R_oeis_a332242_R1
import Mathlib

/- Use the least-significant-first order of Nat.digits. Ignore the first
floor(k/4) digits entirely. Split what remains after another k digits.
The two tests count overlapping pairs separately in each part. -/
namespace OMA.R_oeis_a332242_R1_H2_R2
open OMA.S_oeis_a332242

private theorem digits_long (k : ℕ) (hk : 10000 < k) :
    3*k < (Nat.digits 10 k.factorial).length := by
  have coarse (n : ℕ) (hn : 999 ≤ n) : 10^(3*(n-999)) ≤ n.factorial := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Nat.sub_self,Nat.mul_zero,pow_zero]
      exact Nat.factorial_pos _
    | succ n hn ih =>
      rw [show 3*(n+1-999) = 3*(n-999)+3 by omega,pow_add,Nat.factorial_succ,
        Nat.mul_comm (n+1)]
      exact Nat.mul_le_mul ih (by omega)
  have fine (n : ℕ) (hn : 3199 ≤ n) : 10^(7*n-9193) ≤ n.factorial^2 := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h := Nat.pow_le_pow_left (coarse 3199 (by decide)) 2
      rw [← pow_mul] at h
      exact h
    | succ n hn ih =>
      rw [show 7*(n+1)-9193 = 7*n-9193+7 by omega,pow_add,Nat.factorial_succ,
        mul_pow,Nat.mul_comm ((n+1)^2)]
      exact Nat.mul_le_mul ih ((by decide : 10^7 ≤ (3200:ℕ)^2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have h := Nat.pow_lt_pow_left
    (Nat.lt_base_pow_length_digits (b:=10) (m:=k.factorial) (by decide)) (by decide : (2:ℕ) ≠ 0)
  rw [← pow_mul] at h
  by_contra! small
  have bound := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ))
    (show (Nat.digits 10 k.factorial).length * 2 ≤ 7*k-9193 by omega)
  exact (not_lt_of_ge (bound.trans (fine k (by omega)))) h

private theorem charge (l : List ℕ) :
    l.length ≤ 2 * (l.filter (· ≠ 0)).length +
      ((l.zip l.tail).filter (fun p => p.1 = 0 ∧ p.2 = 0)).length + 1 := by
  have aux (t : List ℕ) (a : ℕ) :
      t.length ≤ ((a::t).filter (· ≠ 0)).length + (t.filter (· ≠ 0)).length +
        (((a::t).zip t).filter (fun p => p.1 = 0 ∧ p.2 = 0)).length := by
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      have h := ih b
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
        simp [ha,hb] at h ⊢ <;> omega
  cases l with
  | nil => simp
  | cons a t =>
    have h := aux t a
    have sub : (t.filter (· ≠ 0)).length ≤ ((a::t).filter (· ≠ 0)).length := by
      by_cases ha : a = 0 <;> simp [ha]
    simp only [List.length_cons, List.tail_cons]
    omega

private theorem density (l : List ℕ)
    (h : 4 * ((l.zip l.tail).filter (fun p => p.1 = 0 ∧ p.2 = 0)).length ≤ l.length) :
    3 * l.length ≤ 8 * (l.filter (· ≠ 0)).length + 4 := by
  have := charge l
  omega

def H1 : Prop := ∀ k : ℕ, 10000 < k →
  let l := ((Nat.digits 10 k.factorial).drop (k/4)).take k
  4 * ((l.zip l.tail).filter (fun p => p.1 = 0 ∧ p.2 = 0)).length ≤ l.length

def H2 : Prop := ∀ k : ℕ, 10000 < k →
  let l := ((Nat.digits 10 k.factorial).drop (k/4)).drop k
  4 * ((l.zip l.tail).filter (fun p => p.1 = 0 ∧ p.2 = 0)).length ≤ l.length

theorem main : H1 → H2 → OMA.R_oeis_a332242_R1.H2 := by
  intro lo hi k hk eq
  let d := Nat.digits 10 k.factorial
  let r := d.drop (k/4)
  have big : 3*k < d.length := digits_long k hk
  have len : r.length = d.length - k/4 := List.length_drop
  have h1 := density (r.take k) (lo k hk)
  have h2 := density (r.drop k) (hi k hk)
  have count (s : List ℕ) (i : ℕ) :
      ((s.take i).filter (· ≠ 0)).length + ((s.drop i).filter (· ≠ 0)).length =
      (s.filter (· ≠ 0)).length := by
    rw [← List.length_append, ← List.filter_append, List.take_append_drop]
  have a := count r k
  have b := count d (k/4)
  change (d.filter (· ≠ 0)).length = k at eq
  rw [List.length_take] at h1
  rw [List.length_drop] at h2
  unfold r at *
  omega

end OMA.R_oeis_a332242_R1_H2_R2
