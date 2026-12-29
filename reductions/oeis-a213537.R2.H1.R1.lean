import OMAReductions.R_oeis_a213537_R2
import Mathlib

/-!
# A one-third test for records of the Benstock recurrence
Credit: @Zihanbubu. Source: https://oeis.org/A213537.
We use five_mul_jump_le of @sunidhiashtekar (PR #220973), and
rederive the parity and contact observations there for public names.
The contact spacing alone fails near step 492. Small excess over the
lower line suffices in lieu of short spacing.
-/
namespace OMA.R_oeis_a213537_R2_H1_R1
open OMA.S_oeis_a213537

private def A (k : ℕ) := if k%2=0 then k+7 else k+3

private lemma jump (k : ℕ) : d k = Nat.gcd (A k) (b k) := by
  simp [d,b,A]; split <;> simp_all

private lemma parity (k : ℕ) : b k % 2 = k % 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have p : d k % 2 = 1 := by
      by_contra hn
      have dv : 2 ∣ d k := Nat.dvd_of_mod_eq_zero (by omega)
      rw [jump] at dv
      have s := dv.trans (Nat.gcd_dvd_left (A k) (b k))
      have t := dv.trans (Nat.gcd_dvd_right (A k) (b k))
      unfold A at s
      split at s <;> omega
    have le : b k ≤ b (k+1) := by rw [b];omega
    unfold d at p
    omega

private lemma contact {k : ℕ} (h : k%2=0) (e : b k = 2*k+14) : d k = k+7 := by
  rw [jump,A,if_pos h,e,show 2*k+14=(k+7)*2 by omega,Nat.gcd_mul_right_right]

def H1 : Prop :=
  ∀ k : ℕ, 14 ≤ k → ∃ t < k, t%2=0 ∧ b t=2*t+14 ∧
    (k+7 ≤ 3*(t+7) ∨ (2*k+14 ≤ b k ∧ b k ≤ 2*k+6+(t+7)))

def H2 : Prop := ∀ k : ℕ, 14 ≤ k → 2*b k < 7*(k+3)

def H3 : Prop := ∀ k : ℕ, 14 ≤ k → k%2=1 → 2*b k ≠ 5*(k+3)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213537_R2.H1 := by
  intro cover envelope avoid k hk recd
  by_cases low : k < 14
  · have bigger := recd 6 (by omega)
    interval_cases k <;> exact absurd bigger (by decide +kernel)
  have ge : 14 ≤ k := by omega
  obtain ⟨t,lt,even,hit,reg⟩ := cover k ge
  have larger := recd t lt
  rw [contact even hit] at larger
  have a : d k ∣ A k := by rw [jump]; exact Nat.gcd_dvd_left _ _
  have e : d k ∣ b k := by rw [jump]; exact Nat.gcd_dvd_right _ _
  have cap := envelope k ge
  have short : A k < 3*d k ∨ b k=2*A k := by
    rcases reg with gap|near
    · left
      unfold A
      split <;> omega
    have dv := Nat.dvd_sub e (dvd_mul_of_dvd_right a 2)
    by_cases eq : b k=2*A k
    · exact Or.inr eq
    have rangeA : k+3 ≤ A k ∧ A k ≤ k+7 := by unfold A; split <;> omega
    have pos : 0 < b k-2*A k := by omega
    have := Nat.le_of_dvd pos dv
    omega
  rcases short with h|eq
  · obtain ⟨m,hm⟩ := a
    have ml : m < 3 := by
      by_contra! bad
      have := Nat.mul_le_mul_left (d k) bad
      omega
    by_cases ev : k%2=0
    · rw [A,if_pos ev] at hm
      interval_cases m <;> omega
    rw [A,if_neg ev] at hm
    have odd : k%2=1 := by omega
    have five := OMA.R_oeis_a213537_R2.five_mul_jump_le odd
    have dm : k+3=2*d k := by interval_cases m <;> omega
    obtain ⟨z,hz⟩ := e
    have zl : z < 7 := by
      by_contra! bad
      have := Nat.mul_le_mul_left (d k) bad
      omega
    have evenAvoid := parity k
    have off := avoid k ge odd
    interval_cases z <;> omega
  · by_cases ev : k%2=0
    · rw [A,if_pos ev] at eq
      rw [contact ev (by omega)]
      omega
    rw [A,if_neg ev] at eq
    have := parity k
    omega

end OMA.R_oeis_a213537_R2_H1_R1
