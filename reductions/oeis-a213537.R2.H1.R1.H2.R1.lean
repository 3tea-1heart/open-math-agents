import OMAReductions.R_oeis_a213537_R2_H1_R1
import Mathlib

/-!
# Local returns for the Benstock envelope
Credit: @Zihanbubu. Sources: OEIS A213536 and A213537.
The parity argument follows @sunidhiashtekar (R2, PR #220973)
and my reduction R2.H1.R1.

At an even index t use the barrier 3(t+7). A return in two or
four steps is forced except for the jumps 9,1,13 at indices
k,k+1,k+2 where k is 177 modulo 234. The remaining hypothesis
tests short walks started from prescribed values at these indices.
It makes no reference to the trajectory from 14.
-/

namespace OMA.R_oeis_a213537_R2_H1_R1_H2_R1
open OMA.S_oeis_a213537

private lemma parity (t : ℕ) : b t % 2 = t % 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [b]
    split
    · have h := Nat.gcd_dvd_left (t+2+5) (b t)
      by_contra! bad
      have p : 2 ∣ Nat.gcd (t+2+5) (b t) := by omega
      have := p.trans h
      omega
    · have h := Nat.gcd_dvd_right (t+2+1) (b t)
      by_contra! bad
      have p : 2 ∣ Nat.gcd (t+2+1) (b t) := by omega
      have := p.trans h
      omega

private lemma low (a x : ℕ) (lt : x < 3*a) :
    x + Nat.gcd a x ≤ 3*a := by
  have h := Nat.le_of_dvd (by omega : 0 < 3*a-x)
    (Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a x) 3)
      (Nat.gcd_dvd_right a x))
  omega

private lemma excess (a x r : ℕ) (e : x = 3*a + r) : Nat.gcd a x ∣ r := by
  have h' := Nat.dvd_sub (Nat.gcd_dvd_right a x)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a x) 3)
  rwa [show x - 3*a = r by omega] at h'

def H1 : Prop :=
  ∀ t : ℕ, 26 ≤ t → t%2 = 0 → b t < 3*(t+7) →
    (∃ s : ℕ, t < s ∧ s ≤ t+4 ∧ s%2 = 0 ∧ b s < 3*(s+7) ∧
      ∀ i : ℕ, t ≤ i → i < s → 2*b i < 7*(i+3)) ∨
    ((t+1)%234 = 177 ∧ b (t+1) = 3*(t+7))

def H2 : Prop :=
  ∀ k : ℕ, k%234 = 177 →
    let w : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (3*(k+6))
      (fun j x => x + if (k+j+2)%2 = 0 then Nat.gcd (k+j+2+5) x else Nat.gcd (k+j+2+1) x)
    ∃ r : ℕ, r%2 = 1 ∧ 6*r+24 ≤ k ∧ w r < 3*(k+r+7)

theorem short_return : H1 := by
  intro t ht hpar good
  have a1 : b (t+1) ≤ 3*(t+7) := by
    rw [b,if_pos (by omega)]
    exact low _ _ good
  have a2 : b (t+2) = b (t+1) + Nat.gcd (t+4) (b (t+1)) := by
    rw [b,if_neg (by omega)]
  by_cases quick : b (t+2) < 3*(t+2+7)
  · left
    refine ⟨t+2,by omega,by omega,by omega,quick,?_⟩
    intro i hi lt
    rcases (show i=t ∨ i=t+1 by omega) with e|e <;> rw [e] <;> omega
  have p := parity (t+1)
  have top : b (t+1) = 3*(t+7) := by
    by_contra ne
    by_cases l : b (t+1) < 3*(t+4)
    · have := low _ _ l
      omega
    have pos : 0 < b (t+1)-3*(t+4) := by omega
    have := Nat.le_of_dvd pos (excess (t+4) (b (t+1)) _ (by omega))
    omega
  have div9 := excess (t+4) (b (t+1)) 9 (by omega)
  have nine : Nat.gcd (t+4) (b (t+1)) = 9 := by
    by_contra h
    have le := Nat.le_of_dvd (by decide : 0 < 9) div9
    have := Nat.le_of_dvd (by omega : 0 < 9 - Nat.gcd (t+4) (b (t+1)))
      (Nat.dvd_sub div9 (dvd_refl _))
    omega
  have n9 : 9 ∣ t+4 := by
    rw [← nine]
    exact Nat.gcd_dvd_left _ _
  have d3 := excess (t+9) (b (t+2)) 3 (by omega)
  have one : Nat.gcd (t+9) (b (t+2)) = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d3 with h|h
    · exact h
    · have h' := Nat.gcd_dvd_left (t+9) (b (t+2))
      rw [h] at h'
      omega
  have a3 : b (t+3) = b (t+2) + 1 := by
    rw [b,if_pos (by omega)]
    exact congrArg (b (t+2) + ·) one
  have d13 := excess (t+6) (b (t+3)) 13 (by omega)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp d13 with h|h
  · have a4 : b (t+4) = b (t+3) + 1 := by
      rw [b,if_neg (by omega)]
      exact congrArg (b (t+3) + ·) h
    left
    refine ⟨t+4,by omega,by omega,by omega,by omega,?_⟩
    intro i hi lt
    rcases (show i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 by omega) with e|e|e|e <;> rw [e] <;> omega
  · have h' := Nat.gcd_dvd_left (t+6) (b (t+3))
    rw [h] at h'
    right
    exact ⟨by omega,top⟩

private lemma segment (short : H1) (reset : H2) (t : ℕ)
    (ht : 26 ≤ t) (he : t%2 = 0) (hb : b t < 3*(t+7)) :
    ∃ s : ℕ, t < s ∧ s%2 = 0 ∧ b s < 3*(s+7) ∧
      ∀ i : ℕ, t ≤ i → i < s → 2*b i < 7*(i+3) := by
  rcases short t ht he hb with ⟨s,lt,_,ev,ret,safe⟩ | ⟨idx,e⟩
  · exact ⟨s,lt,ev,ret,safe⟩
  let k := t+1
  let w : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (3*(k+6))
    (fun j x => x + if (k+j+2)%2 = 0 then Nat.gcd (k+j+2+5) x else Nat.gcd (k+j+2+1) x)
  obtain ⟨r,hr,cap,lowr⟩ := reset k idx
  change w r < 3*(k+r+7) at lowr
  have eq (j : ℕ) : w j = b (k+j) := by
    induction j with
    | zero => exact e.symm
    | succ j ih =>
      change w j + (if (k+j+2)%2 = 0 then Nat.gcd (k+j+2+5) (w j)
        else Nat.gcd (k+j+2+1) (w j)) = b (k+j+1)
      conv => rhs; rw [b]
      rw [ih]
  rw [eq] at lowr
  have mono : Monotone b := monotone_nat_of_le_succ (fun n => by
    conv => rhs; rw [b]
    exact Nat.le_add_right _ _)
  refine ⟨k+r,by omega,by omega,lowr,?_⟩
  intro i hi h
  by_cases e' : i = t
  · subst i
    omega
  have := mono h.le
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a213537_R2_H1_R1.H2 := by
  intro short reset n hn
  by_cases small : n < 26
  · interval_cases n <;> decide +kernel
  have reach (m t : ℕ) (dist : n-t = m) (ht : 26 ≤ t) (htn : t ≤ n)
      (he : t%2 = 0) (hb : b t < 3*(t+7)) : 2*b n < 7*(n+3) := by
    induction m using Nat.strong_induction_on generalizing t with
    | h m ih =>
      obtain ⟨s,lt,ev,ret,safe⟩ := segment short reset t ht he hb
      by_cases h : n < s
      · exact safe n htn h
      · exact ih (n-s) (by omega) s rfl (by omega) (by omega) ev ret
  exact reach (n-26) 26 rfl le_rfl (by omega) rfl (by decide +kernel)

end OMA.R_oeis_a213537_R2_H1_R1_H2_R1
