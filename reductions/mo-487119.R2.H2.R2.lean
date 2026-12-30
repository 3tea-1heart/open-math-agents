import OMAReductions.R_mo_487119_R2
import Mathlib

-- Reduction mo-487119.R2.H2.R2
-- Credit: @TheBeems
-- The parent by @bigdegenenergy computes the prime-triple trajectory.
-- Here tightness of the final lower bound determines every second
-- coordinate. Only excess drift in the first coordinate is needed.

namespace OMA.R_mo_487119_R2_H2_R2
open OMA.S_mo_487119

def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → k ≠ 5 →
    ∀ d : ℕ → ℕ, d 0 = 0 →
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) →
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1) →
      k.Prime

def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 1 → k ≠ 5 → k.Prime →
    ∀ d : ℕ → ℕ, d 0 = 0 →
      (∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1)) →
      (∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1) →
      (2*k-1).Prime ∧ (3*k-2).Prime

theorem main : H1 → H2 → OMA.R_mo_487119_R2.H2 := by
  intro first rest k odd one five last
  let step := fun (s : ℕ × ℕ) (j : ℕ) =>
    let i := j+1
    (s.1 + Nat.gcd (s.1+s.2) (s.1-k+i), s.2 + Nat.gcd (s.1+k-i) (s.2+i-1))
  let s := fun j => (List.range j).foldl step (k,1)
  have nextS (j : ℕ) : s (j+1) = step (s j) j := by
    simp only [s, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have da (j : ℕ) : (s (j+1)).1 = (s j).1 +
      Nat.gcd ((s j).1 + (s j).2) ((s j).1-k+(j+1)) := by rw [nextS] <;> rfl
  have db (j : ℕ) : (s (j+1)).2 = (s j).2 +
      Nat.gcd ((s j).1+k-(j+1)) ((s j).2+(j+1)-1) := by rw [nextS] <;> rfl
  have lower (j : ℕ) : k+j ≤ (s j).1 ∧ j+1 ≤ (s j).2 := by
    induction j with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ j ih =>
      rw [da,db]
      have ha := Nat.gcd_pos_of_pos_right ((s j).1 + (s j).2)
        (show 0 < (s j).1-k+(j+1) by omega)
      have hb := Nat.gcd_pos_of_pos_right ((s j).1+k-(j+1))
        (show 0 < (s j).2+(j+1)-1 by omega)
      omega
  have drift : Monotone (fun j => (s j).2 - j) := by
    apply monotone_nat_of_le_succ
    intro j
    change (s j).2 - j ≤ (s (j+1)).2 - (j+1)
    rw [db]
    have lo := lower j
    have hb := Nat.gcd_pos_of_pos_right ((s j).1+k-(j+1))
      (show 0 < (s j).2+(j+1)-1 by omega)
    omega
  change (s (k-1)).2 = k at last
  have tight (j : ℕ) (h : j ≤ k-1) : (s j).2 = j+1 := by
    have lo := lower j
    have hi : (s j).2 - j ≤ (s (k-1)).2 - (k-1) := drift h
    omega
  let d := fun j => (s j).1 - (k+j)
  have init : d 0 = 0 := by change k - k = 0; exact Nat.sub_self _
  have a (j : ℕ) : (s j).1 = k+j+d j := by
    have lo := lower j
    dsimp only [d]
    omega
  have advance (j : ℕ) (hj : j < k-1) :
      d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1) := by
    have e := da j
    rw [a (j+1), a j, tight j hj.le,
      show k+j+d j+(j+1) = k+(d j+2*j+1) by omega,
      show k+j+d j-k+(j+1) = d j+2*j+1 by omega,
      Nat.gcd_add_self_left] at e
    omega
  have guardEq (j : ℕ) (hj : j < k-1) :
      Nat.gcd (2*k+d j-1) (2*j+1) = 1 := by
    have e := db j
    rw [tight (j+1) hj, tight j hj.le, a j,
      show k+j+d j+k-(j+1) = 2*k+d j-1 by omega,
      show j+1+(j+1)-1 = 2*j+1 by omega] at e
    omega
  have hp := first k odd one five d init advance guardEq
  exact ⟨hp,rest k odd five hp d init advance guardEq⟩

end OMA.R_mo_487119_R2_H2_R2
