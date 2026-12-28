import OMAReductions.R_oeis_a257902_R1_H1_R1
import Mathlib

/-!
# A triangular replay test for Kimberling's differences
Credit: @Zihanbubu. Source: https://oeis.org/A257902.
Uses spec, x_succ and y_ne_zero from @perturbedmuffin's R1.

At height n there are infinitely many possible initial differences,
but only earlier positive differences of the zero run can interfere.
We prove the first divergence rule. Two finite-horizon estimates
on the reference run and its earlier branches remain open.
-/

namespace OMA.R_oeis_a257902_R1_H1_R1_H1_R1
open OMA.S_oeis_a257902 OMA.R_oeis_a257902_R1

def H1 : Prop :=
  ∀ d : ℤ, ∀ n : ℕ,
    (∀ j : ℕ, 0 < j → j ≤ n → y 0 d j = y 0 0 j) ↔
    (∀ j : ℕ, 0 < j → j ≤ n → y 0 0 j ≠ d)

def H2 : Prop :=
  ∀ z : ℤ, 0 < z → ∃ n ≤ 3*z.toNat, y 0 0 n = z

def H3 : Prop :=
  ∀ n j : ℕ, 0 < j → j < n → 0 < y 0 0 j → 0 < y 0 0 n →
    ∃ k ≤ 2*n, y 0 (y 0 0 j) k = y 0 0 n

theorem first_split : H1 := by
  intro d n
  constructor
  · intro same j hj hn eq
    cases j with
    | zero => omega
    | succ j =>
      have h := (spec 0 d j).1.2.1 0 (Nat.zero_le j)
      have : y 0 d 0 = d := rfl
      exact h (this.trans (eq.symm.trans (same _ hj hn).symm))
  · intro absent
    have together (r : ℕ) (hr : r ≤ n) :
        (∀ j ≤ r, x 0 d j = x 0 0 j) ∧
        (∀ j : ℕ, 0 < j → j ≤ r → y 0 d j = y 0 0 j) := by
      induction r with
      | zero =>
        exact ⟨fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
          fun j hj hj' => by omega⟩
      | succ r ih =>
        obtain ⟨X,Y⟩ := ih (by omega)
        obtain ⟨⟨p,u,v⟩,low⟩ := spec 0 0 r
        obtain ⟨⟨p',u',v'⟩,low'⟩ := spec 0 d r
        have step : y 0 d (r+1) = y 0 0 (r+1) := by
          apply le_antisymm
          · apply low'
            · rw [X r le_rfl]
              exact p
            · intro j hj eq
              by_cases e : j = 0
              · subst j
                exact absent (r+1) (by omega) hr eq.symm
              · exact u j hj ((Y j (by omega) hj).symm.trans eq)
            · intro j hj
              rw [X j hj,X r le_rfl,← x_succ]
              exact v j hj
          · apply low
            · rw [← X r le_rfl]
              exact p'
            · intro j hj eq
              by_cases e : j = 0
              · subst j
                exact y_ne_zero 0 d r eq.symm
              · exact u' j hj ((Y j (by omega) hj).trans eq)
            · intro j hj
              rw [← X j hj,← X r le_rfl,← x_succ]
              exact v' j hj
        constructor
        · intro j hj
          rcases Nat.eq_or_lt_of_le hj with h|h
          · rw [h,x_succ,x_succ,step,X r le_rfl]
          · exact X j (by omega)
        · intro j pos hj
          rcases Nat.eq_or_lt_of_le hj with h|h
          · exact h.symm ▸ step
          · exact Y j pos (by omega)
    exact (together n le_rfl).2

theorem horizon (h₁ : H1) (h₂ : H2) (h₃ : H3) (d z : ℤ)
    (hd : 0 ≤ d) (hz : 0 < z) : ∃ k ≤ 6*z.toNat, y 0 d k = z := by
  obtain ⟨n,hn,e⟩ := h₂ z hz
  have pos : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    have : y 0 0 0 = 0 := rfl
    omega
  by_cases eq : d = z
  · exact ⟨0,Nat.zero_le _,eq⟩
  by_cases miss : ∀ j : ℕ, 0 < j → j ≤ n → y 0 0 j ≠ d
  · exact ⟨n,by omega,((h₁ d n).mpr miss n pos le_rfl).trans e⟩
  push Not at miss
  obtain ⟨j,hj,hle,hit⟩ := miss
  have lt : j < n := by
    refine lt_of_le_of_ne hle ?_
    rintro rfl
    exact eq (hit.symm.trans e)
  have p : 0 < y 0 0 j := by
    cases j with
    | zero => omega
    | succ j =>
      have := y_ne_zero 0 0 j
      omega
  obtain ⟨k,hk,h⟩ := h₃ n j hj lt p (by omega)
  rw [hit,e] at h
  exact ⟨k,by omega,h⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257902_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ a d ha ha' hd z hz
  obtain rfl : a = 0 := by omega
  obtain ⟨k,_,h⟩ := horizon h₁ h₂ h₃ d z hd hz
  exact ⟨k,h⟩

end OMA.R_oeis_a257902_R1_H1_R1_H1_R1
