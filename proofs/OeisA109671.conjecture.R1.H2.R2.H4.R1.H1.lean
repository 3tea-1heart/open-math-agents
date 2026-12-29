import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2_H4_R1
import Mathlib

-- Credit: @benfavre

-- Credit: @bigdegenenergy

namespace OMA.P_OeisA109671_conjecture_R1_H2_R2_H4_R1_H1

open OeisA109671
open OMA.R_OeisA109671_conjecture_R1_H2_R2_H4_R1

private def block (B k : Nat) : Prop :=
  ∀ j, 0 < j → j < 3 * 2 ^ k → a (B + j) = 3 * a j

private def seeds (b k : Nat) : Prop :=
  a (b + 2) = 3 ∧ ∀ i ≤ k, a (b * 2 ^ i + 1) = 3

private theorem evenTerm (n : Nat) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * n / 2 = n by omega]

private theorem oddTerm (n : Nat) (hn : 0 < n) :
    a (2 * n + 1) =
      if a (2 * n - 1) > a n then a (2 * n - 1) - a n
      else a (2 * n - 1) + a n := by
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

private theorem one : a 1 = 1 := by decide +kernel

private theorem small :
    a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 1 := by decide +kernel

private theorem aligned (B : Nat)
    (h₂ : a (B + 2) = 3) (h₃ : a (B + 3) = 6) (h₄ : a (B + 4) = 3) :
    ∃ b, B = 2 * b := by
  obtain ⟨b,rfl | rfl⟩ := Nat.even_or_odd' B
  · exact ⟨b,rfl⟩
  · rw [show 2 * b + 1 + 3 = 2 * (b + 2) by omega, evenTerm] at h₃
    rw [show 2 * b + 1 + 4 = 2 * (b + 2) + 1 by omega, oddTerm _ (by omega),
      show 2 * (b + 2) - 1 = 2 * b + 1 + 2 by omega, h₂, h₃] at h₄
    norm_num at h₄

private theorem deflate (B k : Nat) (h : block B (k + 1)) :
    ∃ b, B = 2 * b ∧ block b k := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hl : 4 < 3 * 2 ^ (k + 1) := by rw [pow_succ]; omega
  obtain ⟨b,rfl⟩ := aligned B
    (by simpa [small.1] using h 2 (by decide) (by omega))
    (by simpa [small.2.1] using h 3 (by decide) (by omega))
    (by simpa [small.2.2] using h 4 (by decide) hl)
  refine ⟨b,rfl,?_⟩
  intro j hj hjk
  have h' := h (2*j) (by omega) (by rw [pow_succ]; omega)
  rw [show 2*b + 2*j = 2*(b+j) by omega, evenTerm, evenTerm] at h'
  exact h'

private theorem inflate (B k : Nat) (h : block B k) (first : a (2 * B + 1) = 3) :
    block (2 * B) (k + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hlt
    rw [pow_succ] at hlt
    obtain ⟨i,rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [show 2*B+2*i = 2*(B+i) by omega, evenTerm, evenTerm]
      exact h i (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simpa [one] using first
      · rw [show 2*B+(2*i+1) = 2*(B+i)+1 by omega, oddTerm _ (by omega), oddTerm i hi,
          show 2*(B+i)-1 = 2*B+(2*i-1) by omega, ih (2*i-1) (by omega) (by omega)
            (by rw [pow_succ]; omega), h i hi (by omega)]
        split <;> split <;> omega

theorem geometry : H1 := by
  change ∀ B k, block B k ↔ ∃ b, B = b * 2 ^ k ∧ seeds b k
  intro B k
  induction k generalizing B with
  | zero =>
    simp only [pow_zero, mul_one]
    constructor
    · intro h
      refine ⟨B,rfl,?_,?_⟩
      · simpa [small.1] using h 2 (by decide) (by decide)
      · intro i hi
        have he : i = 0 := by omega
        subst i
        simpa [one] using h 1 (by decide) (by decide)
    · rintro ⟨b,rfl,h⟩ j hj hjk
      have hjk' : j < 3 := by simpa using hjk
      have hc : j = 1 ∨ j = 2 := by omega
      rcases hc with rfl | rfl
      · simpa [one] using h.2 0 (by decide)
      · simpa [small.1] using h.1
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨B',rfl,h'⟩ := deflate B k h
      obtain ⟨b,rfl,s⟩ := (ih B').1 h'
      have hb : 2 * (b * 2 ^ k) = b * 2 ^ (k + 1) := by rw [pow_succ]; ring
      refine ⟨b,hb,s.1,?_⟩
      intro i hi
      by_cases he : i = k + 1
      · subst i
        rw [← hb]
        have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
        simpa [one] using h 1 (by decide) (by rw [pow_succ]; omega)
      · exact s.2 i (by omega)
    · rintro ⟨b,rfl,s⟩
      have hb : 2 * (b * 2 ^ k) = b * 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [← hb]
      apply inflate _ k ((ih _).2 ⟨b,rfl,s.1,fun i hi => s.2 i (by omega)⟩)
      rw [hb]
      exact s.2 _ (by omega)

end OMA.P_OeisA109671_conjecture_R1_H2_R2_H4_R1_H1

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1_H2_R2_H4_R1.H1 :=
  OMA.P_OeisA109671_conjecture_R1_H2_R2_H4_R1_H1.geometry
