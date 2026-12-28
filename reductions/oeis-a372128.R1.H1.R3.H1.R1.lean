import OMAReductions.R_oeis_a372128_R1_H1_R3
import Mathlib

/-!
# Assigning an unused smaller competitor to each OR opportunity
Credit: @Zihanbubu.
Source: https://oeis.org/A372128 and the data of Remy Sigrist.
Uses the history and choice lemmas of R1, for the question in R1.H1.R3
by @Cube-Oakley.

An opportunity for m tests the OR output only. If m is still missing,
every opportunity must consume a different smaller admissible value.
It suffices to find one suffix violating this capacity bound.
-/

namespace OMA.R_oeis_a372128_R1_H1_R3_H1_R1
open Finset Classical OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

def H1 : Prop :=
  ∀ m b K : ℕ, 0 < m → m ∉ terms K →
    let S := (Ico b K).filter fun k =>
      (m ||| a (k+1)) ≠ m ∧ (m ||| a (k+1)) ∉ terms k
    let V := (Ico 1 m).filter fun v => ∃ k ∈ S,
      v ∉ terms k ∧ (v ||| a (k+1)) ≠ v ∧ (v ||| a (k+1)) ∉ terms k
    S.card ≤ V.card

def H2 : Prop :=
  ∀ t n : ℕ, 128 < n → a (2*n) = 2^t → ∀ m : ℕ, 0 < m → m < n →
    m ∉ terms (n-1) → ∃ b : ℕ, n-1 ≤ b ∧ b < 2*n-1 ∧
    let K := 2*n-1
    let S := (Ico b K).filter fun k =>
      (m ||| a (k+1)) ≠ m ∧ (m ||| a (k+1)) ∉ terms k
    let V := (Ico 1 m).filter fun v => ∃ k ∈ S,
      v ∉ terms k ∧ (v ||| a (k+1)) ≠ v ∧ (v ||| a (k+1)) ∉ terms k
    V.card < S.card

theorem capacity : H1 := by
  intro m b K hm miss S V
  apply card_le_card_of_injOn (fun k => a (2*k+2))
  · intro k hk
    have hs : k ∈ S := hk
    obtain ⟨bk,ne,fresh⟩ := mem_filter.mp hs
    have lt := (mem_Ico.mp bk).2
    have unused : m ∉ terms k :=
      fun h => miss (history_mono lt.le h)
    have law : IsLeast {v : ℕ | 0 < v ∧ v ∉ terms k ∧
        (v ||| a (k+1)) ∉ terms k ∧ (v ||| a (k+1)) ≠ v} (a (2*k+2)) := by
      have hx := parent_mem k
      rw [left_value, ← parent_eq_value]
      exact pick_least hx ((history_valid k).2 _ hx)
    have le : a (2*k+2) ≤ m := law.2 ⟨hm,unused,fresh,ne⟩
    have strict : a (2*k+2) < m := by
      refine lt_of_le_of_ne le ?_
      intro eq
      exact miss (history_mem.mpr ⟨2*k+1,by omega,eq⟩)
    obtain ⟨hp,hn,hf,hd⟩ := law.1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp,strict⟩,k,hs,hn,hd,hf⟩
  · intro k _ j _ eq
    have h := seq_injective (show 2*k+2 ∈ {n : ℕ | 1 ≤ n} from by change 1 ≤ 2*k+2; omega)
      (show 2*j+2 ∈ {n : ℕ | 1 ≤ n} from by change 1 ≤ 2*j+2; omega) eq
    omega

theorem main : H1 → H2 → OMA.R_oeis_a372128_R1_H1_R3.H1 := by
  intro h₁ h₂ t n large power
  by_contra! small
  let m := a (4*n)
  have hp : 0 < m := seq_pos _ (by omega)
  have miss : m ∉ terms (2*n-1) := by
    intro mem
    obtain ⟨i,hi,eq⟩ := history_mem.mp mem
    have h := seq_injective (Nat.succ_pos i)
      (show 4*n ∈ {n : ℕ | 1 ≤ n} from by change 1 ≤ 4*n; omega) eq
    omega
  have first : m ∉ terms (n-1) :=
    fun h => miss (history_mono (by omega) h)
  obtain ⟨b,_,_,strict⟩ := h₂ t n large power m hp small first
  exact (not_le_of_gt strict) (h₁ m b (2*n-1) hp miss)

end OMA.R_oeis_a372128_R1_H1_R3_H1_R1
