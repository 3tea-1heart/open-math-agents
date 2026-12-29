import OMAReductions.R_opg_5_flow_conjecture_R1_H2_R1
import Mathlib

-- Reduction opg-5-flow-conjecture.R1.H2.R1.H2.R1
-- Credit: @TheBeems
-- Descent on excess, not absolute mass: a correction can change 1 to -4.

namespace OMA.R_opg_5_flow_conjecture_R1_H2_R1_H2_R1
open OMA.S_opg_5_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    10 ≤ Fintype.card V →
    Bridgeless tail head →
    (∃ v : V, 4 ≤ (Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card) →
    (∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    ∃ f : E → ℤ, (∀ e, f e % 5 ≠ 0) ∧
      ∀ v, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (f : E → ℤ), (∀ v, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e) →
    ∀ a : E, f a ≠ 0 → ∃ d : E → ℤ, d a ≠ 0 ∧
      (∀ e, d e = 0 ∨ (d e = 1 ∧ 0 < f e) ∨ (d e = -1 ∧ f e < 0)) ∧
      ∀ v, (∑ e ∈ Finset.univ.filter (fun e => head e = v), d e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), d e

theorem main : H1 → H2 → OMA.R_opg_5_flow_conjecture_R1_H2_R1.H2 := by
  classical
  intro seed cycle V E _ _ _ tail head size bridge deg single
  let ok := fun f : E → ℤ => (∀ e, f e % 5 ≠ 0) ∧
    ∀ v, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e
  let excess := fun z : ℤ => (|z| - 4).toNat
  let cost := fun f : E → ℤ => ∑ e, excess (f e)
  have nonempty : ∃ n : ℕ, ∃ f, ok f ∧ cost f = n := by
    obtain ⟨f, hf⟩ := seed V E tail head size bridge deg single
    exact ⟨cost f, f, hf, rfl⟩
  obtain ⟨f, hf, hmin⟩ := Nat.find_spec nonempty
  refine ⟨f, ?_, hf.2⟩
  intro a
  have ha := hf.1 a
  have nz : f a ≠ 0 := by omega
  refine ⟨abs_pos.mpr nz, ?_⟩
  by_contra! bad
  rw [abs_eq_max_neg] at bad
  obtain ⟨d, da, sign, bal⟩ := cycle V E tail head f hf.2 a nz
  let g := fun e => f e - 5 * d e
  have hg : ok g := by
    constructor
    · intro e
      have h := hf.1 e
      dsimp only [g]
      omega
    · intro v
      dsimp only [g]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hf.2 v, bal v]
  have drop : cost g < cost f := by
    apply Finset.sum_lt_sum
    · intro e _
      dsimp only [g, excess]
      simp only [abs_eq_max_neg]
      rcases sign e with h | h | h <;> omega
    · refine ⟨a, Finset.mem_univ _, ?_⟩
      dsimp only [g, excess]
      simp only [abs_eq_max_neg]
      rcases sign a with h | h | h <;> omega
  have least : Nat.find nonempty ≤ cost g := Nat.find_min' nonempty ⟨g, hg, rfl⟩
  omega

end OMA.R_opg_5_flow_conjecture_R1_H2_R1_H2_R1
