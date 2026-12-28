import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Sum both covering equations to balance the weights. Summing the second
equation along the edges at a single vertex also counts all two-step walks. -/

open Finset

theorem OMA.solution : OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro E O I _ _ _ P a b hn he ha hb
  constructor
  · have e : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i⟩ := e
    have A := congrArg (fun f : E → ℕ => ∑ x, f x) (funext ha)
    have B := congrArg (fun f : O → ℕ => ∑ y, f y) (funext hb)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at A B
    rw [sum_comm (f := fun x j => b (P j x)),
        sum_congr rfl (fun j _ => Equiv.sum_comp (P j) b),
        sum_const, card_univ, smul_eq_mul] at A
    rw [sum_comm (f := fun y j => a ((P j).symm y)),
        sum_congr rfl (fun j _ => Equiv.sum_comp (P j).symm a),
        sum_const, card_univ, smul_eq_mul, ← Fintype.card_congr (P i)] at B
    have h : (Fintype.card I - 1) * (∑ x, a x) = (Fintype.card I - 1) * (∑ y, b y) := by
      rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul]
      omega
    rw [Nat.eq_of_mul_eq_mul_left (by omega) h] at B ⊢
    rw [add_mul, one_mul, add_comm]
    exact B
  · intro x
    have h := sum_congr (s₁ := univ) rfl (fun i _ => hb (P i x))
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h
    specialize ha x
    omega
