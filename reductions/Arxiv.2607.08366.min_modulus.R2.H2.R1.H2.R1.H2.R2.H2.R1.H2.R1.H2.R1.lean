import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Individual divisor split of modulus-390 |E| = 2 target
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2
across d in {39, 65}:
- H1: d = 39 (e = 78),
- H2: d = 65 (e = 130).
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((78 : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((78 : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((78 : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((78 : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((130 : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((130 : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((130 : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((130 : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hd O hcard hprop
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact h1 O hcard hprop
  · exact h2 O hcard hprop

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
