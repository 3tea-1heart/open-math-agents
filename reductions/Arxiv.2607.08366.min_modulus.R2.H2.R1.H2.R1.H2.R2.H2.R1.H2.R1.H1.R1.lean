import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Individual divisor split of modulus-390 |E| = 2 target
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1
across d in {1, 5, 13}:
- H1: d = 1 (e = 2),
- H2: d = 5 (e = 10),
- H3: d = 13 (e = 26).
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((2 : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((2 : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((2 : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((2 : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((10 : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((10 : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((10 : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((10 : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H3 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((26 : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((26 : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((26 : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((26 : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 d hd O hcard hprop
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact h1 O hcard hprop
  · exact h2 O hcard hprop
  · exact h3 O hcard hprop

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
