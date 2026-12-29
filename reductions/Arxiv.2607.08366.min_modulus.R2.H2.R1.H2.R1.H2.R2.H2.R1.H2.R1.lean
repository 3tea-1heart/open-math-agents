import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Divisor partition of modulus-390 |E| = 2 target
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2 across the 7 proper
divisors d of 195:
- H1: d in {1, 5, 13} (small compatibility pools of size 36..47),
- H2: d in {39, 65} (large stabilizer groups of order 48..96),
- H3: d = 3 (pool size 69, stabilizer order 4),
- H4: d = 15 (pool size 91, stabilizer order 16).
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d ∈ ({1, 5, 13} : Finset ℕ),
    ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((2 * d : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ d ∈ ({39, 65} : Finset ℕ),
    ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((2 * d : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H3 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((6 : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((6 : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((6 : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((6 : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H4 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((30 : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((30 : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((30 : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((30 : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 d hd O hcard hprop
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 1 (by decide) O hcard hprop
  · exact h3 O hcard hprop
  · exact h1 5 (by decide) O hcard hprop
  · exact h1 13 (by decide) O hcard hprop
  · exact h4 O hcard hprop
  · exact h2 39 (by decide) O hcard hprop
  · exact h2 65 (by decide) O hcard hprop

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
