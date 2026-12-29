import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Mod-3 outsider cardinality split of modulus-390 |E| = 1 target
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H1 into four disjoint
cases by |{x in O : x.val % 3 != 0}|:
- H1: at most 2 outsiders (hence at least 6 elements in 3 + 6Z, refuted in ZMod 65),
- H2: exactly 3 outsiders (5 elements in 3 + 6Z),
- H3: exactly 4 outsiders (4 elements in 3 + 6Z),
- H4: at least 5 outsiders.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 8 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1) →
    (O.filter (fun x => x.val % 3 ≠ 0)).card ≤ 2 →
    ∃ a ∈ insert (0 : ZMod 390) O,
      ∃ S ⊆ (insert (0 : ZMod 390) O).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) O).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 8 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1) →
    (O.filter (fun x => x.val % 3 ≠ 0)).card = 3 →
    ∃ a ∈ insert (0 : ZMod 390) O,
      ∃ S ⊆ (insert (0 : ZMod 390) O).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) O).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H3 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 8 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1) →
    (O.filter (fun x => x.val % 3 ≠ 0)).card = 4 →
    ∃ a ∈ insert (0 : ZMod 390) O,
      ∃ S ⊆ (insert (0 : ZMod 390) O).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) O).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H4 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 8 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1) →
    5 ≤ (O.filter (fun x => x.val % 3 ≠ 0)).card →
    ∃ a ∈ insert (0 : ZMod 390) O,
      ∃ S ⊆ (insert (0 : ZMod 390) O).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) O).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 O hcard hprop
  let c := (O.filter (fun x => x.val % 3 ≠ 0)).card
  have hcases : c ≤ 2 ∨ c = 3 ∨ c = 4 ∨ 5 ≤ c := by omega
  rcases hcases with hc1 | hc2 | hc3 | hc4
  · exact h1 O hcard hprop hc1
  · exact h2 O hcard hprop hc2
  · exact h3 O hcard hprop hc3
  · exact h4 O hcard hprop hc4

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
