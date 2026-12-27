import OMAReductions.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction mse-3261953.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step mse-3261953.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Jay Trotter, source team/jay/dec27am/mse-3261953.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean, 2026-12-27

/-!
Split H2 of mse-3261953.R2.H2.R1.H1.R1.H2.R1.H2.R1 (odd exponents `t.1`, `t.2 % 4 = 3`) by the
residue of `t.2` modulo 8:
- `H1`: `t.2 % 8 = 3`,
- `H2`: `t.2 % 8 = 7`.
The two residue classes partition `((range N).filter (fun j => j % 4 = 3))`, and their
counts add up to its cardinality, so adding the two eventual bounds gives the full bound
`3001 * #odd_exp * #{j % 4 = 3}`.
-/

namespace OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical

private lemma mod_four_iff_mod_eight (j : ℕ) : j % 4 = 3 ↔ j % 8 = 3 ∨ j % 8 = 7 := by
  omega

private lemma card_mod8_add (N : ℕ) :
    ((range N).filter (fun j => j % 8 = 3)).card + ((range N).filter (fun j => j % 8 = 7)).card = ((range N).filter (fun j => j % 4 = 3)).card := by
  have hdisj : Disjoint ((range N).filter (fun j => j % 8 = 3)) ((range N).filter (fun j => j % 8 = 7)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hunion : ((range N).filter (fun j => j % 8 = 3)) ∪ ((range N).filter (fun j => j % 8 = 7)) = ((range N).filter (fun j => j % 4 = 3)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, mod_four_iff_mod_eight]
    tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Upper bound for the linear prime count over odd exponents `t.1` and `t.2 ≡ 3 (mod 8)`. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ ((range N).filter (fun j => j % 8 = 3)),
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * ((Ico (12*N) (13*N)).filter Odd).card *
        ((range N).filter (fun j => j % 8 = 3)).card

/-- Upper bound for the linear prime count over odd exponents `t.1` and `t.2 ≡ 7 (mod 8)`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ ((range N).filter (fun j => j % 8 = 7)),
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * ((Ico (12*N) (13*N)).filter Odd).card *
        ((range N).filter (fun j => j % 8 = 7)).card

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj_j : Disjoint ((range N).filter (fun j => j % 8 = 3)) ((range N).filter (fun j => j % 8 = 7)) := by
    rw [Finset.disjoint_filter]
    intro j _ ha hb
    omega
  have hunion_j : ((range N).filter (fun j => j % 8 = 3)) ∪ ((range N).filter (fun j => j % 8 = 7)) = ((range N).filter (fun j => j % 4 = 3)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, mod_four_iff_mod_eight]
    tauto
  have hdisj_prod : Disjoint
      ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter (fun j => j % 8 = 3))
      ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter (fun j => j % 8 = 7)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_product] at ht1 ht2
    exact Finset.disjoint_left.mp hdisj_j ht1.2 ht2.2
  have hunion_prod :
      (Ico (12*N) (13*N)).filter Odd ×ˢ ((range N).filter (fun j => j % 8 = 3)) ∪
      (Ico (12*N) (13*N)).filter Odd ×ˢ ((range N).filter (fun j => j % 8 = 7)) =
      (Ico (12*N) (13*N)).filter Odd ×ˢ ((range N).filter (fun j => j % 4 = 3)) := by
    rw [← Finset.product_union, hunion_j]
  rw [← hunion_prod, Finset.sum_union hdisj_prod, Nat.mul_add]
  have hsum := Nat.add_le_add hN1 hN2
  calc
    1000 * ∑ t ∈ (Ico (12 * N) (13 * N)).filter Odd ×ˢ ((range N).filter (fun j => j % 8 = 3)),
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card +
      1000 * ∑ t ∈ (Ico (12 * N) (13 * N)).filter Odd ×ˢ ((range N).filter (fun j => j % 8 = 7)),
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card
      ≤ 3001 * ((Ico (12 * N) (13 * N)).filter Odd).card *
          ((range N).filter (fun j => j % 8 = 3)).card +
        3001 * ((Ico (12 * N) (13 * N)).filter Odd).card *
          ((range N).filter (fun j => j % 8 = 7)).card := hsum
    _ = 3001 * ((Ico (12 * N) (13 * N)).filter Odd).card *
          (((range N).filter (fun j => j % 8 = 3)).card + ((range N).filter (fun j => j % 8 = 7)).card) := by ring
    _ = 3001 * ((Ico (12 * N) (13 * N)).filter Odd).card *
          ((range N).filter (fun j => j % 4 = 3)).card := by rw [card_mod8_add]

end OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
