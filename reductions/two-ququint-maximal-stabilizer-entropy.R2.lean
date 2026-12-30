import OMAStatements.S_two_ququint_maximal_stabilizer_entropy
import Mathlib

-- Reduction two-ququint-maximal-stabilizer-entropy.R2
-- Credit: @TheBeems
-- Separate the two axes of the fourth-moment autocorrelation formula.
-- After centering the 24 nonzero shifts, only an interior collision
-- interval with small shift variance can need off-axis compensation.
namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R2
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

private theorem center (S : Finset F2) (hS : S.card = 24) (C : F2 → ℝ)
    (c : ℝ) (mass : ∑ u ∈ S, C u = 1 - c) :
    c^2 + 2 * (∑ u ∈ S, C u ^ 2) =
      49 / 625 - 13 / 12 * (c - 1 / 25) * (37 / 325 - c) +
        2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2) := by
  let a := (1 - c) / 24
  have expand : (∑ u ∈ S, (C u - a) ^ 2) =
      (∑ u ∈ S, C u ^ 2) - (2 * a) * (1 - c) + 24 * a ^ 2 := by
    calc
      _ = ∑ u ∈ S, (C u ^ 2 - (2 * a) * C u + a ^ 2) := by
        apply sum_congr rfl
        intro u _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, mass, sum_const, hS]
        norm_num
  unfold a at expand
  rw [expand]
  ring

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (Finset.univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    (∑ u ∈ S, C u) = 1 - c ∧
      purity ψ = c ^ 2 + 2 * (∑ u ∈ S, C u ^ 2) + E

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (Finset.univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    1 / 25 < c → c < 37 / 325 → V < D → D - V ≤ E

theorem main : H1 → H2 → type_of% @OMA.S_two_ququint_maximal_stabilizer_entropy.main := by
  intro fourier compensate ψ hψ
  let S := (Finset.univ : Finset F2).erase 0
  let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  let c := C 0
  let E := ∑ u ∈ S, ∑ w ∈ S,
    ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
      (ψ (x + u) * star (ψ x))‖ ^ 2
  let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
  let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
  have card : S.card = 24 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _), card_univ]
    norm_num [F2, Fintype.card_fun, ZMod.card]
  have data : (∑ u ∈ S, C u) = 1 - c ∧
      purity ψ = c ^ 2 + 2 * (∑ u ∈ S, C u ^ 2) + E := fourier ψ hψ
  have eq : purity ψ = 49 / 625 - D + V + E := by
    rw [data.2, center S card C c data.1]
  have v0 : 0 ≤ V := by unfold V; positivity
  have e0 : 0 ≤ E := by unfold E; positivity
  have need : D ≤ V + E := by
    by_cases h : V < D
    · have lo : 1 / 25 < c := by
        by_contra! hc
        have neg : D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)) (by linarith)
        linarith
      have hi : c < 37 / 325 := by
        by_contra! hc
        have neg : D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        linarith
      have bound : D - V ≤ E := compensate ψ hψ lo hi h
      linarith
    · linarith
  linarith only [eq, need]

end OMA.R_two_ququint_maximal_stabilizer_entropy_R2
