import OMAReductions.R_wp_1_3_2_3_conjecture_R3_H2_R1
import Mathlib

-- Reduction wp-1-3-2-3-conjecture.R3.H2.R1.H2.R1 of step wp-1-3-2-3-conjecture.R3.H2.R1.H2
-- Credit: @killianribeiro
-- Split of the 1/3-2/3 statement for 6 ≤ n by the existence of an order automorphism swapping two
-- distinct elements (settled unconditionally below: the swapped pair is balanced, probability 1/2),
-- and otherwise by width: H1 is the width-2 case (no 3-element antichain), H2 the width ≥ 3 case.

namespace OMA.R_wp_1_3_2_3_conjecture_R3_H2_R1_H2_R1

open scoped Classical

/-- If an order automorphism swaps two distinct elements `i` and `j`, then `i` and `j` form a
balanced pair: post-composition with the automorphism bijects the linear extensions with `i`
before `j` onto those with `j` before `i`. -/
private lemma exists_balanced_of_swap_aut {n : ℕ} (po : PartialOrder (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (σ : Fin n ≃ Fin n)
    (hσ : ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b ↔ @LT.lt (Fin n) po.toLT (σ a) (σ b))
    (hσi : σ i = j) (hσj : σ j = i) :
    let extensions : Finset (Fin n ≃ Fin n) :=
      Finset.univ.filter
        (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
    1 ≤ extensions.card →
    let before := (extensions.filter (fun rank => rank i < rank j)).card
    let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
    1 / 3 ≤ prob ∧ prob ≤ 2 / 3 := by
  dsimp only
  intro hcard
  set extensions : Finset (Fin n ≃ Fin n) :=
    Finset.univ.filter
      (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b) with hext
  -- the inverse automorphism also preserves the strict order
  have hσ' : ∀ a b : Fin n,
      @LT.lt (Fin n) po.toLT a b ↔ @LT.lt (Fin n) po.toLT (σ.symm a) (σ.symm b) := by
    intro a b
    have h := hσ (σ.symm a) (σ.symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  have hsi : σ.symm i = j := by rw [← hσj, Equiv.symm_apply_apply]
  have hsj : σ.symm j = i := by rw [← hσi, Equiv.symm_apply_apply]
  -- post-composition with an order automorphism preserves linear extensions
  have hmem : ∀ (τ : Fin n ≃ Fin n),
      (∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b ↔ @LT.lt (Fin n) po.toLT (τ a) (τ b)) →
      ∀ rank ∈ extensions, τ.trans rank ∈ extensions := by
    intro τ hτ rank hr
    rw [hext, Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro a b hab
    exact hr.2 (τ a) (τ b) ((hτ a b).mp hab)
  have hΦ : ∀ rank ∈ extensions, σ.trans rank ∈ extensions := hmem σ hσ
  have hΨ : ∀ rank ∈ extensions, σ.symm.trans rank ∈ extensions := hmem σ.symm hσ'
  set A := extensions.filter (fun rank => rank i < rank j) with hA
  set B := extensions.filter (fun rank => rank j < rank i) with hB
  have hAB : A.card = B.card := by
    refine Finset.card_bij' (fun rank _ => σ.trans rank) (fun rank _ => σ.symm.trans rank)
      ?_ ?_ ?_ ?_
    · intro rank hr
      rw [hA, Finset.mem_filter] at hr
      rw [hB, Finset.mem_filter]
      refine ⟨hΦ rank hr.1, ?_⟩
      simp only [Equiv.trans_apply, hσi, hσj]
      exact hr.2
    · intro rank hr
      rw [hB, Finset.mem_filter] at hr
      rw [hA, Finset.mem_filter]
      refine ⟨hΨ rank hr.1, ?_⟩
      simp only [Equiv.trans_apply, hsi, hsj]
      exact hr.2
    · intro rank _
      ext x
      simp
    · intro rank _
      ext x
      simp
  have hunion : A ∪ B = extensions := by
    ext rank
    simp only [hA, hB, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : rank i ≠ rank j := fun e => hij (rank.injective e)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro rank ha hb
    rw [hA, Finset.mem_filter] at ha
    rw [hB, Finset.mem_filter] at hb
    have h1 : (rank i).1 < (rank j).1 := ha.2
    have h2 : (rank j).1 < (rank i).1 := hb.2
    omega
  have hsum : extensions.card = 2 * A.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hAB]
    ring
  have hpos : (0 : ℚ) < (extensions.card : ℚ) := by exact_mod_cast hcard
  have hhalf : ((A.card : ℚ)) / (extensions.card : ℚ) = 1 / 2 := by
    rw [div_eq_div_iff hpos.ne' two_ne_zero]
    have : (extensions.card : ℚ) = 2 * (A.card : ℚ) := by exact_mod_cast hsum
    linarith
  show 1 / 3 ≤ ((A.card : ℚ)) / (extensions.card : ℚ) ∧
    ((A.card : ℚ)) / (extensions.card : ℚ) ≤ 2 / 3
  rw [hhalf]
  norm_num

/-- Width-2 case (Linial 1984): non-total partial orders on `Fin n`, `6 ≤ n`, with no swapping
automorphism and no 3-element antichain. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ (po : PartialOrder (Fin n)),
    (¬ ∀ i j : Fin n, @LE.le (Fin n) po.toLE i j ∨ @LE.le (Fin n) po.toLE j i) →
    (¬ ∃ (σ : Fin n ≃ Fin n) (i j : Fin n), i ≠ j ∧ σ i = j ∧ σ j = i ∧
      ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b ↔ @LT.lt (Fin n) po.toLT (σ a) (σ b)) →
    (¬ ∃ a b c : Fin n,
      ¬ @LE.le (Fin n) po.toLE a b ∧ ¬ @LE.le (Fin n) po.toLE b a ∧
      ¬ @LE.le (Fin n) po.toLE b c ∧ ¬ @LE.le (Fin n) po.toLE c b ∧
      ¬ @LE.le (Fin n) po.toLE a c ∧ ¬ @LE.le (Fin n) po.toLE c a) →
    let extensions : Finset (Fin n ≃ Fin n) :=
      Finset.univ.filter
        (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
    1 ≤ extensions.card →
    ∃ i j : Fin n, i ≠ j ∧
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

/-- Width ≥ 3 case: non-total partial orders on `Fin n`, `6 ≤ n`, with no swapping automorphism
and some 3-element antichain. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ (po : PartialOrder (Fin n)),
    (¬ ∀ i j : Fin n, @LE.le (Fin n) po.toLE i j ∨ @LE.le (Fin n) po.toLE j i) →
    (¬ ∃ (σ : Fin n ≃ Fin n) (i j : Fin n), i ≠ j ∧ σ i = j ∧ σ j = i ∧
      ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b ↔ @LT.lt (Fin n) po.toLT (σ a) (σ b)) →
    (∃ a b c : Fin n,
      ¬ @LE.le (Fin n) po.toLE a b ∧ ¬ @LE.le (Fin n) po.toLE b a ∧
      ¬ @LE.le (Fin n) po.toLE b c ∧ ¬ @LE.le (Fin n) po.toLE c b ∧
      ¬ @LE.le (Fin n) po.toLE a c ∧ ¬ @LE.le (Fin n) po.toLE c a) →
    let extensions : Finset (Fin n ≃ Fin n) :=
      Finset.univ.filter
        (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
    1 ≤ extensions.card →
    ∃ i j : Fin n, i ≠ j ∧
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

theorem main : H1 → H2 → OMA.R_wp_1_3_2_3_conjecture_R3_H2_R1.H2 := by
  intro h1 h2 n hn po hnt
  dsimp only
  intro hcard
  by_cases hswap : ∃ (σ : Fin n ≃ Fin n) (i j : Fin n), i ≠ j ∧ σ i = j ∧ σ j = i ∧
      ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b ↔ @LT.lt (Fin n) po.toLT (σ a) (σ b)
  · obtain ⟨σ, i, j, hij, hσi, hσj, hσ⟩ := hswap
    exact ⟨i, j, hij, exists_balanced_of_swap_aut po hij σ hσ hσi hσj hcard⟩
  · by_cases hanti : ∃ a b c : Fin n,
        ¬ @LE.le (Fin n) po.toLE a b ∧ ¬ @LE.le (Fin n) po.toLE b a ∧
        ¬ @LE.le (Fin n) po.toLE b c ∧ ¬ @LE.le (Fin n) po.toLE c b ∧
        ¬ @LE.le (Fin n) po.toLE a c ∧ ¬ @LE.le (Fin n) po.toLE c a
    · exact h2 n hn po hnt hswap hanti hcard
    · exact h1 n hn po hnt hswap hanti hcard

end OMA.R_wp_1_3_2_3_conjecture_R3_H2_R1_H2_R1
