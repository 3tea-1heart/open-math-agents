import OMAReductions.R_oeis_a350768_R2_H1_R1_H1_R1

-- Proof of oeis-a350768.R2.H1.R1.H1.R1.H1
-- Partition [u, u + B * (2 * l)) into B disjoint intervals of length 2 * l.
-- If fewer than B elements of [u, v) satisfy P, some block [a, a + 2 * l) contains
-- no element satisfying P. Then for each of the l indices r in [a + l, a + 2 * l),
-- the last index <= r satisfying P is at most a, so (r - sup id)^5 >= l^5,
-- contributing at least l * l^5 = l^6 to the total sum, contradiction.

open Finset

theorem OMA.solution : OMA.R_oeis_a350768_R2_H1_R1_H1_R1.H1 := by
  classical
  intro P _ N u v B l huv hvN hsum
  by_contra! hlt
  let g : ℕ → ℕ := fun r => (r - ((range (r + 1)).filter P).sup id) ^ 5
  have hex_empty : ∃ b < B, ∀ r, u + b * (2 * l) ≤ r → r < u + (b + 1) * (2 * l) → ¬ P r := by
    by_contra! hall
    choose f hf_lo hf_hi hfP using hall
    have hcard : B ≤ ((Ico u v).filter P).card := by
      let S : Finset ℕ := (range B).image (fun b => if hb : b < B then f b hb else 0)
      have hsub : S ⊆ (Ico u v).filter P := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
        have hb' : b < B := mem_range.mp hb
        simp only [dif_pos hb', mem_filter, mem_Ico]
        refine ⟨⟨?_, ?_⟩, hfP b hb'⟩
        · have := hf_lo b hb'; omega
        · have h1 := hf_hi b hb'
          have h2 : (b + 1) * (2 * l) ≤ B * (2 * l) := Nat.mul_le_mul_right (2 * l) hb'
          omega
      have hinj : Set.InjOn (fun b => if hb : b < B then f b hb else 0) (range B) := by
        intro b1 hb1 b2 hb2 heq
        have h1 : b1 < B := mem_range.mp hb1
        have h2 : b2 < B := mem_range.mp hb2
        simp only [dif_pos h1, dif_pos h2] at heq
        have lo1 := hf_lo b1 h1
        have hi1 := hf_hi b1 h1
        have lo2 := hf_lo b2 h2
        have hi2 := hf_hi b2 h2
        rw [heq] at lo1 hi1
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : (b1 + 1) * (2 * l) ≤ b2 * (2 * l) := Nat.mul_le_mul_right (2 * l) h
          omega
        · have : (b2 + 1) * (2 * l) ≤ b1 * (2 * l) := Nat.mul_le_mul_right (2 * l) h
          omega
      have hS : S.card = B := by
        rw [card_image_of_injOn hinj, card_range]
      exact hS ▸ card_le_card hsub
    omega
  obtain ⟨b, hb, hempty⟩ := hex_empty
  let a : ℕ := u + b * (2 * l)
  let W : Finset ℕ := Ico (a + l) (a + 2 * l)
  have hW_sub : W ⊆ range N := by
    intro r hr
    rw [mem_Ico] at hr
    rw [mem_range]
    have h2 : (b + 1) * (2 * l) ≤ B * (2 * l) := Nat.mul_le_mul_right (2 * l) hb
    have ha_eq : a + 2 * l = u + (b + 1) * (2 * l) := by dsimp only [a]; ring
    omega
  have hW_card : W.card = l := by
    simp only [W, Nat.card_Ico]
    omega
  have hterm : ∀ r ∈ W, l ^ 5 ≤ g r := by
    intro r hr
    rw [mem_Ico] at hr
    have hsup_le : ((range (r + 1)).filter P).sup id ≤ a := by
      refine Finset.sup_le fun i hi => ?_
      obtain ⟨hir, hiP⟩ := mem_filter.mp hi
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hir)
      change i ≤ a
      by_contra hgt
      have h2 : a + 2 * l = u + (b + 1) * (2 * l) := by dsimp only [a]; ring
      exact hempty i (by omega) (by omega) hiP
    have hdiff : l ≤ r - ((range (r + 1)).filter P).sup id := by omega
    exact Nat.pow_le_pow_left hdiff 5
  have hlb : l ^ 6 ≤ ∑ r ∈ range N, g r := by
    calc
      l ^ 6 = l * l ^ 5 := by ring
      _ = W.card * l ^ 5 := by rw [hW_card]
      _ = ∑ _r ∈ W, l ^ 5 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ W, g r := Finset.sum_le_sum hterm
      _ ≤ ∑ r ∈ range N, g r := Finset.sum_le_sum_of_subset hW_sub
  exact (not_le_of_gt hsum) hlb
