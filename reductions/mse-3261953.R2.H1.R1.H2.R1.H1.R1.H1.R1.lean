import OMAReductions.R_mse_3261953_R2_H1_R1_H2_R1_H1_R1

-- Reduction mse-3261953.R2.H1.R1.H2.R1.H1.R1.H1.R1 of step mse-3261953.R2.H1.R1.H2.R1.H1.R1.H1
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Odysseus, source team/odysseus/dec27am/mse-3261953.R2.H1.R1.H2.R1.H1.R1.H1.R1.lean, 2026-12-27

/-!
Split the odd-anchor fourth-order prime-quadruple lower bound
(`mse-3261953.R2.H1.R1.H2.R1.H1.R1.H1`) by the parity of the exponent `t.1 ∈ Ico (12*N) (13*N)`:
- `H1`: even `t.1` (`3^k ≡ 1 (mod 8)`),
- `H2`: odd `t.1` (`3^k ≡ 3 (mod 8)`).
Both halves have asymptotic Poisson(λ) fourth factorial moment `λ^4 ≈ 80.917762 > 80.892032 = 2.999^4`,
and summing the two disjoint halves recovers the full odd-anchor rectangle bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H2_R1_H1_R1_H1_R1

open Finset Filter
open scoped Classical

/-- Fourth-order prime-quadruple lower estimate on odd anchors (`t.2` even) and even exponents (`t.1` even). -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    2999^4 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Even).card ≤ 24 * 1000^4 *
      ∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4

/-- Fourth-order prime-quadruple lower estimate on odd anchors (`t.2` even) and odd exponents (`t.1` odd). -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    2999^4 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Even).card ≤ 24 * 1000^4 *
      ∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj_k : Disjoint ((Ico (12*N) (13*N)).filter Even) ((Ico (12*N) (13*N)).filter Odd) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    exact Nat.not_even_iff_odd.mpr hk2.2 hk1.2
  have hunion_k : (Ico (12*N) (13*N)).filter Even ∪ (Ico (12*N) (13*N)).filter Odd = Ico (12*N) (13*N) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases Nat.even_or_odd k with he | ho
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, ho⟩
  have hcard : ((Ico (12*N) (13*N)).filter Even).card + ((Ico (12*N) (13*N)).filter Odd).card = N := by
    rw [← Finset.card_union_of_disjoint hdisj_k, hunion_k, Nat.card_Ico]
    omega
  have hdisj :
      Disjoint ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even)
               ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_product, Finset.mem_filter] at ht1 ht2
    exact Nat.not_even_iff_odd.mpr ht2.1.2 ht1.1.2
  have hunion :
      ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even) ∪
      ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even) =
      Ico (12*N) (13*N) ×ˢ (range N).filter Even := by
    ext t
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro (⟨⟨ha, _⟩, hb⟩ | ⟨⟨ha, _⟩, hb⟩) <;> exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      rcases Nat.even_or_odd t.1 with he | ho
      · exact Or.inl ⟨⟨ha, he⟩, hb⟩
      · exact Or.inr ⟨⟨ha, ho⟩, hb⟩
  have hsum :
      (∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4) +
      (∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4) =
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hN : 2999^4 * N * ((range N).filter Even).card =
      2999^4 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Even).card +
      2999^4 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Even).card := by
    rw [← add_mul, ← mul_add, hcard]
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H2_R1_H1_R1_H1_R1
