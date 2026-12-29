import OMAReductions.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H1_R1

-- Reduction mse-3261953.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step mse-3261953.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Grace, source team/grace/dec27am/mse-3261953.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean, 2026-12-27

/-!
Split the raw second-moment lower bound on odd anchors with even exponent
(mse-3261953.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1, where t.2 is even and t.1 is even)
by the residue of the even exponent t.1 modulo 4:
- H1: t.1 = 0 mod 4,
- H2: t.1 = 2 mod 4.
Every even natural number is congruent to 0 or 2 modulo 4, so these two classes
partition the even exponents in Ico (12*N) (13*N). Both halves keep the constant
11994001, and summing the two disjoint rectangle bounds recovers the parent bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset Filter
open scoped Classical

private lemma even_mod_four {k : ℕ} (hk : Even k) : k % 4 = 0 ∨ k % 4 = 2 := by
  obtain ⟨m, rfl⟩ := hk
  omega

private lemma card_mod4_split (N : ℕ) :
    (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0)).card +
    (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2)).card =
    ((Ico (12*N) (13*N)).filter Even).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Ico (12*N) (13*N)).filter Even) (p := fun k => k % 4 = 0)
  have h2 : ((Ico (12*N) (13*N)).filter Even).filter (fun k => ¬ k % 4 = 0) =
      ((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2) := by
    apply Finset.filter_congr
    intro k hk
    simp only [Finset.mem_filter] at hk
    have := even_mod_four hk.2
    omega
  rw [h2] at h
  exact h

/-- Raw second-moment lower estimate on odd anchors with even exponent t.1 = 0 mod 4. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0)).card *
      ((range N).filter Even).card ≤ 1000^2 *
      ∑ t ∈ ((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

/-- Raw second-moment lower estimate on odd anchors with even exponent t.1 = 2 mod 4. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2)).card *
      ((range N).filter Even).card ≤ 1000^2 *
      ∑ t ∈ ((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj :
      Disjoint
        (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Even)
        (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Even) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_product, Finset.mem_filter] at ht1 ht2
    omega
  have hunion :
      (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Even) ∪
      (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Even) =
      (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even := by
    ext t
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro (⟨⟨⟨ha, he⟩, _⟩, hb⟩ | ⟨⟨⟨ha, he⟩, _⟩, hb⟩) <;> exact ⟨⟨ha, he⟩, hb⟩
    · rintro ⟨⟨ha, he⟩, hb⟩
      rcases even_mod_four he with h0 | h2'
      · exact Or.inl ⟨⟨⟨ha, he⟩, h0⟩, hb⟩
      · exact Or.inr ⟨⟨⟨ha, he⟩, h2'⟩, hb⟩
  have hsum :
      (∑ t ∈ ((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) +
      (∑ t ∈ ((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) =
      ∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcard :
      11994001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Even).card =
      11994001 * (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0)).card *
        ((range N).filter Even).card +
      11994001 * (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2)).card *
        ((range N).filter Even).card := by
    have hc := card_mod4_split N
    calc
      11994001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Even).card
          = 11994001 *
              ((((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0)).card +
               (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2)).card) *
              ((range N).filter Even).card := by rw [hc]
      _ = 11994001 * (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 0)).card *
            ((range N).filter Even).card +
          11994001 * (((Ico (12*N) (13*N)).filter Even).filter (fun k => k % 4 = 2)).card *
            ((range N).filter Even).card := by ring
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
