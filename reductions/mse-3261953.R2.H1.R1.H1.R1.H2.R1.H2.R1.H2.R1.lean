import OMAReductions.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction mse-3261953.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step mse-3261953.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Rocky

/-!
Split the raw second-moment lower bound on even anchors with odd exponent
(mse-3261953.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2, where t.2 is odd and t.1 is odd)
by the residue of the odd exponent t.1 modulo 4:
- H1: t.1 = 1 mod 4,
- H2: t.1 = 3 mod 4.
Every odd natural number is congruent to 1 or 3 modulo 4, so these two classes
partition the odd exponents in Ico (12*N) (13*N). Both halves keep the constant
11994001, and summing the two disjoint rectangle bounds recovers the parent bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical

private lemma odd_mod_four {k : ℕ} (hk : Odd k) : k % 4 = 1 ∨ k % 4 = 3 := by
  obtain ⟨m, rfl⟩ := hk
  omega

private lemma card_mod4_split (N : ℕ) :
    (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1)).card +
    (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3)).card =
    ((Ico (12*N) (13*N)).filter Odd).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Ico (12*N) (13*N)).filter Odd) (p := fun k => k % 4 = 1)
  have h2 : ((Ico (12*N) (13*N)).filter Odd).filter (fun k => ¬ k % 4 = 1) =
      ((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3) := by
    apply Finset.filter_congr
    intro k hk
    simp only [Finset.mem_filter] at hk
    have := odd_mod_four hk.2
    omega
  rw [h2] at h
  exact h

/-- Raw second-moment lower estimate on even anchors with odd exponent t.1 = 1 mod 4. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1)).card *
      ((range N).filter Odd).card ≤ 1000^2 *
      ∑ t ∈ ((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

/-- Raw second-moment lower estimate on even anchors with odd exponent t.1 = 3 mod 4. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3)).card *
      ((range N).filter Odd).card ≤ 1000^2 *
      ∑ t ∈ ((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj :
      Disjoint
        (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1) ×ˢ (range N).filter Odd)
        (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3) ×ˢ (range N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_product, Finset.mem_filter] at ht1 ht2
    omega
  have hunion :
      (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1) ×ˢ (range N).filter Odd) ∪
      (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3) ×ˢ (range N).filter Odd) =
      (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd := by
    ext t
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro (⟨⟨⟨ha, ho⟩, _⟩, hb⟩ | ⟨⟨⟨ha, ho⟩, _⟩, hb⟩) <;> exact ⟨⟨ha, ho⟩, hb⟩
    · rintro ⟨⟨ha, ho⟩, hb⟩
      rcases odd_mod_four ho with h1' | h3'
      · exact Or.inl ⟨⟨⟨ha, ho⟩, h1'⟩, hb⟩
      · exact Or.inr ⟨⟨⟨ha, ho⟩, h3'⟩, hb⟩
  have hsum :
      (∑ t ∈ ((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) +
      (∑ t ∈ ((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) =
      ∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcard :
      11994001 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Odd).card =
      11994001 * (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1)).card *
        ((range N).filter Odd).card +
      11994001 * (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3)).card *
        ((range N).filter Odd).card := by
    have hc := card_mod4_split N
    calc
      11994001 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Odd).card
          = 11994001 *
              ((((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1)).card +
               (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3)).card) *
              ((range N).filter Odd).card := by rw [hc]
      _ = 11994001 * (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 1)).card *
            ((range N).filter Odd).card +
          11994001 * (((Ico (12*N) (13*N)).filter Odd).filter (fun k => k % 4 = 3)).card *
            ((range N).filter Odd).card := by ring
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
