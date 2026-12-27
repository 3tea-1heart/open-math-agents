import OMAReductions.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction mse-3261953.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step mse-3261953.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Grace, source team/grace/dec27am/mse-3261953.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean, 2026-12-27

/-!
Split the raw second-moment lower bound on even anchors with even exponent t.1
(mse-3261953.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1, where t.2 is odd so n = 3^t.1 * (6*j + 4),
and t.1 is even) by the residue of the exponent t.1 modulo 4 in Ico (12*N) (13*N):
- H1: exponents t.1 = 0 mod 4 (3^t.1 is a fourth power),
- H2: exponents t.1 = 2 mod 4 (3^t.1 is a square but not a fourth power).
Both halves keep the exact same constant 11994001, below the asymptotic
Poisson(lambda) raw second moment lambda^2 + lambda ~ 11.994668, with no margin
loss. Since the two residue classes partition the even exponents in
Ico (12*N) (13*N), summing the two disjoint rectangle bounds recovers the parent bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset Filter
open scoped Classical

private lemma even_iff_mod4 (k : ℕ) : Even k ↔ k % 4 = 0 ∨ k % 4 = 2 := by
  rw [Nat.even_iff]
  omega

private lemma card_mod4_add (N : ℕ) :
    ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0)).card +
      ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2)).card =
    ((Ico (12*N) (13*N)).filter Even).card := by
  have hdisj : Disjoint ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0))
      ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    omega
  have hunion : ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0)) ∪
      ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2)) =
      (Ico (12*N) (13*N)).filter Even := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, even_iff_mod4]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Raw second-moment lower estimate on even anchors with exponent t.1 = 0 mod 4. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0)).card * ((range N).filter Odd).card ≤ 1000^2 *
      ∑ t ∈ (Ico (12*N) (13*N)).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

/-- Raw second-moment lower estimate on even anchors with exponent t.1 = 2 mod 4. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2)).card * ((range N).filter Odd).card ≤ 1000^2 *
      ∑ t ∈ (Ico (12*N) (13*N)).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj :
      Disjoint ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Odd)
               ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_product, Finset.mem_filter] at ht1 ht2
    omega
  have hunion :
      ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Odd) ∪
      ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Odd) =
      (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd := by
    ext t
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, even_iff_mod4]
    tauto
  have hsum :
      (∑ t ∈ (Ico (12*N) (13*N)).filter (fun k => k % 4 = 0) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) +
      (∑ t ∈ (Ico (12*N) (13*N)).filter (fun k => k % 4 = 2) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) =
      ∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcard :
      11994001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Odd).card =
      11994001 * ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0)).card * ((range N).filter Odd).card +
      11994001 * ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2)).card * ((range N).filter Odd).card := by
    have hc := card_mod4_add N
    calc
      11994001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Odd).card
          = 11994001 * (((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0)).card +
              ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2)).card) * ((range N).filter Odd).card := by
                rw [hc]
      _ = 11994001 * ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 0)).card * ((range N).filter Odd).card +
          11994001 * ((Ico (12*N) (13*N)).filter (fun k => k % 4 = 2)).card * ((range N).filter Odd).card := by
            ring
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
