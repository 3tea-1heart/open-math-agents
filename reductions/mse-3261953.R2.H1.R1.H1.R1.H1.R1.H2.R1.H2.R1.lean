import OMAReductions.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H2_R1

-- Reduction mse-3261953.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step mse-3261953.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Rocky

/-!
Split H2 of mse-3261953.R2.H1.R1.H1.R1.H1.R1.H2.R1 (the upper bound with constant 1500
for the count of primes `p ≡ 5 (mod 6)` in the windows over odd `t.2`, i.e. even
anchors `n = 3^k * (6j + 4)`) by the parity of the exponent `t.1 ∈ Ico (12*N) (13*N)`:
- `H1`: even exponents `t.1`,
- `H2`: odd exponents `t.1`.
The even and odd exponents partition `Ico (12*N) (13*N)`, so the two rectangle sums add
to the parent sum and the two right-hand sides add to `1500 * N * #{odd t.2}`.
Both halves keep the constant `1500` (expected count per class
`(1/2) * 659 / (200 ln 3) ≈ 1.49962 < 1.5`), so the split loses no margin.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical

private lemma card_even_add_card_odd_Ico (N : ℕ) :
    ((Ico (12*N) (13*N)).filter Even).card + ((Ico (12*N) (13*N)).filter Odd).card = N := by
  have h := Finset.card_filter_add_card_filter_not (s := Ico (12*N) (13*N)) (p := fun k => Even k)
  have hodd : (Ico (12*N) (13*N)).filter (fun k => ¬ Even k) =
      (Ico (12*N) (13*N)).filter Odd := by
    apply Finset.filter_congr
    intro k _
    simp [Nat.not_even_iff_odd]
  rw [hodd, Nat.card_Ico, show 13 * N - 12 * N = N by omega] at h
  exact h

/-- Upper bound for the primes `≡ 5 (mod 6)` over even exponents `t.1` and odd `t.2`. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card) ≤
      1500 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Odd).card

/-- Upper bound for the primes `≡ 5 (mod 6)` over odd exponents `t.1` and odd `t.2`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card) ≤
      1500 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Odd).card

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj :
      Disjoint ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd)
               ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_product, Finset.mem_filter] at ht1 ht2
    exact Nat.not_even_iff_odd.mpr ht2.1.2 ht1.1.2
  have hunion :
      ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd) ∪
      ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd) =
      Ico (12*N) (13*N) ×ˢ (range N).filter Odd := by
    ext t
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro (⟨⟨ha, _⟩, hb⟩ | ⟨⟨ha, _⟩, hb⟩) <;> exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      rcases Nat.even_or_odd t.1 with he | ho
      · exact Or.inl ⟨⟨ha, he⟩, hb⟩
      · exact Or.inr ⟨⟨ha, ho⟩, hb⟩
  have hsum :
      (∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card) +
      (∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card) =
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcard :
      1500 * N * ((range N).filter Odd).card =
      1500 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Odd).card +
      1500 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Odd).card := by
    have hc := card_even_add_card_odd_Ico N
    calc
      1500 * N * ((range N).filter Odd).card
          = 1500 * (((Ico (12*N) (13*N)).filter Even).card +
              ((Ico (12*N) (13*N)).filter Odd).card) * ((range N).filter Odd).card := by
                rw [hc]
      _ = 1500 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Odd).card +
          1500 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Odd).card := by
            ring
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
