import OMAReductions.R_oeis_a317190_R1_H2_R1
import Mathlib

/-!
# Adjacent variation of diagonal blocking counts
Credit: @Zihanbubu. Source: https://oeis.org/A317190 and https://oeis.org/A274528.

At each index let d count the off-diagonal attacks by a fixed label.
If the total number of attacks has a sublinear deficit from t, positive
variation per index forces a positive density of repeated attacks.
No particular pair of the three families needs to have positive density.
-/

namespace OMA.R_oeis_a317190_R1_H2_R1_H1_R1

open Finset Filter

def H1 : Prop :=
  ∀ (A B C : ℕ → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred C] (t : ℕ),
    let d := fun n : ℕ => (if A n then (1 : ℝ) else 0) +
        (if B n then 1 else 0) + (if C n then 1 else 0)
    4 * (((Icc 1 t).filter fun n => A n ∨ B n ∨ C n).card : ℝ) +
      (∑ n ∈ Ico 1 t, |d (n+1) - d n|) ≤
      2 * (t + (((Icc 1 t).filter A).card : ℝ) +
        (((Icc 1 t).filter B).card : ℝ) + (((Icc 1 t).filter C).card : ℝ))

def H2 : Prop :=
  ∀ (a : ℕ → ℕ → ℕ), a 0 0 ≤ 300 →
    (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v : ℕ,
      let A := fun n => ∃ r < n, a r n = v
      let B := fun n => ∃ k < n, a n k = v
      let C := fun n => ∃ k < n, a (2*n-k) k = v
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
        (1-ε) * (t : ℝ) ≤ (((Icc 1 t).filter A).card : ℝ) +
          (((Icc 1 t).filter B).card : ℝ) + (((Icc 1 t).filter C).card : ℝ)

def H3 : Prop :=
  ∀ (a : ℕ → ℕ → ℕ), a 0 0 ≤ 300 →
    (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v : ℕ,
      let A := fun n => ∃ r < n, a r n = v
      let B := fun n => ∃ k < n, a n k = v
      let C := fun n => ∃ k < n, a (2*n-k) k = v
      let d := fun n : ℕ => (if A n then (1 : ℝ) else 0) +
        (if B n then 1 else 0) + (if C n then 1 else 0)
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
        δ * (t : ℝ) ≤ ∑ n ∈ Ico 1 t, |d (n+1) - d n|

theorem main : H1 → H2 → H3 → OMA.R_oeis_a317190_R1_H2_R1.H1 := by
  intro variation mass osc a h₀ ha v
  obtain ⟨δ, hp, ho⟩ := osc a h₀ ha v
  have hm := mass a h₀ ha v (δ/4) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hm.and ho)
  refine ⟨δ / 8, by positivity, T, ?_⟩
  intro t ht
  obtain ⟨hm', ho'⟩ := hT t ht
  have hv := variation (fun n => ∃ r < n, a r n = v)
    (fun n => ∃ k < n, a n k = v) (fun n => ∃ k < n, a (2*n-k) k = v) t
  dsimp only at hv
  linarith only [hm', ho', hv]

end OMA.R_oeis_a317190_R1_H2_R1_H1_R1
