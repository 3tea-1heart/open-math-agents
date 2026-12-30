import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
# A static least-action problem for the doubling defect at zero
Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex (GPT-6).
Source: https://oeis.org/A402155/a402155.txt, and the stack and conservation
identities of @kamn in https://github.com/lefttosolve2/open-math-agents/pull/188176.

H1 is an exact threshold test. At the (k+1)-st zero landing the source has
fired 4k+1 times. The actual departures give the pointwise least table satisfying
the displayed inequalities, by the first excess departure argument. Its incoming
count at the source is M k. A standalone Lean proof of this bridge and the converse
to this reduction is available in Lattice.lean at
https://github.com/Magicalliuning/math-research-supplements/tree/ffd83d7990adbe17e38977e47e50fac16fef5d52/increments/rotor

H2 is a static integer problem on the half-plane with the source value fixed.
It involves no walkers, clocks, harmonic measure, limits or cutoffs. It is open.
With this normalization every non-south direction at the source sends exactly k.
-/

namespace OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a402155

def H1 : Prop :=
  let A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ℕ :=
    (u (x,y+1)+3)/4 + (u (x-1,y)+2)/4 + (u (x,y-1)+1)/4 + u (x+1,y)/4
  let M (k : ℕ) : ℕ := sInf {r : ℕ | ∃ u : ℤ × ℤ → ℕ,
    ((∀ x : ℤ, u (x,0) = 0) ∧ u (0,1) = 4*k+1 ∧
     ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → A u x y ≤ u (x,y)) ∧ A u 0 1 = r}
  ∀ n k : ℕ, k+1 ≤ c n 0 ↔ 4*k+1 ≤ n + M k

def H2 : Prop :=
  let A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ℕ :=
    (u (x,y+1)+3)/4 + (u (x-1,y)+2)/4 + (u (x,y-1)+1)/4 + u (x+1,y)/4
  let M (k : ℕ) : ℕ := sInf {r : ℕ | ∃ u : ℤ × ℤ → ℕ,
    ((∀ x : ℤ, u (x,0) = 0) ∧ u (0,1) = 4*k+1 ∧
     ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → A u x y ≤ u (x,y)) ∧ A u 0 1 = r}
  ∃ b : ℕ, ∀ k : ℕ, |(M (2*k) : ℤ) - 2 * (M k : ℤ)| ≤ b

lemma count_growth {i j : ℕ} (h : i ≤ j) : c j 0 + i ≤ c i 0 + j := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ j _ ih =>
    have step : c (j+1) 0 = c j 0 + if a (j+1) = 0 then 1 else 0 := by
      simp only [c,Finset.card_filter]
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [step]
    split <;> omega

lemma transfer (M : ℕ → ℕ) (clock : ∀ n k : ℕ, k+1 ≤ c n 0 ↔ 4*k+1 ≤ n + M k)
    (defect : ∃ b : ℕ, ∀ k : ℕ, |(M (2*k) : ℤ) - 2 * (M k : ℤ)| ≤ b) :
    ∃ D : ℕ, ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ D := by
  obtain ⟨b,hb⟩ := defect
  refine ⟨b+1, fun n => ?_⟩
  rw [abs_le]
  constructor
  · by_cases h : c n 0 = 0
    · omega
    let j := c n 0 - 1
    have hj : c n 0 = j+1 := by dsimp [j]; omega
    have pre := (clock n j).mp hj.ge
    have bound := abs_le.mp (hb j)
    have lo := (clock (2*n+b) (2*j)).mpr (by omega)
    have rate := count_growth (show 2*n ≤ 2*n+b by omega)
    omega
  · let k := c n 0
    have hk : c n 0 = k := rfl
    have post := mt (clock n k).mpr (by omega)
    have bound := abs_le.mp (hb k)
    by_cases h : b ≤ 2*n
    · have hi := mt (clock (2*n-b) (2*k)).mp (by omega)
      have rate := count_growth (show 2*n-b ≤ 2*n by omega)
      omega
    · have rate := count_growth (show 0 ≤ 2*n by omega)
      have base : c 0 0 = 0 := by simp [c]
      omega

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro bridge defect
  let A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ℕ :=
    (u (x,y+1)+3)/4 + (u (x-1,y)+2)/4 + (u (x,y-1)+1)/4 + u (x+1,y)/4
  let M (k : ℕ) : ℕ := sInf {r : ℕ | ∃ u : ℤ × ℤ → ℕ,
    ((∀ x : ℤ, u (x,0) = 0) ∧ u (0,1) = 4*k+1 ∧
     ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → A u x y ≤ u (x,y)) ∧ A u 0 1 = r}
  exact transfer M bridge defect

end OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R1
