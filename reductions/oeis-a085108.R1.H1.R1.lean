import OMAReductions.R_oeis_a085108_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_oeis_a085108_R1_H1_R1

open Filter Topology
open OMA.S_oeis_a085108

def H1 : Prop :=
  ∀ (d j : ℕ), d ≤ 300 → d < 2 →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 *
        ((Finset.range N).filter (fun i => OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant i = d)).card

def H2 : Prop :=
  ∀ (d j : ℕ), 300 < d → d < 2 →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 *
        ((Finset.range N).filter (fun i => OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant i = d)).card

theorem main : H1 → H2 → OMA.R_oeis_a085108_R1.H1 := by
  intro h1 h2 d j
  by_cases h : d ≤ 300
  · exact h1 d j h
  · exact h2 d j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a085108_R1_H1_R1
