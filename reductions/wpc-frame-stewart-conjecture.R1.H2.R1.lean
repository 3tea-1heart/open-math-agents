import OMAReductions.R_wpc_frame_stewart_conjecture_R1

/-!
# Tetrahedral Lower Bounds and 5-Peg vs. `≥ 6`-Peg Split for the Frame–Stewart Conjecture (`R1.H2`)

Unconditionally derives the explicit disk-count lower bounds `21 ≤ n` (for `p = 5`, from
`6.choose 3 = 20 < n`) and `36 ≤ n` (for `6 ≤ p`, from `7.choose 3 = 35 ≤ (p + 1).choose 3 < n`),
and splits `wpc-frame-stewart-conjecture.R1.H2` into:
- `H1`: the 5-peg Tower of Hanoi (`p = 5`, `21 ≤ n`, the smallest open peg count);
- `H2`: higher peg counts (`6 ≤ p`, `36 ≤ n`, `(p + 1).choose 3 < n`).
-/

open OMA.S_wpc_frame_stewart_conjecture

namespace OMA.R_wpc_frame_stewart_conjecture_R1_H2_R1

private lemma choose3_ge_35 {p : ℕ} (hp : 6 ≤ p) : 35 ≤ (p + 1).choose 3 := by
  have h1 : (7 : ℕ).choose 3 = 35 := by decide
  rw [← h1]
  exact Nat.choose_le_choose 3 (by omega)

/-- 5-peg Frame–Stewart conjecture past the tetrahedral threshold (`21 ≤ n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → fs 5 n ≤ optMoves 5 n

/-- Frame–Stewart conjecture for `6 ≤ p` pegs past the tetrahedral threshold (`36 ≤ n`). -/
def H2 : Prop :=
  ∀ p n : ℕ, 6 ≤ p → 36 ≤ n → (p + 1).choose 3 < n → fs p n ≤ optMoves p n

theorem main : H1 → H2 → OMA.R_wpc_frame_stewart_conjecture_R1.H2 := by
  intro h1 h2 p n hp5 _ htet
  by_cases hp_eq : p = 5
  · subst hp_eq
    have h6c3 : (5 + 1).choose 3 = 20 := by decide
    have hn21 : 21 ≤ n := by omega
    exact h1 n hn21
  · have hp6 : 6 ≤ p := by omega
    have h35 : 35 ≤ (p + 1).choose 3 := choose3_ge_35 hp6
    exact h2 p n hp6 (by omega) htet

end OMA.R_wpc_frame_stewart_conjecture_R1_H2_R1
