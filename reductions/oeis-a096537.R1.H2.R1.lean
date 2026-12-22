import OMAReductions.R_oeis_a096537_R1

namespace OMA.R_oeis_a096537_R1_H2_R1

/-- Truncation-degree stability of the exponential tower: for every `r ≤ d`, `(tower d m k).coeff r = (tower r m k).coeff r`. -/
def H1 : Prop :=
  ∀ m k d r : ℕ, r ≤ d →
    (OMA.S_oeis_a096537.tower d m k).coeff r = (OMA.S_oeis_a096537.tower r m k).coeff r

/-- Canonical saddle-point asymptotic for `(tower n n 2).coeff n` without the outer `n + 1` truncation parameter. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (((OMA.S_oeis_a096537.tower n n 2).coeff n : ℚ) : ℝ) /
        (Real.sqrt (2 * Real.pi) * (((n + 1 : ℕ) : ℝ) / (Real.exp 1 - 1)) ^ (n + 1)))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → OMA.R_oeis_a096537_R1.H2 := by
  intro h1 h2
  refine h2.congr' ?_
  refine Filter.Eventually.of_forall fun n => ?_
  dsimp
  rw [h1 n 2 (n + 1) n (Nat.le_succ n)]

end OMA.R_oeis_a096537_R1_H2_R1
