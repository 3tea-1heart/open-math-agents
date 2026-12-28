import OMAReductions.R_oeis_a057171_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a057171_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → StrictMono a →
    Set.range a = {k : ℕ | OMA.S_oeis_a057171.isExponent k} →
    Filter.Tendsto (fun i : ℕ => Real.logb 5 (a i : ℝ) / (i : ℝ))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → StrictMono a →
    Set.range a = {k : ℕ | OMA.S_oeis_a057171.isExponent k} →
    Filter.Tendsto (fun i : ℕ => Real.logb 5 (a i : ℝ) / (i : ℝ))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))

theorem main : H1 → H2 → OMA.R_oeis_a057171_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a057171_R1_H2_R1
