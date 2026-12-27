import OMAStatements.S_oeis_a288663

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/62d7e2ef2e840ce5eea183ac155ffbe095a4499a/proofs/oeis-a288663.lean

open OMA.S_oeis_a288663 Finset PowerSeries

lemma m n : ∀ x y, cell 493 n x y = cell 493 n y x ∧ cell 493 n x (-y) = cell 493 n x y := by
  induction n <;> unfold cell <;> grind

lemma s (n:ℕ) : ∀ x y : ℤ, 0≤y → y≤x → x≤y+3∨n<2*x → (cell 493 n x y ↔ if n<2*x then ¬2∣n else x=y+1 ∨ x=y∧2∣n∧(2*x<n∨x=0) ∨ x=y+2∧(2∣n ↔ ¬2∣x∧2*x<n) ∨ x=y+3∧(2∣y → 2*x<n)) := by
  have t : ∀ c d e f g : Bool, (493).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = ((c ↔ ¬(d=e∧e=f∧f=g)) ∨ (d^^e^^f^^g)) := by decide
  induction n <;> intros <;> simp only [cell, t] <;> grind (splits := 50) [m]

theorem OMA.solution : type_of% @OMA.S_oeis_a288663.main := by
  have t n : a (n+3) = 2*a (n+1) + if 2∣n then 2^(n+3) else 1 := by
    rw [a, sum_range_succ', sum_range_succ, a, mul_sum, add_assoc]
    congr 1
    · congr! 1 with k h
      grind [s, pow_succ (2:ℤ) (n+1-k)]
    grind [s]
  have : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 1 := by decide
  constructor
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|_|n) <;> simp [*, sq, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
