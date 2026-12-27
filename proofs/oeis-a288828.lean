import OMAStatements.S_oeis_a288828

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a288828.lean (via LTS Wiki)

open OMA.S_oeis_a288828 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a288828.main := by
  have h : ∀ c d e f g : Bool, (515).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = (d=e∧e=f∧f=g∧(d→c):) := by decide
  have s n : ∀ x y, state (n+1) x y ↔ let r := x.natAbs+y.natAbs; n+1<r∨2∣r∧(r<n∨r=0) := by
    induction n <;> intros <;> rw [state, h] <;> grind (splits := 30) [state.eq_1]
  have t n : a (n+4) = 2*a (n+2) + 1 + 2^(n+4) := by
    rw [a, sum_range_succ', sum_range_succ, a, mul_sum]
    congr 2 <;> try grind
    congr! 1 with k
    grind [pow_succ 2 (n+2-k)]
  have : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 11 := by decide
  refine ⟨?_, ext ?_⟩ <;> rintro (_|_|_|_|_|_|n) <;> simp [sq, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> grind
