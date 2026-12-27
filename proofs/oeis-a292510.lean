import OMAStatements.S_oeis_a292510

-- Seiichi Manyama's A292510. The seven-term split is from the OEIS entry.
-- Builds on PRs #15450 and #32372. Test intercepts and slopes simultaneously.

open Finset OMA.S_oeis_a292510

theorem OMA.solution : type_of% @OMA.S_oeis_a292510.main := by
  intro n hn
  have h : 7 ∈ {k : ℕ | 1 ≤ k ∧ Splits n k} := by
    refine ⟨by decide, {1,2,4,7}, by decide, ?_⟩
    rw [show Icc 1 7 \ {1,2,4,7} = ({3,5,6} : Finset ℕ) by decide]
    simp [p, Nat.choose]
    ring
  refine le_antisymm (Nat.sInf_le h) (le_csInf ⟨7,h⟩ ?_)
  rintro k ⟨hk,A,hA,e⟩
  by_contra! lt
  let s (S : Finset ℕ) := ∑ i ∈ S, i.choose 2
  let b (S : Finset ℕ) := ∑ i ∈ S, i
  let ahead (S T) := s S ≤ s T ∧ 4*s S+b S < 4*s T+b T
  have test : ∀ j ∈ Icc 1 6, ∀ S ∈ (Icc 1 j).powerset,
      ahead S (Icc 1 j \ S) ∨ ahead (Icc 1 j \ S) S := by
    unfold ahead s b
    decide
  simp only [p,sum_add_distrib,← mul_sum] at e
  change (n-2)*s A + b A = (n-2)*s (Icc 1 k \ A) + b (Icc 1 k \ A) at e
  rcases test k (mem_Icc.mpr ⟨hk,by omega⟩) A (mem_powerset.mpr hA) with ⟨_,_⟩ | ⟨_,_⟩ <;> nlinarith [show 4 ≤ n-2 by omega]
