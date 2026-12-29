import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H3_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H3_R1_H2_R1

open NumberField OeisA38552

def H1 : Prop :=
  ∀ p e : ℕ, 300 < p → p ≤ 600 → 30256 < 2 * p → p.Prime → Even e → IsFundamentalDiscr (-(e : ℤ)) →
    classNumberOfDiscriminant (-(e : ℤ)) = 2 * p →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = 2 * p} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = 2 * p) →
    ∃ (d q : ℕ) (x y : ℤ), e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      q.Prime ∧ 2 < q ∧ 4 * q < d ∧ ¬ (q : ℤ) ∣ x ∧
      x ^ 2 + (d : ℤ) * y ^ 2 = 4 * (q : ℤ) ^ p ∧
      Even (classNumberOfDiscriminant (-(d : ℤ))) ∧
      0 < classNumberOfDiscriminant (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) < 4 * p

def H2 : Prop :=
  ∀ p e : ℕ, 600 < p → 30256 < 2 * p → p.Prime → Even e → IsFundamentalDiscr (-(e : ℤ)) →
    classNumberOfDiscriminant (-(e : ℤ)) = 2 * p →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = 2 * p} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = 2 * p) →
    ∃ (d q : ℕ) (x y : ℤ), e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      q.Prime ∧ 2 < q ∧ 4 * q < d ∧ ¬ (q : ℤ) ∣ x ∧
      x ^ 2 + (d : ℤ) * y ^ 2 = 4 * (q : ℤ) ^ p ∧
      Even (classNumberOfDiscriminant (-(d : ℤ))) ∧
      0 < classNumberOfDiscriminant (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) < 4 * p

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H3_R1.H2 := by
  intro h1 h2 p e hlo
  by_cases h : p ≤ 600
  · exact h1 p e hlo h
  · exact h2 p e (Nat.lt_of_not_ge h)

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H3_R1_H2_R1
