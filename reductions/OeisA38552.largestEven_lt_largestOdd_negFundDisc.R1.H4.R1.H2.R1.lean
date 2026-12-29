import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1_H2_R1

open NumberField OeisA38552

def H1 : Prop :=
  ∀ n e : ℕ, 300 < n → n ≤ 600 → 30256 < n → Even n → ¬ (n / 2).Prime → Even e →
    IsFundamentalDiscr (-(e : ℤ)) → classNumberOfDiscriminant (-(e : ℤ)) = n →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = n} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = n) →
    ∃ d : ℕ, e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n

def H2 : Prop :=
  ∀ n e : ℕ, 600 < n → 30256 < n → Even n → ¬ (n / 2).Prime → Even e →
    IsFundamentalDiscr (-(e : ℤ)) → classNumberOfDiscriminant (-(e : ℤ)) = n →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧
      classNumberOfDiscriminant (-(m : ℤ)) = n} e →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = n) →
    ∃ d : ℕ, e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1.H2 := by
  intro h1 h2 n e hlo
  by_cases h : n ≤ 600
  · exact h1 n e hlo h
  · exact h2 n e (Nat.lt_of_not_ge h)

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1_H2_R1
