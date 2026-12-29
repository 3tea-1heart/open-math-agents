import OMAReductions.R_oeis_a290735_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a290735_R2_H3_R1

open PowerSeries Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (∑ j ∈ range (n+1), ∑ S ∈ (range j).powerset,
      if 3*j+1 + (∑ i ∈ S, (2*i+1)) ≤ n ∧
        2*j+1 ∣ n - (3*j+1 + (∑ i ∈ S, (2*i+1))) then (-1:ℤ)^S.card else 0) <
    ((((range (n+2)) ×ˢ ((range (n+2)) ×ˢ (range (n+2)))).filter fun p =>
      n = p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2).card : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∑ j ∈ range (n+1), ∑ S ∈ (range j).powerset,
      if 3*j+1 + (∑ i ∈ S, (2*i+1)) ≤ n ∧
        2*j+1 ∣ n - (3*j+1 + (∑ i ∈ S, (2*i+1))) then (-1:ℤ)^S.card else 0) <
    ((((range (n+2)) ×ˢ ((range (n+2)) ×ˢ (range (n+2)))).filter fun p =>
      n = p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2).card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a290735_R2.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290735_R2_H3_R1
