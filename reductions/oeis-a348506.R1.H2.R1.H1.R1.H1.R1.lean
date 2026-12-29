import OMAReductions.R_oeis_a348506_R1_H2_R1_H1_R1

/-!
Split H1 at s.card = 10.
-/

namespace OMA.R_oeis_a348506_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (s : Finset ℕ), s.card ≤ 10 → ∀ (e : ℕ → ℕ) (c : ℕ), 2 ∈ s → 3 ≤ s.card →
    (∀ p ∈ s, Nat.Prime p) →
    (∀ p ∈ s, 2 ≤ e p) →
    (∀ p ∈ s, e p < (Nat.log p (1+2*s.card*(∏ q ∈ s, q))+1)*(2^s.card-1)) →
    (∀ t : Finset ℕ, t ⊆ s → t.Nonempty → ∃ p ∈ t, 1+p^(e p) ≤
      2*t.card*(∏ q ∈ s \ t, ∑ i ∈ range (e q+1), q^i)*(∏ q ∈ t, q)) →
    3 ≤ c → Odd c →
    c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) →
    (0 : ℤ) = (∑ p ∈ s, if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1) →
    (∏ p ∈ s, ∑ i ∈ range (e p + 1), p^i) ≠
      (∏ p ∈ s, (1+p^(e p))) * c

def H2 : Prop :=
  ∀ (s : Finset ℕ), 10 < s.card → ∀ (e : ℕ → ℕ) (c : ℕ), 2 ∈ s → 3 ≤ s.card →
    (∀ p ∈ s, Nat.Prime p) →
    (∀ p ∈ s, 2 ≤ e p) →
    (∀ p ∈ s, e p < (Nat.log p (1+2*s.card*(∏ q ∈ s, q))+1)*(2^s.card-1)) →
    (∀ t : Finset ℕ, t ⊆ s → t.Nonempty → ∃ p ∈ t, 1+p^(e p) ≤
      2*t.card*(∏ q ∈ s \ t, ∑ i ∈ range (e q+1), q^i)*(∏ q ∈ t, q)) →
    3 ≤ c → Odd c →
    c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) →
    (0 : ℤ) = (∑ p ∈ s, if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1) →
    (∏ p ∈ s, ∑ i ∈ range (e p + 1), p^i) ≠
      (∏ p ∈ s, (1+p^(e p))) * c

theorem main : H1 → H2 → OMA.R_oeis_a348506_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 s
  by_cases h : s.card ≤ 10
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a348506_R1_H2_R1_H1_R1_H1_R1
