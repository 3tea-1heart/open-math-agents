import OMAReductions.R_oeis_a179892_R1
import Mathlib

-- Reduction oeis-a179892.R1.H2.R2 of step oeis-a179892.R1.H2
-- Credit: @minimumnz
-- Source: https://oeis.org/A179892

namespace OMA.R_oeis_a179892_R1_H2_R2

open Finset OMA.S_oeis_a179892

/-!
Associate to an index a the two primes 6a-1 and 6a+1 whenever both are prime.
This sufficient family omits the exceptional pair 3,5.
Three distinct indices summing to m give all four odd numbers in
[6m-3, 6m+3] by changing signs. There is no ordering issue between pairs.

For m at least 50 put t = floor(m/16). The first estimate counts
individual indices at most t. The second is an exceptional-set estimate
for sums of TWO indices greater than t. It does not test whether the
complementary small index gives a pair of primes. The two bounds have a
common threshold so that reflection about m/2 forces an intersection.
Both estimates are conjectural and are only sufficient for this step.
-/

private lemma reflect_index (m t : ℕ) (ht : t ≤ m) (A E : Finset ℕ)
    (hA : A ⊆ Icc 1 t) (hlo : 2*t ≤ A.card^2) (hhi : E.card^2 < 2*t) :
    ∃ a ∈ A, m - a ∉ E := by
  by_contra! hall
  have hle : A.card ≤ E.card := by
    apply card_le_card_of_injOn (fun a => m-a)
    · exact fun a ha => hall a ha
    · intro a ha b hb heq
      have ha' := (mem_Icc.mp (hA ha)).2
      have hb' := (mem_Icc.mp (hA hb)).2
      change m-a = m-b at heq
      omega
  exact (Nat.not_le_of_gt hhi) (hlo.trans (Nat.pow_le_pow_left hle 2))

private lemma endpoints {a : ℕ} (ha : 1 ≤ a)
    (h : Nat.Prime (6*a-1) ∧ Nat.Prime (6*a+1)) :
    IsTwinPrimeMember (6*a-1) ∧ IsTwinPrimeMember (6*a+1) := by
  constructor
  · refine ⟨h.1, Or.inl ?_⟩
    rw [show 6*a-1+2 = 6*a+1 by omega]
    exact h.2
  · refine ⟨h.2, Or.inr ⟨by omega, ?_⟩⟩
    rw [show 6*a+1-2 = 6*a-1 by omega]
    exact h.1

private lemma odd_block {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hp : Nat.Prime (6*a-1) ∧ Nat.Prime (6*a+1))
    (hq : Nat.Prime (6*b-1) ∧ Nat.Prime (6*b+1))
    (hr : Nat.Prime (6*c-1) ∧ Nat.Prime (6*c+1)) :
    ∀ n : ℕ, Odd n → 6*(a+b+c) ≤ n+3 → n ≤ 6*(a+b+c)+3 →
      ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
        p < q ∧ q < r ∧ p + q + r = n := by
  obtain ⟨hp₁,hp₂⟩ := endpoints ha hp
  obtain ⟨hq₁,hq₂⟩ := endpoints (by omega) hq
  obtain ⟨hr₁,hr₂⟩ := endpoints (by omega) hr
  rintro n ⟨k,hk⟩ hlo hhi
  have hcases : n + 3 = 6*(a+b+c) ∨ n + 1 = 6*(a+b+c) ∨
      n = 6*(a+b+c)+1 ∨ n = 6*(a+b+c)+3 := by omega
  rcases hcases with h | h | h | h
  · exact ⟨_, _, _, hp₁, hq₁, hr₁, by omega, by omega, by omega⟩
  · exact ⟨_, _, _, hp₁, hq₁, hr₂, by omega, by omega, by omega⟩
  · exact ⟨_, _, _, hp₁, hq₂, hr₂, by omega, by omega, by omega⟩
  · exact ⟨_, _, _, hp₂, hq₂, hr₂, by omega, by omega, by omega⟩

-- At least sqrt(2t) pairs with index in [1,t].
def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t →
    2 * t ≤ ((Icc 1 t).filter fun a =>
      Nat.Prime (6*a-1) ∧ Nat.Prime (6*a+1)).card ^ 2

-- Fewer than sqrt(2t) exceptions to binary representation on an interval
-- of length t, with a cutoff that separates the two large indices from
-- any small index that may be used later.
def H2 : Prop :=
  ∀ m : ℕ, 50 ≤ m →
    let t := m / 16
    ∃ E : Finset ℕ, E.card ^ 2 < 2 * t ∧
      ∀ s : ℕ, m - t ≤ s → s < m → s ∉ E →
        ∃ b c : ℕ, t < b ∧ b < c ∧ b + c = s ∧
          (Nat.Prime (6*b-1) ∧ Nat.Prime (6*b+1)) ∧
          (Nat.Prime (6*c-1) ∧ Nat.Prime (6*c+1))

theorem main : H1 → H2 → OMA.R_oeis_a179892_R1.H2 := by
  intro h₁ h₂ n hn _ hodd
  let m := (n+3)/6
  let t := m/16
  have hm : 50 ≤ m := by omega
  have ht : 3 ≤ t := by omega
  let A := (Icc 1 t).filter fun a => Nat.Prime (6*a-1) ∧ Nat.Prime (6*a+1)
  obtain ⟨E, hE, hsum⟩ := h₂ m hm
  obtain ⟨a, ha, he⟩ := reflect_index m t (by omega) A E
    (filter_subset _ _) (h₁ t ht) hE
  obtain ⟨hai, hp⟩ := mem_filter.mp ha
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp hai
  obtain ⟨b, c, hb, hbc, heq, hq, hr⟩ :=
    hsum (m-a) (by omega) (by omega) he
  exact odd_block ha₁ (by omega) hbc hp hq hr n hodd (by omega) (by omega)

end OMA.R_oeis_a179892_R1_H2_R2
