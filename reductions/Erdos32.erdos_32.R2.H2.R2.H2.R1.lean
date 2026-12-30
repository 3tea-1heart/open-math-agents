import OMAReductions.R_Erdos32_erdos_32_R2_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos32_erdos_32_R2_H2_R2_H2_R1

open Filter Asymptotics Finset
open scoped Classical

/-- Amplify an approximate cover by translating it at most r + 1 times.
The translated shifts start late enough to preserve all earlier budgets. -/
def H1 : Prop :=
  ∀ r i : ℕ, 1 ≤ r → ∀ B E : Finset ℕ,
    E.card ≤ 2 ^ ((r - 1) * i) →
    (∀ n < 2 ^ ((r + 1) * i), n ∈ E ∨ ∃ a ∈ B, a ≤ n ∧ (n - a).Prime) →
    ∃ T : Finset ℕ, T.card ≤ (r + 1) * B.card ∧ (∀ a ∈ T, 2 ^ (r * i) ≤ a) ∧
      ∀ n : ℕ, 2 ^ (r * i + 1) ≤ n → n < 2 ^ ((r + 1) * i) →
        ∃ a ∈ T, a ≤ n ∧ (n - a).Prime

/-- Pay for an entire block by the budget increase since an overlapping smaller block. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ c : ℕ → ℕ,
    (fun i => (c i : ℝ)) =o[atTop] (fun i => (i : ℝ) ^ 2) →
    ∃ b : ℕ → ℕ, Monotone b ∧
      (fun i => (b i : ℝ)) =o[atTop] (fun i => (i : ℝ) ^ 2) ∧
      ∀ᶠ i in atTop, ∃ j < i, r * i + 1 ≤ (r + 1) * j ∧
        b j + (r + 1) * c i ≤ b i

/-- Only one global count at X = 2^((r+1)i) remains. No prefix bounds or
local distribution of the misses are needed. Even a cluster of X^((r-1)/(r+1))
misses is allowed, with any fixed r ≥ 1. -/
def H3 : Prop :=
  ∃ (r : ℕ) (c : ℕ → ℕ), 1 ≤ r ∧
    (fun i => (c i : ℝ)) =o[atTop] (fun i => (i : ℝ) ^ 2) ∧
    ∀ᶠ i in atTop, ∃ B E : Finset ℕ, B.card ≤ c i ∧ E.card ≤ 2 ^ ((r - 1) * i) ∧
      ∀ n < 2 ^ ((r + 1) * i), n ∈ E ∨ ∃ a ∈ B, a ≤ n ∧ (n - a).Prime

theorem main : H1 → H2 → H3 → OMA.R_Erdos32_erdos_32_R2_H2_R2.H2 := by
  rintro amp budget ⟨r, c, hr, hc, happ⟩
  obtain ⟨b, mono, hb, hstep⟩ := budget r hr c hc
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hstep.and happ)
  let N := 2 ^ ((r + 1) * m)
  have build (i : ℕ) : ∃ S : Finset ℕ, S.card ≤ b i ∧
      (∀ k : ℕ, (S ∩ range (2 ^ (k + 1))).card ≤ b k) ∧
      ∀ n : ℕ, N ≤ n → n < 2 ^ ((r + 1) * i) → ∃ a ∈ S, a ≤ n ∧ (n - a).Prime := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < m
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro n hn hn'
        exact False.elim ((not_lt_of_ge hn) (hn'.trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi.le))))
      obtain ⟨⟨j, hj, hover, hcost⟩, B, E, hB, hE, hcover⟩ := hm i (by omega)
      obtain ⟨T, hT, hstart, hblock⟩ := amp r i hr B E hE hcover
      obtain ⟨S, hS, hpref, hold⟩ := ih j hj
      have htotal : (S ∪ T).card ≤ b i :=
        (card_union_le _ _).trans ((Nat.add_le_add hS
          (hT.trans (Nat.mul_le_mul_left _ hB))).trans hcost)
      refine ⟨S ∪ T, htotal, ?_, ?_⟩
      · intro k
        by_cases hik : i ≤ k
        · exact (card_le_card inter_subset_left).trans (htotal.trans (mono hik))
        apply le_trans _ (hpref k)
        apply card_le_card
        intro a ha
        obtain ⟨ha, hk⟩ := mem_inter.mp ha
        refine mem_inter.mpr ⟨?_, hk⟩
        rcases mem_union.mp ha with hs | ht
        · exact hs
        have hki : k + 1 ≤ r * i := (Nat.lt_of_not_ge hik).trans_le (Nat.le_mul_of_pos_left i hr)
        exact False.elim ((mem_range.mp hk).not_ge
          ((Nat.pow_le_pow_right (by decide) hki).trans (hstart a ht)))
      · intro n hn hn'
        by_cases h : n < 2 ^ ((r + 1) * j)
        · obtain ⟨a, ha, hp⟩ := hold n hn h
          exact ⟨a, mem_union_left _ ha, hp⟩
        obtain ⟨a, ha, hp⟩ := hblock n
          ((Nat.pow_le_pow_right (by decide) hover).trans (le_of_not_gt h)) hn'
        exact ⟨a, mem_union_right _ ha, hp⟩
  refine ⟨b, N, hb, fun t => ?_⟩
  obtain ⟨S, _, hpref, hcov⟩ := build (t + 1)
  refine ⟨S, fun n hn hn' => hcov n hn (hn'.trans_le ?_), fun k _ => hpref k⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))

end OMA.R_Erdos32_erdos_32_R2_H2_R2_H2_R1
