import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383836

/-!
# Base-scale check at generation 126 and bounded diagonal collision pocket

Splits the trailing diagonal collision-wedge step `H4` (`x + y < 22 * 2^m - 6`, `t = 8 * 2^m - 2`) into:
1. `H1`: The finite base-scale check at `m = 4` (`t = 126`).
2. `H2`: Uniform confinement of diagonal-strip births three generations before any dyadic
   instant `2^n` (`n ≥ 5`) to `x + y ≥ 3 * 2^n - 39`.

For every `m ≥ 5`, `x + y < 22 * 2^m - 6 = 3 * 2^(m+3) - 2 * 2^m - 6 ≤ 3 * 2^(m+3) - 70`.
Since any birth at `2^(m+3) - 2` must have a unique parent born at `2^(m+3) - 3`, every
knight neighbor `(qx, qy)` satisfies `qx + qy < 3 * 2^(m+3) - 39` inside the widened strip,
where `H2` excludes births.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs mem_nbrs' mem_gen_succ knight_mem gen_mono one_nbr)

/-- Base-scale absence of births in the trailing diagonal region at generation 126. -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < y → y < x → x ≤ 2*y + 9 → 4*x - 2*y ≤ 404 → x + y < 346 →
    (x, y) ∉ gen 126 \ gen 125

/-- Three steps before a dyadic instant, diagonal-strip births lie within coordinate-sum distance 39 of 3 * 2^n. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ x y : ℤ, -1 ≤ y → y ≤ x + 2 → x ≤ 2*y + 14 →
    4*x - 2*y ≤ 3 * (2:ℤ)^n + 30 → x + y < 3 * (2:ℤ)^n - 39 →
    (x, y) ∉ gen (2^n - 3) \ gen (2^n - 4)

lemma reverse_nbr {a c : ℤ × ℤ} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma parent_birth {t : ℕ} {c : ℤ × ℤ} (hc : c ∈ gen (t + 2) \ gen (t + 1)) :
    ∃ a ∈ nbrs c, a ∈ gen (t + 1) \ gen t := by
  have hu := one_nbr hc
  obtain ⟨a, ha⟩ := card_eq_one.mp hu
  have hmem : a ∈ (nbrs c).filter (fun d => d ∈ gen (t + 1)) := by
    rw [ha]; exact mem_singleton_self a
  obtain ⟨hn, hlive⟩ := mem_filter.mp hmem
  refine ⟨a, hn, mem_sdiff.mpr ⟨hlive, ?_⟩⟩
  intro hold
  have he : ((nbrs c).filter (fun d => d ∈ gen t)) =
      ((nbrs c).filter (fun d => d ∈ gen (t + 1))) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz1, gen_mono t hz2⟩
    · rw [ha]
      exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hn, hold⟩)
  have hnot : c ∉ gen (t + 1) := (mem_sdiff.mp hc).2
  apply hnot
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨a, hold, reverse_nbr hn⟩, fun h => hnot (gen_mono t h), by rw [he]; exact hu⟩

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 m hm x y hy hxy hw1 hw2 htrail
  by_cases hm4 : m = 4
  · subst hm4
    rw [show (24 : ℤ) * (2:ℤ)^4 + 20 = 404 by norm_num] at hw2
    rw [show (22 : ℤ) * (2:ℤ)^4 - 6 = 346 by norm_num] at htrail
    rw [show (8 : ℕ) * 2^4 = 128 by norm_num]
    exact h1 x y hy hxy hw1 hw2 htrail
  have hm5 : 5 ≤ m := by omega
  have hpow : 32 ≤ (2:ℤ)^m :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm5
  let n : ℕ := m + 3
  have hn : 5 ≤ n := by omega
  have hT : 8 * 2^m = 2^n := by
    dsimp only [n]; rw [pow_succ, pow_succ, pow_succ]; ring
  have hTZ : (2:ℤ)^n = 8 * (2:ℤ)^m := by
    dsimp only [n]; rw [pow_succ, pow_succ, pow_succ]; ring
  have hpos : 4 ≤ (2:ℕ)^n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  intro hit
  rw [hT] at hit
  have hstep : gen (2^n - 2) \ gen (2^n - 3) = gen ((2^n - 4) + 2) \ gen ((2^n - 4) + 1) := by
    congr 2 <;> omega
  rw [hstep] at hit
  obtain ⟨⟨qx, qy⟩, hqn, hqborn⟩ := parent_birth hit
  have hqb : (qx, qy) ∈ gen (2^n - 3) \ gen (2^n - 4) := by
    rwa [show (2^n - 4) + 1 = 2^n - 3 by omega] at hqborn
  have hbnds : -1 ≤ qy ∧ qy ≤ qx + 2 ∧ qx ≤ 2*qy + 14 ∧
      4*qx - 2*qy ≤ 3 * (2:ℤ)^n + 30 ∧ qx + qy < 3 * (2:ℤ)^n - 39 := by
    rw [mem_nbrs'] at hqn
    dsimp only at hqn
    rcases hqn with h | h | h | h | h | h | h | h <;> omega
  exact h2 n hn qx qy hbnds.1 hbnds.2.1 hbnds.2.2.1 hbnds.2.2.2.1 hbnds.2.2.2.2 hqb

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
