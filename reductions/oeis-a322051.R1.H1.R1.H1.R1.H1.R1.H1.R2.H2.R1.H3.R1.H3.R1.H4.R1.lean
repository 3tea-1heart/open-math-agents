import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383769

/-!
# Base-scale check at generation 128 and bounded pre-dyadic collision pocket

Splits the trailing horizontal collision-wedge step `H4` (`2^m < d`, `t = 8 * 2^m`) into:
1. `H1`: The finite base-scale check at `m = 4` (`t = 128`, `2*t = 256`).
2. `H2`: Uniform confinement of horizontal-pocket births one generation before any dyadic
   instant `2^n` (`n ≥ 5`) to within distance `22` of the vertical leading edge `x = 2 * 2^n`.

For every `m ≥ 5`, `d > 2^m ≥ 32` places `(16 * 2^m - d, y)` at horizontal distance at least
`33` from `2 * 2^(m+3)`. Because any birth at `2^(m+3)` must have a unique parent born at
`2^(m+3) - 1`, every knight neighbor of `(16 * 2^m - d, y)` lies strictly left of
`2 * 2^(m+3) - 22` inside the pre-dyadic wedge, where `H2` excludes births.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs mem_nbrs' mem_gen_succ knight_mem gen_mono one_nbr)

/-- Base-scale absence of births in the trailing horizontal collision wedge at generation 128. -/
def H1 : Prop :=
  ∀ d y : ℤ, 16 < d → 0 < y → 2*y < d → 2*y + d ≤ 256 → (d + y) % 2 = 0 →
    (256 - d, y) ∉ gen 128 \ gen 127

/-- Pre-dyadic births in the lower horizontal collision pocket occur within 22 columns of the leading edge. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ x y : ℤ, -1 ≤ y → 2*y ≤ x + 5 →
    x + 2*y ≤ 2 * (2:ℤ)^n + 4 → x < 2 * (2:ℤ)^n - 22 →
    (x, y) ∉ gen (2^n - 1) \ gen (2^n - 2)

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
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 m hm d y hdm hy h2yd hs hpar
  by_cases hm4 : m = 4
  · subst hm4
    rw [show (16 : ℤ) * (2:ℤ)^4 = 256 by norm_num] at hs ⊢
    rw [show (8 : ℕ) * 2^4 = 128 by norm_num]
    exact h1 d y (by norm_num at hdm; exact hdm) hy h2yd hs hpar
  have hm5 : 5 ≤ m := by omega
  have hpow : 32 ≤ (2:ℤ)^m :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm5
  let n : ℕ := m + 3
  have hn : 5 ≤ n := by omega
  have hT : 8 * 2^m = 2^n := by
    dsimp only [n]; rw [pow_succ, pow_succ, pow_succ]; ring
  have hTZ : 16 * (2:ℤ)^m = 2 * (2:ℤ)^n := by
    dsimp only [n]; rw [pow_succ, pow_succ, pow_succ]; ring
  have hpos : 2 ≤ (2:ℕ)^n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
  intro hit
  rw [hT, hTZ] at hit
  rw [hTZ] at hs
  have hstep : gen (2^n) \ gen (2^n - 1) = gen ((2^n - 2) + 2) \ gen ((2^n - 2) + 1) := by
    congr 2 <;> omega
  rw [hstep] at hit
  obtain ⟨⟨qx, qy⟩, hqn, hqborn⟩ := parent_birth hit
  have hqb : (qx, qy) ∈ gen (2^n - 1) \ gen (2^n - 2) := by
    rwa [show (2^n - 2) + 1 = 2^n - 1 by omega] at hqborn
  have hbnds : -1 ≤ qy ∧ 2*qy ≤ qx + 5 ∧ qx + 2*qy ≤ 2 * (2:ℤ)^n + 4 ∧
      qx < 2 * (2:ℤ)^n - 22 := by
    rw [mem_nbrs'] at hqn
    dsimp only at hqn
    rcases hqn with h | h | h | h | h | h | h | h <;> omega
  exact h2 n hn qx qy hbnds.1 hbnds.2.1 hbnds.2.2.1 hbnds.2.2.2 hqb

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1
