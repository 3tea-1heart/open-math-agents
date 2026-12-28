import OMAReductions.R_beat_gilbert_varshamov_binary_R1
import Mathlib

-- Step beat-gilbert-varshamov-binary.R1.H1: hypothesis H1 of reduction beat-gilbert-varshamov-binary.R1
-- Credit: @SultanovIlnur
-- The code sizes form a finite nonempty set of reals bounded by the number of words, so the
-- supremum A2 n d is attained (a). Any valid code has size at most A2 n d, and log base 2 is
-- monotone, so 2^(r n) ≤ |S| gives r n ≤ log2 (A2 n d) (b).

namespace OMA.P_beat_gilbert_varshamov_binary_R1_H1

open OMA.S_beat_gilbert_varshamov_binary

noncomputable instance instFintypeWord (n : ℕ) : Fintype (Word n) :=
  inferInstanceAs (Fintype (Fin n → Fin 2))

theorem sizes_bdd (n d : ℕ) : BddAbove {c : ℝ | ∃ S : Finset (Word n), (S.card : ℝ) = c ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ d} := by
  refine ⟨(Fintype.card (Word n) : ℝ), ?_⟩
  rintro c ⟨S, rfl, -⟩
  exact_mod_cast Finset.card_le_univ S

theorem sizes_finite (n d : ℕ) : Set.Finite {c : ℝ | ∃ S : Finset (Word n), (S.card : ℝ) = c ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ d} := by
  apply Set.Finite.subset (Finset.finite_toSet
    ((Finset.range (Fintype.card (Word n) + 1)).image (fun k : ℕ => (k : ℝ))))
  rintro c ⟨S, rfl, -⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S), rfl⟩

end OMA.P_beat_gilbert_varshamov_binary_R1_H1

open OMA.S_beat_gilbert_varshamov_binary in
theorem OMA.solution : OMA.R_beat_gilbert_varshamov_binary_R1.H1 := by
  constructor
  · intro n d
    have hne : ({c : ℝ | ∃ S : Finset (Word n), (S.card : ℝ) = c ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ d}).Nonempty :=
      ⟨0, ∅, by simp, by simp⟩
    obtain ⟨S, hS, hv⟩ :=
      hne.csSup_mem (OMA.P_beat_gilbert_varshamov_binary_R1_H1.sizes_finite n d)
    exact ⟨S, hv, hS⟩
  · intro n d r S hn hS h
    have hA : (S.card : ℝ) ≤ A2 n d :=
      le_csSup (OMA.P_beat_gilbert_varshamov_binary_R1_H1.sizes_bdd n d) ⟨S, rfl, hS⟩
    have hpos : (0 : ℝ) < 2 ^ (r * (n : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hle : (2 : ℝ) ^ (r * (n : ℝ)) ≤ A2 n d := h.trans hA
    have hlog : r * (n : ℝ) ≤ Real.logb 2 (A2 n d) := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle
      rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at this
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn']
    exact hlog
