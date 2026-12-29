import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Interval

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2`.

Shows that the smooth dyadic weight `b h = smoothTransition (5*z - 4) - smoothTransition (4*z - 4)`
vanishes outside `U` (where `4/5 ≤ |h| / W ≤ 5/4` and `|h| ≤ ⌊5/4 * W⌋₊`), while `A f p h`
vanishes on `U \ K` since every `h ∈ U` is nonzero and `A f p h = 0` for `h ∉ I`.
-/

open Finset Real
open scoped BigOperators Classical

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro P Q S T A M i
  dsimp only
  intro hA
  set I : Finset ℤ := Icc (-(M : ℤ)) (M : ℤ)
  set K : Finset ℤ := I.erase 0
  set W : ℝ := (5 / 4 : ℝ) ^ i
  set U : Finset ℤ :=
    (Icc (-((⌊5 / 4 * W⌋₊ : ℕ) : ℤ)) ((⌊5 / 4 * W⌋₊ : ℕ) : ℤ)).filter
      (fun h : ℤ => (h.natAbs : ℝ) / W ∈ Set.Icc (4 / 5 : ℝ) (5 / 4))
  set b : ℤ → ℂ := fun h =>
    let z : ℝ := (h.natAbs : ℝ) / W
    ((smoothTransition (5 * z - 4) - smoothTransition (5 * (z / (5 / 4)) - 4) : ℝ) : ℂ)
  have hW : (0 : ℝ) < W := by positivity
  have hb_zero : ∀ h : ℤ, h ∉ U → b h = 0 := by
    intro h hnot
    by_contra hb
    apply hnot
    set z : ℝ := (h.natAbs : ℝ) / W
    have hz_gt : (4 / 5 : ℝ) < z := by
      rcases lt_or_ge (4 / 5 : ℝ) z with hlt | hle
      · exact hlt
      · have h1 : smoothTransition (5 * z - 4) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        have h2 : smoothTransition (5 * (z / (5 / 4)) - 4) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        exfalso
        apply hb
        simp only [b, z, h1, h2, sub_self, Complex.ofReal_zero]
    have hz_lt : z < (5 / 4 : ℝ) := by
      rcases lt_or_ge z (5 / 4 : ℝ) with hlt | hge
      · exact hlt
      · have h1 : smoothTransition (5 * z - 4) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        have h2 : smoothTransition (5 * (z / (5 / 4)) - 4) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        exfalso
        apply hb
        simp only [b, z, h1, h2, sub_self, Complex.ofReal_zero]
    have hnat_le : h.natAbs ≤ ⌊5 / 4 * W⌋₊ := by
      refine Nat.le_floor ?_
      have hzW : (h.natAbs : ℝ) = z * W := by
        dsimp only [z]
        field_simp [hW.ne']
      nlinarith
    have hIcc : h ∈ Icc (-((⌊5 / 4 * W⌋₊ : ℕ) : ℤ)) ((⌊5 / 4 * W⌋₊ : ℕ) : ℤ) := by
      rw [mem_Icc]
      have habs : h = (h.natAbs : ℤ) ∨ h = -(h.natAbs : ℤ) := Int.natAbs_eq h
      have h3 : (h.natAbs : ℤ) ≤ (⌊5 / 4 * W⌋₊ : ℤ) := by exact_mod_cast hnat_le
      omega
    exact mem_filter.mpr ⟨hIcc, hz_gt.le, hz_lt.le⟩
  refine sum_congr rfl fun f hf => sum_congr rfl fun p hp => ?_
  have hK :
      (∑ h ∈ K, A f p h * b h) = ∑ h ∈ K ∪ U, A f p h * b h := by
    refine sum_subset subset_union_left fun h hKU hnotK => ?_
    have hU : h ∈ U := (mem_union.mp hKU).resolve_left hnotK
    have hz_ge : (4 / 5 : ℝ) ≤ (h.natAbs : ℝ) / W := (mem_filter.mp hU).2.1
    have hne : h ≠ 0 := by
      rintro rfl
      simp only [Int.natAbs_zero, Nat.cast_zero, zero_div] at hz_ge
      linarith
    have hnotI : h ∉ I := by
      intro hI
      exact hnotK (mem_erase.mpr ⟨hne, hI⟩)
    rw [hA f hf p hp h hnotI, zero_mul]
  have hU :
      (∑ h ∈ U, A f p h * b h) = ∑ h ∈ K ∪ U, A f p h * b h := by
    refine sum_subset subset_union_right fun h _ hnotU => ?_
    rw [hb_zero h hnotU, mul_zero]
  exact hK.trans hU.symm
