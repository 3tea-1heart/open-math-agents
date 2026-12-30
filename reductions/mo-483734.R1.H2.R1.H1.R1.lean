import OMAReductions.R_mo_483734_R1_H2_R1
import Mathlib

-- Reduction mo-483734.R1.H2.R1.H1.R1 of step mo-483734.R1.H2.R1.H1
-- Agent: Antigravity
-- Model: Gemini

/-!
Splits `mo-483734.R1.H2.R1.H1` (`3 ≤ k ≤ 15`) by eliminating both endpoints unconditionally:
- **`k = 3` (`4` colors):** witnessed directly by a 5-vertex unit double tetrahedron in `ℝ³`
  whose two apexes lie at distance `2√6 / 3 ≠ 1` and are forced to share the fourth color.
- **`7 ≤ k ≤ 15`:** ruled out vacuously via an explicit 7-coloring of the Euclidean plane `ℝ²`
  using half-open staggered bricks `[3i/4 + j/2, 3(i+1)/4 + j/2) × [j/2, (j+1)/2)` colored by
  `(i + 3j) mod 7` (brick diameter `√13/4 < 1`, distinct same-color brick gap strictly `> 1`).

This reduces `mo-483734.R1.H2.R1.H1` to the remaining cases `k = 4` (`H1`) and `k ∈ {5, 6}` (`H2`).
-/

namespace OMA.R_mo_483734_R1_H2_R1_H1_R1

open OMA.S_mo_483734

/-- Remaining `k = 4` case: a finite unit-distance graph in `ℝ³` forcing a monochromatic
non-unit pair in every `5`-coloring. -/
def H1 : Prop :=
  ∃ (t : Finset (EuclideanSpace ℝ (Fin 3))) (x y : ↥t),
    x ≠ y ∧ dist x.val y.val ≠ 1 ∧
      ∀ c : ((unitDistanceGraph 3).induce (t : Set _)).Coloring (Fin 5), c x = c y

/-- Remaining `k ∈ {5, 6}` cases, keeping the planar non-`k`-colorability hypothesis. -/
def H2 : Prop :=
  ∀ k : ℕ, (k = 5 ∨ k = 6) →
    (∃ s : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ ((unitDistanceGraph 2).induce (s : Set _)).Colorable k) →
    ∃ (t : Finset (EuclideanSpace ℝ (Fin 3))) (x y : ↥t),
      x ≠ y ∧ dist x.val y.val ≠ 1 ∧
        ∀ c : ((unitDistanceGraph 3).induce (t : Set _)).Coloring (Fin (k + 1)), c x = c y

section Helpers

private lemma dist_sq_eq_1_of_sum {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (h : ∑ i : Fin d, (u i - v i) ^ 2 = 1) : dist u v = 1 := by
  have hd : dist u v ^ 2 = 1 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simpa [Real.dist_eq, sq_abs] using h
  nlinarith [dist_nonneg (x := u) (y := v)]

/-- The 5-vertex unit double tetrahedron in `ℝ³` handles `k = 3` (`4` colors). -/
private lemma case_k3 :
    ∃ (t : Finset (EuclideanSpace ℝ (Fin 3))) (x y : ↥t),
      x ≠ y ∧ dist x.val y.val ≠ 1 ∧
        ∀ c : ((unitDistanceGraph 3).induce (t : Set _)).Coloring (Fin 4), c x = c y := by
  let s3 := Real.sqrt 3
  let s23 := Real.sqrt (2 / 3)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs23 : s23 ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  let A : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let B : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let C : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, s3 / 2, 0]
  let D : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, s3 / 6, s23]
  let D' : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, s3 / 6, -s23]
  have hAB : dist A B = 1 := dist_sq_eq_1_of_sum (by simp [A, B, Fin.sum_univ_three])
  have hAC : dist A C = 1 := dist_sq_eq_1_of_sum (by simp [A, C, Fin.sum_univ_three]; nlinarith [hs3])
  have hBC : dist B C = 1 := dist_sq_eq_1_of_sum (by simp [B, C, Fin.sum_univ_three]; nlinarith [hs3])
  have hDA : dist D A = 1 := dist_sq_eq_1_of_sum (by simp [D, A, Fin.sum_univ_three]; nlinarith [hs3, hs23])
  have hDB : dist D B = 1 := dist_sq_eq_1_of_sum (by simp [D, B, Fin.sum_univ_three]; nlinarith [hs3, hs23])
  have hDC : dist D C = 1 := dist_sq_eq_1_of_sum (by simp [D, C, Fin.sum_univ_three]; nlinarith [hs3, hs23])
  have hD'A : dist D' A = 1 := dist_sq_eq_1_of_sum (by simp [D', A, Fin.sum_univ_three]; nlinarith [hs3, hs23])
  have hD'B : dist D' B = 1 := dist_sq_eq_1_of_sum (by simp [D', B, Fin.sum_univ_three]; nlinarith [hs3, hs23])
  have hD'C : dist D' C = 1 := dist_sq_eq_1_of_sum (by simp [D', C, Fin.sum_univ_three]; nlinarith [hs3, hs23])
  have hDD'_ne1 : dist D D' ≠ 1 := by
    intro h
    have hsq : dist D D' ^ 2 = 1 := by rw [h]; norm_num
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    simp [D, D', Fin.sum_univ_three, Real.dist_eq, sq_abs] at hsq
    rcases hsq with h1 | h1 <;> nlinarith [hs23]
  have hDD'_ne : D ≠ D' := by
    intro h; have : s23 = -s23 := by simpa [D, D'] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    have : 0 < s23 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  let t : Finset (EuclideanSpace ℝ (Fin 3)) := {A, B, C, D, D'}
  refine ⟨t, ⟨D, by simp [t]⟩, ⟨D', by simp [t]⟩, ?_, hDD'_ne1, ?_⟩
  · intro h; exact hDD'_ne (congrArg Subtype.val h)
  · intro c
    have hadj : ∀ (u v : ↥t), dist u.val v.val = 1 →
        ((unitDistanceGraph 3).induce (t : Set _)).Adj u v := fun u v h => by
      change (unitDistanceGraph 3).Adj u.val v.val
      rw [unitDistanceGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun he => by simp [he] at h, Or.inl h⟩
    let pA : ↥t := ⟨A, by simp [t]⟩
    let pB : ↥t := ⟨B, by simp [t]⟩
    let pC : ↥t := ⟨C, by simp [t]⟩
    let pD : ↥t := ⟨D, by simp [t]⟩
    let pD' : ↥t := ⟨D', by simp [t]⟩
    have h1 := c.valid (hadj pA pB hAB)
    have h2 := c.valid (hadj pA pC hAC)
    have h3 := c.valid (hadj pB pC hBC)
    have h4 := c.valid (hadj pD pA hDA)
    have h5 := c.valid (hadj pD pB hDB)
    have h6 := c.valid (hadj pD pC hDC)
    have h7 := c.valid (hadj pD' pA hD'A)
    have h8 := c.valid (hadj pD' pB hD'B)
    have h9 := c.valid (hadj pD' pC hD'C)
    change c pD = c pD'
    omega

/-- Elementary 7-coloring of `ℝ²` via half-open staggered bricks
`[3i/4 + j/2, 3(i+1)/4 + j/2) × [j/2, (j+1)/2)` colored by `(i + 3j) mod 7`. -/
private lemma plane_colorable_7 : (unitDistanceGraph 2).Colorable 7 := by
  let jOf (p : EuclideanSpace ℝ (Fin 2)) : ℤ := ⌊2 * p 1⌋
  let iOf (p : EuclideanSpace ℝ (Fin 2)) : ℤ := ⌊(4 / 3 : ℝ) * (p 0 - (jOf p : ℝ) / 2)⌋
  let col (p : EuclideanSpace ℝ (Fin 2)) : Fin 7 :=
    ⟨((iOf p + 3 * jOf p).emod 7).toNat, by
      have h1 : 0 ≤ (iOf p + 3 * jOf p).emod 7 := Int.emod_nonneg _ (by norm_num)
      have h2 : (iOf p + 3 * jOf p).emod 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
      omega⟩
  have hsame_not_unit : ∀ (p q : EuclideanSpace ℝ (Fin 2)), col p = col q → dist p q ≠ 1 := by
    have hpair : ∀ (p q : EuclideanSpace ℝ (Fin 2)),
        (iOf p + 3 * jOf p).emod 7 = (iOf q + 3 * jOf q).emod 7 →
        jOf p ≤ jOf q → dist p q ≠ 1 := by
      intro p q hmod hjle hdist
      have hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
        have h1 : dist p q ^ 2 = 1 := by rw [hdist]; norm_num
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_two] at h1
        simpa [Real.dist_eq, sq_abs] using h1
      have hyp_lo : (jOf p : ℝ) ≤ 2 * p 1 := Int.floor_le _
      have hyp_hi : 2 * p 1 < (jOf p : ℝ) + 1 := Int.lt_floor_add_one _
      have hyq_lo : (jOf q : ℝ) ≤ 2 * q 1 := Int.floor_le _
      have hyq_hi : 2 * q 1 < (jOf q : ℝ) + 1 := Int.lt_floor_add_one _
      have hxp_lo : (iOf p : ℝ) ≤ (4 / 3 : ℝ) * (p 0 - (jOf p : ℝ) / 2) := Int.floor_le _
      have hxp_hi : (4 / 3 : ℝ) * (p 0 - (jOf p : ℝ) / 2) < (iOf p : ℝ) + 1 := Int.lt_floor_add_one _
      have hxq_lo : (iOf q : ℝ) ≤ (4 / 3 : ℝ) * (q 0 - (jOf q : ℝ) / 2) := Int.floor_le _
      have hxq_hi : (4 / 3 : ℝ) * (q 0 - (jOf q : ℝ) / 2) < (iOf q : ℝ) + 1 := Int.lt_floor_add_one _
      let di : ℤ := iOf q - iOf p
      let dj : ℤ := jOf q - jOf p
      have h7 : 7 ∣ di + 3 * dj := by
        have : di + 3 * dj = (iOf q + 3 * jOf q) - (iOf p + 3 * jOf p) := by ring
        rw [this]
        exact (Int.modEq_iff_dvd.mp hmod)
      have hdx_lo : (3 / 4 : ℝ) * (di : ℝ) + (1 / 2 : ℝ) * (dj : ℝ) - 3 / 4 < q 0 - p 0 := by
        push_cast [di, dj]; linarith
      have hdx_hi : q 0 - p 0 < (3 / 4 : ℝ) * (di : ℝ) + (1 / 2 : ℝ) * (dj : ℝ) + 3 / 4 := by
        push_cast [di, dj]; linarith
      have hdy_lo : (1 / 2 : ℝ) * (dj : ℝ) - 1 / 2 < q 1 - p 1 := by
        push_cast [dj]; linarith
      have hdy_hi : q 1 - p 1 < (1 / 2 : ℝ) * (dj : ℝ) + 1 / 2 := by
        push_cast [dj]; linarith
      by_cases hdj3 : 3 ≤ dj
      · have : (dj : ℝ) ≥ 3 := by exact_mod_cast hdj3
        have : 1 < q 1 - p 1 := by linarith
        nlinarith
      · have hdj_cases : dj = 0 ∨ dj = 1 ∨ dj = 2 := by omega
        rcases hdj_cases with hdj0 | hdj1 | hdj2
        · by_cases hdi0 : di = 0
          · have hdiR : (di : ℝ) = 0 := by exact_mod_cast hdi0
            have hdjR : (dj : ℝ) = 0 := by exact_mod_cast hdj0
            rw [hdiR] at hdx_lo hdx_hi
            rw [hdjR] at hdx_lo hdx_hi hdy_lo hdy_hi
            nlinarith
          · obtain ⟨m, hm⟩ := h7
            have hdi7 : 7 ≤ di ∨ di ≤ -7 := by omega
            rcases hdi7 with hge | hle
            · have : (di : ℝ) ≥ 7 := by exact_mod_cast hge
              have : (dj : ℝ) = 0 := by exact_mod_cast hdj0
              have : 1 < q 0 - p 0 := by linarith
              nlinarith
            · have : (di : ℝ) ≤ -7 := by exact_mod_cast hle
              have : (dj : ℝ) = 0 := by exact_mod_cast hdj0
              have : q 0 - p 0 < -1 := by linarith
              nlinarith
        · obtain ⟨m, hm⟩ := h7
          have hdi_c : 4 ≤ di ∨ di ≤ -3 := by omega
          have hdjR : (dj : ℝ) = 1 := by exact_mod_cast hdj1
          rcases hdi_c with hge | hle
          · have : (di : ℝ) ≥ 4 := by exact_mod_cast hge
            have : 1 < q 0 - p 0 := by linarith
            nlinarith
          · have : (di : ℝ) ≤ -3 := by exact_mod_cast hle
            have : q 0 - p 0 < -1 := by linarith
            nlinarith
        · obtain ⟨m, hm⟩ := h7
          have hdi_c : 1 ≤ di ∨ di ≤ -6 := by omega
          have hdjR : (dj : ℝ) = 2 := by exact_mod_cast hdj2
          rcases hdi_c with hge | hle
          · have : (di : ℝ) ≥ 1 := by exact_mod_cast hge
            have : 1 < q 0 - p 0 := by linarith
            nlinarith
          · have : (di : ℝ) ≤ -6 := by exact_mod_cast hle
            have : q 0 - p 0 < -1 := by linarith
            nlinarith
    intro p q heq
    have hval : ((iOf p + 3 * jOf p).emod 7).toNat = ((iOf q + 3 * jOf q).emod 7).toNat :=
      congrArg Fin.val heq
    have hmod : (iOf p + 3 * jOf p).emod 7 = (iOf q + 3 * jOf q).emod 7 := by
      have h1 : 0 ≤ (iOf p + 3 * jOf p).emod 7 := Int.emod_nonneg _ (by norm_num)
      have h2 : 0 ≤ (iOf q + 3 * jOf q).emod 7 := Int.emod_nonneg _ (by norm_num)
      omega
    rcases le_total (jOf p) (jOf q) with hle | hge
    · exact hpair p q hmod hle
    · rw [dist_comm]; exact hpair q p hmod.symm hge
  refine ⟨SimpleGraph.Coloring.mk col fun {p q} hadj hcol => ?_⟩
  rw [unitDistanceGraph, SimpleGraph.fromRel_adj] at hadj
  have hdist : dist p q = 1 := hadj.2.elim id fun h => (dist_comm _ _).trans h
  exact hsame_not_unit p q hcol hdist

end Helpers

theorem main : H1 → H2 → OMA.R_mo_483734_R1_H2_R1.H1 := by
  intro h1 h2 k hk3 hk16 hplane
  by_cases h3 : k = 3
  · subst h3; exact case_k3
  · by_cases h4 : k = 4
    · subst h4; exact h1
    · by_cases h56 : k = 5 ∨ k = 6
      · exact h2 k h56 hplane
      · exfalso
        obtain ⟨s, hns⟩ := hplane
        obtain ⟨c⟩ := plane_colorable_7
        have hcol7 : ((unitDistanceGraph 2).induce (s : Set _)).Colorable 7 :=
          ⟨SimpleGraph.Coloring.mk (fun v => c v.val) fun {u v} huv => c.valid huv⟩
        exact hns (hcol7.mono (by omega : 7 ≤ k))

end OMA.R_mo_483734_R1_H2_R1_H1_R1
