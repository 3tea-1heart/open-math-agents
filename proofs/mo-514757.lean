import OMAStatements.S_mo_514757
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset OMA.S_mo_514757

namespace TC

lemma slack_nn (ε d : ℝ) : 0 ≤ slackReciprocal ε d := by
  unfold slackReciprocal; split <;> positivity

lemma shrink_bd {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : 0 < shrink ε x ∧ shrink ε x ≤ 1 / 2 := by
  have hS : 0 ≤ ∑ p : Fin n × Fin n, slackReciprocal ε |x p.1 - x p.2| :=
    sum_nonneg fun p _ => slack_nn ε _
  exact ⟨by unfold shrink; positivity,
    by unfold shrink; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)⟩

lemma shrink_le {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) (h : ε < |x i - x j|) :
    shrink ε x ≤ (|x i - x j| - ε) / 2 := by
  let S := ∑ p : Fin n × Fin n, slackReciprocal ε |x p.1 - x p.2|
  have hd : 0 < |x i - x j| - ε := sub_pos.mpr h
  have hS : (|x i - x j| - ε)⁻¹ ≤ S := by
    simpa [slackReciprocal, h, S] using
      single_le_sum (s := univ) (f := fun p : Fin n × Fin n => slackReciprocal ε |x p.1 - x p.2|)
        (fun p _ => slack_nn ε _) (mem_univ (i, j))
  have hp : 1 ≤ (|x i - x j| - ε) * S := by
    simpa [mul_inv_cancel₀ hd.ne'] using mul_le_mul_of_nonneg_left hS hd.le
  have hSn : 0 ≤ S := (inv_pos.mpr hd).le.trans hS
  exact (div_le_iff₀ (by positivity : 0 < 2 * (1 + S))).mpr (by nlinarith only [hp, hd.le])

lemma comp_near {ε a b : ℝ} (hε : 0 < ε) (h : |b - a| < |(|a|) - ε|) :
    comparison ε b = comparison ε a := by
  have ht := abs_lt.mp h
  unfold comparison
  by_cases h1 : a < -ε
  · rw [abs_of_neg (by linarith : a < 0), abs_of_pos (by linarith : 0 < -a - ε)] at ht
    simp [h1, show b < -ε by linarith]
  · by_cases h2 : ε < a
    · rw [abs_of_pos (by linarith : 0 < a), abs_of_pos (by linarith : 0 < a - ε)] at ht
      simp [h1, h2, show ¬ b < -ε by linarith, show ε < b by linarith]
    · have ha : |a| ≤ ε := abs_le.mpr ⟨le_of_not_gt h1, le_of_not_gt h2⟩
      rw [abs_of_nonpos (sub_nonpos.mpr ha), neg_sub] at h
      have hb : |b| < ε := by
        linarith [show |b| ≤ |b - a| + |a| by simpa using abs_add_le (b - a) a]
      have hb' := abs_lt.mp hb
      simp [h1, h2, show ¬ b < -ε by linarith, show ¬ ε < b by linarith]

lemma cell_ok {n : ℕ} (ε : ℝ) (hε : 0 < ε) {x : Fin n → ℝ} (hx : inCube x) (i j : Fin n) :
    let d := x i - x j
    let e := interiorStart ε x i - interiorStart ε x j
    comparison ε e = comparison ε d ∧ 0 < |(|e|) - ε| := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := shrink_bd ε x
  have he : interiorStart ε x i - interiorStart ε x j = (1 - shrink ε x) * (x i - x j) := by
    unfold interiorStart; ring
  rw [he]
  have hd1 : |x i - x j| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1, (hx j).2], by linarith [(hx i).2, (hx j).1]⟩
  have keep (h : ε < |x i - x j|) : ε < (1 - shrink ε x) * |x i - x j| := by
    nlinarith only [shrink_le ε x i j h, h, mul_nonneg hlo.le (sub_nonneg.mpr hd1)]
  by_cases h1 : x i - x j < -ε
  · have h := keep (by rw [abs_of_neg (by linarith)]; linarith)
    rw [abs_of_neg (by linarith)] at h
    have he1 : (1 - shrink ε x) * (x i - x j) < -ε := by linarith
    refine ⟨by simp [comparison, h1, he1], ?_⟩
    rw [abs_of_neg (by linarith : (1 - shrink ε x) * (x i - x j) < 0)]
    exact abs_pos.mpr (by linarith)
  · by_cases h2 : ε < x i - x j
    · have h := keep (by rw [abs_of_pos (by linarith)]; exact h2)
      rw [abs_of_pos (by linarith)] at h
      refine ⟨by simp [comparison, h1, h2, show ¬ (1 - shrink ε x) * (x i - x j) < -ε by linarith, h], ?_⟩
      rw [abs_of_pos (by linarith : 0 < (1 - shrink ε x) * (x i - x j))]
      exact abs_pos.mpr (by linarith)
    · have ha : |x i - x j| ≤ ε := abs_le.mpr ⟨le_of_not_gt h1, le_of_not_gt h2⟩
      have hb : |(1 - shrink ε x) * (x i - x j)| < ε := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact (mul_le_mul_of_nonneg_left ha (by linarith)).trans_lt (by nlinarith only [hlo, hε])
      have hb' := abs_lt.mp hb
      exact ⟨by simp [comparison, h1, h2, show ¬ (1 - shrink ε x) * (x i - x j) < -ε by linarith,
          show ¬ ε < (1 - shrink ε x) * (x i - x j) by linarith], abs_pos.mpr (by linarith)⟩

lemma interior_ok {n : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (x : Fin n → ℝ) (hx : inCube x) :
    0 < shrink ε x ∧ shrink ε x < 1 ∧ sameCell ε x (interiorStart ε x) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ y : Fin n → ℝ, (∀ i, |y i - interiorStart ε x i| < r) → sameCell ε x y := by
  obtain ⟨hlo, hhi⟩ := shrink_bd ε x
  let z := interiorStart ε x
  let m (p : Fin n × Fin n) := |(|z p.1 - z p.2|) - ε|
  obtain ⟨p, _, hmin⟩ := exists_min_image univ m ⟨(⟨0, hn⟩, ⟨0, hn⟩), mem_univ _⟩
  let r := min (shrink ε x / 4) (m p / 4)
  have hr : 0 < r := lt_min (by positivity) (by have := (cell_ok ε hε hx p.1 p.2).2; positivity)
  have hball (y : Fin n → ℝ) (hy : ∀ i, |y i - z i| < r) : sameCell ε x y := by
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have hc : shrink ε x / 2 ≤ z i ∧ z i ≤ 1 - shrink ε x / 2 := by
        dsimp [z, interiorStart]
        exact ⟨by nlinarith only [hhi, (hx i).1], by nlinarith only [hhi, (hx i).2]⟩
      have := abs_lt.mp (hy i)
      have := min_le_left (shrink ε x / 4) (m p / 4)
      exact ⟨by linarith, by linarith⟩
    · have htri : |(y i - y j) - (z i - z j)| ≤ |y i - z i| + |y j - z j| := by
        rw [show (y i - y j) - (z i - z j) = (y i - z i) + -(y j - z j) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have hd : |(y i - y j) - (z i - z j)| < m (i, j) := by
        linarith [hy i, hy j, min_le_right (shrink ε x / 4) (m p / 4), hmin (i, j) (mem_univ _)]
      exact (comp_near hε hd).trans (cell_ok ε hε hx i j).1
  exact ⟨hlo, by linarith, hball z fun i => by simpa using hr, r, hr, hball⟩

lemma pos_dir {n : ℕ} (ε : ℝ) (hε : 0 < ε) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ t : ℝ, 0 < t ∧ sameCell ε (0 : Fin n → ℝ) (fun i => t * v i) := by
  let M := 1 + ∑ i, |v i|
  have hM : 0 < M := by linarith [sum_nonneg (s := univ) fun i _ => abs_nonneg (v i)]
  let t := min 1 ε / M
  have ht : 0 < t := div_pos (lt_min zero_lt_one hε) hM
  have hm (i : Fin n) : t * v i ≤ min 1 ε := calc
    t * v i ≤ t * M := mul_le_mul_of_nonneg_left (by
      have := single_le_sum (s := univ) (f := fun j => |v j|) (fun j _ => abs_nonneg _) (mem_univ i)
      rw [abs_of_pos (hv i)] at this; linarith) ht.le
    _ = min 1 ε := by dsimp [t]; field_simp [hM.ne']
  exact ⟨t, ht, fun i => ⟨mul_nonneg ht.le (hv i).le, (hm i).trans (min_le_left _ _)⟩, fun i j => by
    have h₁ := (hm i).trans (min_le_right _ _)
    have h₂ := (hm j).trans (min_le_right _ _)
    have h₃ := mul_nonneg ht.le (hv i).le
    have h₄ := mul_nonneg ht.le (hv j).le
    simp [comparison, show ¬ t * v i - t * v j < -ε by linarith,
      show ¬ ε < t * v i - t * v j by linarith, hε.le.not_gt]⟩

lemma chord_iff {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0) :
    nontrivialChord ε v ↔ uniformSigns (directionSigns v) := by
  simp only [uniformSigns, directionSigns, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨t, hnt, h⟩
    rcases lt_or_gt_of_ne hnt with ht | ht
    · exact Or.inr fun i hgt => (mul_neg_of_neg_of_pos ht hgt).not_ge (h.1 i).1
    · exact Or.inl fun i => lt_of_not_ge fun hle =>
        (mul_neg_of_pos_of_neg ht (lt_of_le_of_ne hle (hv i))).not_ge (h.1 i).1
  · rintro (hp | hn)
    · obtain ⟨t, ht, hh⟩ := pos_dir ε hε hp
      exact ⟨t, ht.ne', hh⟩
    · obtain ⟨t, ht, hh⟩ := pos_dir ε hε (v := fun i => -v i)
        fun i => neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (hn i)) (hv i))
      exact ⟨-t, (neg_lt_zero.mpr ht).ne, by simpa only [neg_mul, mul_neg] using hh⟩

lemma prob_eq (n : ℕ) (hn : 0 < n) : successProbability n = 2 / (2 : ℝ) ^ n := by
  classical
  have hs : univ.filter (fun s : Fin n → Bool => uniformSigns s) = {fun _ => true, fun _ => false} := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with ht | hf; exact Or.inl (funext ht); exact Or.inr (funext hf),
      by rintro (rfl | rfl) <;> simp [uniformSigns]⟩
  have hne : (fun _ : Fin n => true) ≠ (fun _ => false) := fun e => by simpa using congrFun e ⟨0, hn⟩
  simp [successProbability, hs, hne]

lemma attempts_eq (n : ℕ) (hn : 0 < n) : expectedAttempts n = (2 : ℝ) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : successProbability (k + 1) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [prob_eq _ (Nat.succ_pos _), pow_succ]; field_simp
  have hle : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  rw [expectedAttempts, hp, tsum_geometric_of_lt_one (by linarith) (by linarith)]
  simp

end TC

theorem OMA.solution : type_of% @OMA.S_mo_514757.main := fun n hn ε hε =>
  ⟨TC.interior_ok hn ε hε, TC.chord_iff ε hε, TC.prob_eq n hn, TC.attempts_eq n hn⟩
