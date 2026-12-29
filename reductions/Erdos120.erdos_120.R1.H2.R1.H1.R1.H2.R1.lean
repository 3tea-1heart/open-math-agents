import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Reduction Erdos120.erdos_120.R1.H2.R1.H1.R1.H2.R1

namespace OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory
lemma floor_band {m n : ℕ} {z : ℝ} (h : (m : ℝ) ≤ |z|) (h' : |z| ≤ n) :
    (m : ℝ) ≤ |(⌊z⌋ : ℝ)| ∧ |(⌊z⌋ : ℝ)| ≤ n := by
  have down {r : ℤ} (hr : (r : ℝ) ≤ z) : (r : ℝ) ≤ ⌊z⌋ := by
    exact_mod_cast Int.le_floor.mpr hr
  constructor
  · rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz] at h
      have h₁ := down (r := (m : ℤ)) (by simpa using h)
      push_cast at h₁
      exact h₁.trans (le_abs_self _)
    · rw [abs_of_nonpos hz] at h
      exact le_trans (by linarith [Int.floor_le z] : (m : ℝ) ≤ -(⌊z⌋ : ℝ)) (neg_le_abs _)
  · obtain ⟨hl, hu⟩ := abs_le.mp h'
    have h₁ := down (r := -(n : ℤ)) (by simpa using hl)
    push_cast at h₁
    exact abs_le.mpr ⟨h₁, (Int.floor_le z).trans hu⟩


/-- Simultaneous removal of exceptional pairs. At every grid point the
M squared affine changes have distinct images. Count bad lists of length L. -/
def H1 : Prop :=
  ∀ (B M L : ℕ) (E : Finset (ℤ × ℤ)), 0 < M →
    (2 * B * M + 1) * (M + 1) * E.card ^ L < (M * M) ^ L →
    ∃ (a : Fin L → ℝ) (b : Fin L → ℤ), (∀ l, 1 ≤ a l ∧ a l ≤ 2) ∧
      ∀ j x : ℤ, (M : ℝ) ≤ |(j : ℝ)| → |(j : ℝ)| ≤ B * (M : ℝ) →
        0 ≤ (x : ℝ) → (x : ℝ) ≤ M →
        ∃ l : Fin L, (M : ℝ) ≤ |(⌊a l * j⌋ : ℝ)| ∧
          |(⌊a l * j⌋ : ℝ)| ≤ 2 * B * (M : ℝ) ∧
          0 ≤ ((⌊a l * x⌋ + b l : ℤ) : ℝ) ∧
          ((⌊a l * x⌋ + b l : ℤ) : ℝ) ≤ 3 * M ∧
          (⌊a l * j⌋, ⌊a l * x⌋ + b l) ∉ E

/-- Pull back the selected cells and absorb both grid roundings. -/
def H2 : Prop :=
  ∀ (v : ℕ → ℝ) (B M L N : ℕ) (S : Finset ℤ) (a : Fin L → ℝ) (b : Fin L → ℤ),
    (∀ i, |v i - v 0| ≤ v 0) → 0 < M → (∀ l, 1 ≤ a l ∧ a l ≤ 2) →
    (∀ j x : ℤ, (M : ℝ) ≤ |(j : ℝ)| → |(j : ℝ)| ≤ B * (M : ℝ) →
      0 ≤ (x : ℝ) → (x : ℝ) ≤ M →
      ∃ (l : Fin L) (i : ℕ), i < N ∧
        ⌊a l * x⌋ + b l + ⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋ ∈ S) →
    ∃ U : Set ℝ, IsOpen U ∧
      volume U ≤ ENNReal.ofReal ((L : ℝ) * S.card * (2 * ((4 + 3 * v 0) / M))) ∧
      ∀ t y : ℝ, 1 ≤ |t| → |t| ≤ B → y ∈ Set.Icc (0 : ℝ) 1 →
        ∃ i : ℕ, i < N ∧ y + t * (v i - v 0) ∈ U

/-- Open step. Only an average over a finite rectangle is needed. There is no
uniform requirement on any row or column. For example, O(M^(3/2)) arbitrary
missed pairs are allowed with L = 5 for sufficiently large M at fixed B.
The list length can also vary with M. The cost counts cells with multiplicity. -/
def H3 : Prop :=
  ∀ v : ℕ → ℝ, (∀ n, 0 < v n) → (∀ n, 2 * v (n + 1) ≤ v n) →
    ∀ (B : ℕ) (δ : ℝ), 0 < B → 0 < δ →
    ∃ (M L N : ℕ) (S : Finset ℤ) (E : Finset (ℤ × ℤ)), 0 < M ∧
      (L : ℝ) * S.card ≤ δ * M ∧
      (2 * B * M + 1) * (M + 1) * E.card ^ L < (M * M) ^ L ∧
      ∀ j x : ℤ, (M : ℝ) ≤ |(j : ℝ)| → |(j : ℝ)| ≤ 2 * B * (M : ℝ) →
        0 ≤ (x : ℝ) → (x : ℝ) ≤ 3 * M → (j, x) ∉ E →
        ∃ i : ℕ, i < N ∧ x + ⌊(j : ℝ) * (v i - v 0)⌋ ∈ S

theorem main : H1 → H2 → H3 → OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1.H2 := by
  intro select lift grid u hp hd k
  let d : ℝ := k + 1
  have hd0 : 0 < d := by unfold d; positivity
  let v : ℕ → ℝ := fun i => u i / d
  have vp (i : ℕ) : 0 < v i := div_pos (hp i) hd0
  have vd (i : ℕ) : 2 * v (i + 1) ≤ v i := by
    unfold v
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hd i) hd0.le
  have vb (i : ℕ) : |v i - v 0| ≤ v 0 := by
    have h : v i ≤ v 0 := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => linarith [vd i, vp (i + 1)]
    exact abs_le.mpr ⟨by linarith [vp i], by linarith [vp 0]⟩
  let B := (k + 1) ^ 2
  let ε : ℝ := (1 / 2 : ℝ) ^ (k + 2)
  let R := 4 + 3 * v 0
  have hR : 0 < R := by unfold R; have := vp 0; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨M, L, N, S, E, hm, cost, count, hit⟩ :=
    grid v vp vd B (ε / (2 * R)) (by unfold B; positivity) (by positivity)
  obtain ⟨a, b, ha, avoid⟩ := select B M L E hm count
  obtain ⟨U, ho, hv, hu⟩ := lift v B M L N S a b vb hm ha (by
    intro j x hj hj' hx hx'
    obtain ⟨l, h1, h2, h3, h4, h5⟩ := avoid j x hj hj' hx hx'
    obtain ⟨i, hi, hi'⟩ := hit _ _ h1 h2 h3 h4 h5
    exact ⟨l, i, hi, hi'⟩)
  refine ⟨U, ho, hv.trans ?_, N, ?_⟩
  · have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
    calc
      _ ≤ ENNReal.ofReal (ε / (2 * R) * M * (2 * (R / M))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right cost (by change 0 ≤ 2 * (R / M); positivity))
      _ = ENNReal.ofReal ε := by congr 1; field_simp
      _ = _ := by
        unfold ε
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num [ENNReal.ofReal_div_of_pos]
  · intro c y hc hc' hy
    have ht : |d * c| = d * |c| := by rw [abs_mul, abs_of_pos hd0]
    have hB : (B : ℝ) = d * d := by simp [B, d, pow_two]
    obtain ⟨i, hi, hi'⟩ := hu (d * c) y (by rw [ht]; exact hc)
      (by rw [ht, hB]; exact mul_le_mul_of_nonneg_left hc' hd0.le) hy
    refine ⟨i, hi, ?_⟩
    rw [show y + c * (u i - u 0) = y + d * c * (v i - v 0) by
      unfold v
      field_simp]
    exact hi'

end OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1
