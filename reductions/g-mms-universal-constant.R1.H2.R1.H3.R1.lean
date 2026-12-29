import OMAReductions.R_g_mms_universal_constant_R1_H2_R1
import Mathlib

-- Reduction g-mms-universal-constant.R1.H2.R1.H3.R1
-- Credit: @minimumnz
/-!
A finite test for each fixed population and choice of grid.
Record the bundle labels of each good in all the reference partitions.
An allocation of the resulting n^n profiles lifts without loss even for
empty profiles. Round down only AFTER aggregation so each fiber loses
at most its cardinality in grid units, independently of the number of goods.
The two tests may use different denominators. At scale 4D, a value
strictly below one quarter rounds to less than D and every larger value
rounds to at least D. The strict integer margin gives a uniform real margin.
-/
namespace OMA.R_g_mms_universal_constant_R1_H2_R1_H3_R1
open Finset OMA.S_g_mms_universal_constant

private lemma regroup {n m : ℕ} (w : Fin m → ℝ) (p : Fin m → (Fin n → Fin n))
    (a : (Fin n → Fin n) → Fin n) (i : Fin n) :
    (∑ u ∈ univ.filter (fun u => a u = i), ∑ j ∈ univ.filter (fun j => p j = u), w j) =
      bundle w (fun j => a (p j)) i := by
  rw [sum_fiberwise_eq_sum_filter]
  simp [bundle]

private lemma grid {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (D : ℕ) :
    (↑(∑ i ∈ s, ⌊4 * (D : ℝ) * x i⌋₊) : ℝ) ≤ 4 * D * ∑ i ∈ s, x i ∧
    4 * D * (∑ i ∈ s, x i) ≤ (↑(∑ i ∈ s, ⌊4 * (D : ℝ) * x i⌋₊) : ℝ) + s.card := by
  rw [Nat.cast_sum, mul_sum]
  constructor
  · exact sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (by positivity) (hx i))
  · have h := sum_le_sum (s := s) fun i _ => (Nat.lt_floor_add_one (4 * (D : ℝ) * x i)).le
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] using h

private lemma gap (D : ℕ) (hd : 0 < D) :
    (7 : ℝ) / 9 < (28 * (D : ℝ) + 1) / (36 * D) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ D : ℕ, 0 < D ∧
    ∀ W : Fin n → (Fin n → Fin n) → ℕ,
      (∀ i k : Fin n, let S := univ.filter (fun p : Fin n → Fin n => p i = k)
        (∑ p ∈ S, W i p) ≤ 4*D ∧ 4*D ≤ (∑ p ∈ S, W i p) + S.card) →
      (∀ i p, W i p < D) →
      ∃ a : (Fin n → Fin n) → Fin n, ∀ i, 28*D < 9 * ∑ p ∈ univ.filter (fun p => a p = i), W i p

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ D : ℕ, 0 < D ∧
    ∀ W : Fin n → (Fin n → Fin n) → ℕ,
      (∀ i k : Fin n, let S := univ.filter (fun p : Fin n → Fin n => p i = k)
        (∑ p ∈ S, W i p) ≤ 4*D ∧ 4*D ≤ (∑ p ∈ S, W i p) + S.card) →
      (∃ i p, D ≤ W i p) →
      ∃ a : (Fin n → Fin n) → Fin n, ∀ i, 28*D < 9 * ∑ p ∈ univ.filter (fun p => a p = i), W i p

theorem main : H1 → H2 → OMA.R_g_mms_universal_constant_R1_H2_R1.H3 := by
  intro small large n hn
  obtain ⟨A, hA, smallA⟩ := small n hn
  obtain ⟨B, hB, largeB⟩ := large n hn
  let ratio := fun D : ℕ => (28 * (D : ℝ) + 1) / (36 * D)
  refine ⟨min (ratio A) (ratio B), lt_min (gap A hA) (gap B hB), ?_⟩
  intro m w P hw _ hP _ _
  let p : Fin m → Fin n → Fin n := fun j i => P i j
  let x := fun (i : Fin n) (u : Fin n → Fin n) => ∑ j ∈ univ.filter (fun j => p j = u), w i j
  have hx (i : Fin n) (u : Fin n → Fin n) : 0 ≤ x i u := sum_nonneg fun j _ => hw i j
  let W := fun D i u => ⌊4 * ((D : ℕ) : ℝ) * x i u⌋₊
  have bounds (D : ℕ) (i k : Fin n) :
      let S := univ.filter (fun u : Fin n → Fin n => u i = k)
      (∑ u ∈ S, W D i u) ≤ 4*D ∧ 4*D ≤ (∑ u ∈ S, W D i u) + S.card := by
    let S := univ.filter (fun u : Fin n → Fin n => u i = k)
    have one : ∑ u ∈ S, x i u = 1 :=
      (regroup (w i) p (fun u => u i) k).trans (hP i k)
    have h := grid S (x i) (hx i) D
    rw [one, mul_one] at h
    dsimp only [W]
    exact_mod_cast h
  have lift (D : ℕ) (hd : 0 < D) (hr : min (ratio A) (ratio B) ≤ ratio D)
      (ha : ∃ a : (Fin n → Fin n) → Fin n, ∀ i,
        28*D < 9 * ∑ u ∈ univ.filter (fun u => a u = i), W D i u) :
      ∃ a : Fin m → Fin n, ∀ i, min (ratio A) (ratio B) ≤ bundle (w i) a i := by
    obtain ⟨a, ha⟩ := ha
    refine ⟨fun j => a (p j), fun i => hr.trans ?_⟩
    let S := univ.filter (fun u => a u = i)
    have hi : 28 * (D : ℝ) + 1 ≤ 9 * (↑(∑ u ∈ S, W D i u) : ℝ) := by
      exact_mod_cast (show 28 * D + 1 ≤ 9 * ∑ u ∈ S, W D i u from ha i)
    have h := (grid S (x i) (hx i) D).1
    change (↑(∑ u ∈ S, W D i u) : ℝ) ≤ 4 * D * ∑ u ∈ S, x i u at h
    dsimp only [ratio]
    rw [div_le_iff₀ (by positivity), ← regroup (w i) p a i]
    change 28 * (D : ℝ) + 1 ≤ (∑ u ∈ S, x i u) * (36 * (D : ℝ))
    linarith
  by_cases h : ∀ i u, x i u < 1 / 4
  · apply lift A hA (min_le_left _ _)
    apply smallA (W A) (bounds A)
    intro i u
    apply (Nat.floor_lt (mul_nonneg (by positivity) (hx i u))).2
    nlinarith [mul_lt_mul_of_pos_left (h i u) (show (0 : ℝ) < A by positivity)]
  · push Not at h
    obtain ⟨i, u, hu⟩ := h
    apply lift B hB (min_le_right _ _)
    apply largeB (W B) (bounds B)
    refine ⟨i, u, Nat.le_floor ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ B by positivity)]

end OMA.R_g_mms_universal_constant_R1_H2_R1_H3_R1
