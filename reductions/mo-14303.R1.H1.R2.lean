import OMAReductions.R_mo_14303_R1
import Mathlib

namespace OMA.R_mo_14303_R1_H1_R2
open Set

private theorem phase_neg (d u : ℝ) :
  let P (d u : ℝ) := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  P d (-u) = -P d u ∧ W d (-u) = W d u := by
  dsimp only
  let n : ℤ := ⌊u⌋
  have hfloor : ⌊u⌋ = n := rfl
  have hlo : (n : ℝ) ≤ u := Int.floor_le u
  have hhi : u < (n : ℝ) + 1 := Int.lt_floor_add_one u
  have hnegone : (-1 : ℝ) ^ (-1 : ℤ) = -1 := by norm_num
  have hs : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
    calc
      _ = ((-1 : ℝ) ^ (-1 : ℤ)) ^ n := by rw [← zpow_mul, neg_one_mul]
      _ = _ := by rw [hnegone]
  by_cases hu : u = (n : ℝ)
  · have hf : ⌊-u⌋ = -n := by rw [hu, ← Int.cast_neg, Int.floor_intCast]
    rw [hfloor, hf, hs, hu]
    push_cast
    constructor <;> ring
  · have hlt : (n : ℝ) < u := lt_of_le_of_ne hlo (Ne.symm hu)
    have hf : ⌊-u⌋ = -n - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith only [hlt, hhi]
    have hs' : (-1 : ℝ) ^ (-n - 1) = -((-1 : ℝ) ^ n) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hs, hnegone]
      ring
    rw [hfloor, hf, hs']
    push_cast
    constructor <;> ring

/-- A forward accelerating orbit on the section P = -1/2 at time zero. -/
def H1 : Prop :=
  let P (d u : ℝ) := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  ∃ d θ : ℕ → ℝ,
    (∀ n, 0 < d n ∧ d n < 1) ∧
    P (d 0) (θ 0) = -(1 / 2) ∧
    (∀ n, P (d n) (θ n + 1 / d n) = 1 + P (d (n + 1)) (θ (n + 1))) ∧
    (∀ n, W (d n) (θ n + 1 / d n) = W (d (n + 1)) (θ (n + 1))) ∧
    ¬ BddAbove (range fun n => 1 / d n)

/-- Uniform comparison between reciprocal scale and entry velocity. -/
def H2 : Prop :=
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  ∀ d u : ℝ, 0 < d → d < 1 → 1 / d ≤ |W d u| + 1 / 2

theorem main : H1 → H2 → OMA.R_mo_14303_R1.H1 := by
  rintro ⟨d, θ, bounds, join, pos, vel, large⟩ compareW
  let P (d u : ℝ) := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  have reflPhase : ∀ a u, P a (-u) = -P a u ∧ W a (-u) = W a u := phase_neg
  let D : ℤ → ℝ := fun z => match z with
    | .ofNat k => d k
    | .negSucc k => d k
  let T : ℤ → ℝ := fun z => match z with
    | .ofNat k => θ k
    | .negSucc k => -(θ k + 1 / d k)
  have gluing (z : ℤ) :
      P (D z) (T z + 1 / D z) = 1 + P (D (z + 1)) (T (z + 1)) ∧
      W (D z) (T z + 1 / D z) = W (D (z + 1)) (T (z + 1)) := by
    cases z with
    | ofNat k =>
      rw [show Int.ofNat k + 1 = Int.ofNat (k + 1) by change (k : ℤ) + 1 = ↑(k + 1 : ℕ); omega]
      exact ⟨pos k, vel k⟩
    | negSucc k =>
      have e : T (Int.negSucc k) + 1 / D (Int.negSucc k) = -θ k := by
        change -(θ k + 1 / d k) + 1 / d k = -θ k
        ring
      rw [e, show D (Int.negSucc k) = d k from rfl, (reflPhase _ _).1, (reflPhase _ _).2]
      cases k with
      | zero =>
        rw [show Int.negSucc 0 + 1 = Int.ofNat 0 by rfl]
        change -P (d 0) (θ 0) = 1 + P (d 0) (θ 0) ∧ W (d 0) (θ 0) = W (d 0) (θ 0)
        change P (d 0) (θ 0) = -(1 / 2) at join
        exact ⟨by linarith only [join], rfl⟩
      | succ i =>
        rw [show Int.negSucc (i + 1) + 1 = Int.negSucc i by omega]
        change -P (d (i + 1)) (θ (i + 1)) = 1 + P (d i) (-(θ i + 1 / d i)) ∧
          W (d (i + 1)) (θ (i + 1)) = W (d i) (-(θ i + 1 / d i))
        rw [(reflPhase _ _).1, (reflPhase _ _).2]
        have hp : P (d i) (θ i + 1 / d i) = 1 + P (d (i+1)) (θ (i+1)) := pos i
        exact ⟨by linarith only [hp], (vel i).symm⟩
  refine ⟨D, T, ?_, fun z => (gluing z).1, fun z => (gluing z).2, ?_⟩
  · intro z
    cases z with
    | ofNat k => exact bounds k
    | negSucc k => exact bounds k
  · rintro ⟨M, hM⟩
    apply large
    refine ⟨M + 1 / 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h : |W (d k) (θ k)| ≤ M := hM ⟨Int.ofNat k, rfl⟩
    exact (compareW (d k) (θ k) (bounds k).1 (bounds k).2).trans (add_le_add h (le_refl _))

end OMA.R_mo_14303_R1_H1_R2
