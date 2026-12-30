import OMAReductions.R_monotone_influence_vs_sensitivity_R1

-- Step monotone-influence-vs-sensitivity.R1.H1: hypothesis H1 of reduction monotone-influence-vs-sensitivity.R1
-- Credit: @fak3plastic
-- H1 := ∀ (n : ℕ) (f : Cube n → Bool), Monotone f →     (∑ x : Cube n, (sens f x : ℝ)) =       ∑ i : Fin n, ∑ x : Cube n,         (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)

open OMA.S_monotone_influence_vs_sensitivity

namespace OMAProofMonotone

private def flipCoord {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  fun j => if j = i then !(x j) else x j

private lemma flipCoord_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (flipCoord i) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipCoord]
  · simp [flipCoord, hj]

private lemma sum_flipCoord {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    (∑ x : Cube n, g (flipCoord i x)) = ∑ x : Cube n, g x := by
  let e : Cube n ≃ Cube n :=
    { toFun := flipCoord i
      invFun := flipCoord i
      left_inv := flipCoord_involutive i
      right_inv := flipCoord_involutive i }
  exact Equiv.sum_comp e g

private lemma pair_identity {n : ℕ} {f : Cube n → Bool} (hf : Monotone f)
    (i : Fin n) (x : Cube n) :
    (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1) +
      (if f (flipCoord i x) then (1 : ℝ) else -1) *
        (if flipCoord i x i then (1 : ℝ) else -1) =
      2 * (if f (flipCoord i x) ≠ f x then (1 : ℝ) else 0) := by
  have hflip : flipCoord i x i = !(x i) := by simp [flipCoord]
  by_cases hxi : x i = false
  · have hle : x ≤ flipCoord i x := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [flipCoord, hxi]
      · simp [flipCoord, hj]
    have hm : f x ≤ f (flipCoord i x) := hf hle
    cases hfx : f x <;> cases hfy : f (flipCoord i x)
    all_goals simp_all [hflip, hxi]
    all_goals try exact absurd hm (by decide)
    all_goals norm_num
  · have hxi' : x i = true := by cases h : x i <;> simp_all
    have hle : flipCoord i x ≤ x := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [flipCoord, hxi']
      · simp [flipCoord, hj]
    have hm : f (flipCoord i x) ≤ f x := hf hle
    cases hfx : f x <;> cases hfy : f (flipCoord i x)
    all_goals simp_all [hflip, hxi']
    all_goals try exact absurd hm (by decide)
    all_goals norm_num

private lemma sens_eq_sum {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    (sens f x : ℝ) =
      ∑ i : Fin n, (if f (flipCoord i x) ≠ f x then (1 : ℝ) else 0) := by
  unfold sens
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

end OMAProofMonotone

open OMAProofMonotone

theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1.H1 := by
  intro n f hf
  calc
    (∑ x : Cube n, (sens f x : ℝ)) =
        ∑ x : Cube n, ∑ i : Fin n,
          (if f (flipCoord i x) ≠ f x then (1 : ℝ) else 0) := by
          simp_rw [sens_eq_sum]
    _ = ∑ i : Fin n, ∑ x : Cube n,
          (if f (flipCoord i x) ≠ f x then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ x : Cube n,
          (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          let g : Cube n → ℝ := fun x =>
            (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)
          let ind : Cube n → ℝ := fun x =>
            if f (flipCoord i x) ≠ f x then (1 : ℝ) else 0
          have hsum : (∑ x : Cube n, g x) + (∑ x : Cube n, g x) =
              2 * ∑ x : Cube n, ind x := by
            calc
              (∑ x : Cube n, g x) + (∑ x : Cube n, g x) =
                  (∑ x : Cube n, g x) + (∑ x : Cube n, g (flipCoord i x)) := by
                    rw [sum_flipCoord]
              _ = ∑ x : Cube n, (g x + g (flipCoord i x)) := by
                    rw [Finset.sum_add_distrib]
              _ = ∑ x : Cube n, 2 * ind x := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    simpa [g, ind, add_comm] using pair_identity hf i x
              _ = 2 * ∑ x : Cube n, ind x := by
                    rw [Finset.mul_sum]
          have hgi : (∑ x : Cube n, g x) = ∑ x : Cube n, ind x := by
            linarith
          exact hgi.symm
