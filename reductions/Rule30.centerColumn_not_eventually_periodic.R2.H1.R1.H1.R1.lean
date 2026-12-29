import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1

/-!
Split H1 by w 50 = true vs w 50 = false.
-/

namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (w : ℕ → Bool) (X : ℕ → ℕ → Bool) (p : ℕ), w 50 = true → 0 < p →
    (∀ t, w (t + p) = w t) →
    (∃ t, w t = true ∧ w (t + 1) = true) →
    (∃ K, ∀ j, K ≤ j → X 0 j = false) →
    (∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t)) →
    (∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) →
    (∀ t, w t = true → X t 0 ≠ w (t + 1)) →
    ∃ T, ∀ u, T ≤ u → w u = false → X (u + p) 0 = X u 0

def H2 : Prop :=
  ∀ (w : ℕ → Bool) (X : ℕ → ℕ → Bool) (p : ℕ), w 50 = false → 0 < p →
    (∀ t, w (t + p) = w t) →
    (∃ t, w t = true ∧ w (t + 1) = true) →
    (∃ K, ∀ j, K ≤ j → X 0 j = false) →
    (∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t)) →
    (∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) →
    (∀ t, w t = true → X t 0 ≠ w (t + 1)) →
    ∃ T, ∀ u, T ≤ u → w u = false → X (u + p) 0 = X u 0

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1.H1 := by
  intro h1 h2 w X p
  by_cases h : w 50 = true
  · exact h1 w X p h
  · exact h2 w X p (Bool.eq_false_iff.mpr h)

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1
