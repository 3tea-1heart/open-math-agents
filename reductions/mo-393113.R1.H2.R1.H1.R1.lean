import OMAReductions.R_mo_393113_R1_H2_R1

/-!
The even-minus-odd sum E(m) - O(m) moves by at most one. A downward step
occurs exactly when an odd run starts at 2m+1. Split the local minima
condition into non-escape to positive infinity and a condition on which
run boundaries occur at recurrent positive levels. Both are necessary.
-/

namespace OMA.R_mo_393113_R1_H2_R1_H1_R1

open Finset OMA.S_mo_393113 OMA.R_mo_393113_R1

/-- Some fixed upper bound is attained or improved arbitrarily late. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsKolakoski s →
    let E := fun m => ∑ j ∈ range m, s (2 * j)
    let O := fun m => ∑ j ∈ range m, s (2 * j + 1)
    ∃ B : ℕ, ∀ N : ℕ, ∃ m ≥ N, E m ≤ O m + B

/-- Every recurrent positive level meets odd run starts arbitrarily late. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsKolakoski s →
    let E := fun m => ∑ j ∈ range m, s (2 * j)
    let O := fun m => ∑ j ∈ range m, s (2 * j + 1)
    ∀ d : ℕ, (∀ N : ℕ, ∃ m ≥ N, E m = O m + (d + 1)) →
      ∀ N : ℕ, ∃ m ≥ N, E m = O m + (d + 1) ∧
        ∃ r : ℕ, runStart s (2 * r + 1) = 2 * m + 1

theorem boundary_iff {s : ℕ → ℕ} (hs : IsKolakoski s) (m : ℕ) :
    (∃ r : ℕ, runStart s (2 * r + 1) = 2 * m + 1) ↔
      s (2 * m) = 1 ∧ s (2 * m + 1) = 2 := by
  constructor
  · rintro ⟨r, hr⟩
    have right := hs.2 (2 * r + 1) 0 (kolakoski_pos hs _)
    rw [hr, Nat.add_zero, if_neg (by omega)] at right
    rw [runStart_succ] at hr
    have hp := kolakoski_pos hs (2 * r)
    have left := hs.2 (2 * r) (s (2 * r) - 1) (by omega)
    rw [show runStart s (2 * r) + (s (2 * r) - 1) = 2 * m by omega,
      if_pos (by omega)] at left
    exact ⟨left, right⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨k, hlo, hhi⟩ := exists_run_containing hs (2 * m)
    rw [runStart_succ] at hhi
    have left := hs.2 k (2 * m - runStart s k) (by omega)
    rw [Nat.add_sub_of_le hlo, h₁] at left
    have even : k % 2 = 0 := by
      by_contra h
      rw [if_neg h] at left
      omega
    refine ⟨k / 2, ?_⟩
    rw [show 2 * (k / 2) = k by omega, runStart_succ]
    by_contra h
    have right := hs.2 k (2 * m + 1 - runStart s k) (by omega)
    rw [Nat.add_sub_of_le (by omega : runStart s k ≤ 2 * m + 1), h₂,
      if_pos even] at right
    omega

/-- Crossing below a level forces a visit with a downward step. -/
theorem crossing {s E O : ℕ → ℕ} (hs : IsKolakoski s)
    (he : ∀ m, E (m + 1) = E m + s (2 * m))
    (ho : ∀ m, O (m + 1) = O m + s (2 * m + 1))
    {a n d : ℕ} (ha : E a = O a + (d + 1)) (han : a ≤ n)
    (hn : E n < O n + (d + 1)) :
    ∃ m ≥ a, E m = O m + (d + 1) ∧
      ∃ r : ℕ, runStart s (2 * r + 1) = 2 * m + 1 := by
  induction n with
  | zero =>
    rw [show a = 0 by omega] at ha
    omega
  | succ k ih =>
    have hak : a ≤ k := by
      by_contra h
      rw [show a = k + 1 by omega] at ha
      omega
    by_cases h : E k < O k + (d + 1)
    · exact ih hak h
    rw [he, ho] at hn
    have hp := kolakoski_pos hs (2 * k)
    have hq := kolakoski_le_two hs (2 * k + 1)
    exact ⟨k, hak, by omega, (boundary_iff hs k).mpr ⟨by omega, by omega⟩⟩

theorem necessary : OMA.R_mo_393113_R1_H2_R1.H1 → H1 ∧ H2 := by
  intro h
  have bound : ∀ s, IsKolakoski s → s 0 ≤ 300 := by
    intro s hs
    rw [kolakoski_zero hs]
    decide
  constructor
  · intro s hs
    exact ⟨0, h s (bound s hs) hs⟩
  · intro s hs E O d hrec N
    obtain ⟨a, ha, heq⟩ := hrec N
    obtain ⟨n, hn, hle⟩ := h s (bound s hs) hs a
    change E n ≤ O n at hle
    obtain ⟨m, hm, hstep⟩ := crossing (E := E) (O := O) hs
      (fun m => sum_range_succ _ _) (fun m => sum_range_succ _ _)
      heq hn (by omega)
    exact ⟨m, le_trans ha hm, hstep⟩

theorem main : H1 → H2 → OMA.R_mo_393113_R1_H2_R1.H1 := by
  intro h₁ h₂ s _ hs
  let E := fun m => ∑ j ∈ range m, s (2 * j)
  let O := fun m => ∑ j ∈ range m, s (2 * j + 1)
  have he : ∀ m, E (m + 1) = E m + s (2 * m) := fun m => sum_range_succ _ _
  have ho : ∀ m, O (m + 1) = O m + s (2 * m + 1) := fun m => sum_range_succ _ _
  change ∀ N : ℕ, ∃ m ≥ N, E m ≤ O m
  obtain ⟨B, hb⟩ := h₁ s hs
  change ∀ N : ℕ, ∃ m ≥ N, E m ≤ O m + B at hb
  induction B with
  | zero => exact hb
  | succ d ih =>
    apply ih
    by_contra h
    obtain ⟨A, hA⟩ := not_forall.mp h
    have hrec : ∀ N : ℕ, ∃ m ≥ N, E m = O m + (d + 1) := by
      intro N
      obtain ⟨m, hm, hle⟩ := hb (max N A)
      have hgt : ¬ E m ≤ O m + d := fun h' => hA ⟨m, by omega, h'⟩
      exact ⟨m, by omega, by omega⟩
    obtain ⟨m, hm, heq, hr⟩ := h₂ s hs d hrec A
    change E m = O m + (d + 1) at heq
    obtain ⟨hl, hu⟩ := (boundary_iff hs m).mp hr
    apply hA
    refine ⟨m + 1, by omega, ?_⟩
    rw [he, ho, hl, hu]
    omega

end OMA.R_mo_393113_R1_H2_R1_H1_R1
