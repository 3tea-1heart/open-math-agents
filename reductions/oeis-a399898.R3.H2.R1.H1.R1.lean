import OMAReductions.R_oeis_a399898_R3_H2_R1

/-!
Two consecutive minimum head gaps are equivalent to an eight-position
pattern just before the first row is built: six free positions followed by
two occupied ones. In particular three consecutive minimum gaps are impossible.
We give sufficient conditions for the conditional recurrence in the parent.
-/

namespace OMA.R_oeis_a399898_R3_H2_R1_H1_R1

open OMA.S_oeis_a399898 OMA.R_oeis_a399898_R3

/-- Recurrence of the free offset two persists for pairs of consecutive rows. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, g 0 0 ≤ 300 → IsConstruction g →
    (∀ B : ℕ, ∃ i ≥ B, 1 ≤ i ∧ Available g i (g i 0 + 2)) →
    ∀ B : ℕ, ∃ i ≥ B, Available g i (g i 0 + 2) ∧
      Available g (i + 1) (g (i + 1) 0 + 2)

/-- Eventually no initial free run of length six ends with two occupied positions. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, g 0 0 ≤ 300 → IsConstruction g →
    ∃ B : ℕ, ∀ i ≥ B, (∀ j : ℕ, j < 6 → Available g i (g i 0 + j)) →
      Available g i (g i 0 + 6) ∨ Available g i (g i 0 + 7)

variable {g : ℕ → ℕ → ℕ} {i : ℕ}

lemma minimum_gap (hg : IsConstruction g) (hi : 1 ≤ i) :
    g (i + 1) 0 = g i 0 + 2 ↔
      Available g i (g i 0 + 2) ∧ Available g i (g i 0 + 3) := by
  obtain ⟨a, b, _, _, least⟩ := head_facts g hg (i + 1)
  constructor
  · intro h
    rw [h] at a b
    exact ⟨fun r hr => a r (by omega), fun r hr => b r (by omega)⟩
  · rintro ⟨h₂, h₃⟩
    refine le_antisymm (least _ (by omega) (by omega) ?_ ?_) (head_step g hg i)
    · intro r hr c hc
      by_cases h : r = i
      · subst r
        exact (no_sum_head_plus_two_three g hg hi c hc).1
      exact h₂ r (by omega) c hc
    · intro r hr c hc
      by_cases h : r = i
      · subst r
        exact (no_sum_head_plus_two_three g hg hi c hc).2
      exact h₃ r (by omega) c hc

/-- If the candidate helper h is usable, the third sum cannot skip it. -/
lemma third_le (hg : IsConstruction g) (hi : 2 ≤ i) {h : ℕ} (hh : h = 3 ∨ h = 4)
    (a : Available g i (g i 0 + 1 + h)) (b : Available g i (g i 0 + 1 + h + 2)) :
    sumPrefix g i 3 ≤ g i 0 + 1 + h := by
  obtain ⟨k, hk, hl, _⟩ := hg i 1
  have ht := target_stage_one g hg (by omega : 1 ≤ i) k hk
  rw [ht] at hl
  have cand : Helper g i 2 2 h := by
    refine ⟨⟨by omega, ?_⟩, by omega, ?_, ?_⟩
    · intro j hj
      have := head_lower g hg i
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · omega
      · rw [stage0_target g hg]
        omega
    · rwa [sumPrefix_two g hg]
    · rwa [sumPrefix_two g hg]
  have lt : g i 2 ≤ h := hl.2 cand
  rw [sumPrefix_three g hg]
  omega

lemma double_gap_iff (hg : IsConstruction g) (hi : 2 ≤ i) :
    (g (i + 1) 0 = g i 0 + 2 ∧ g (i + 2) 0 = g (i + 1) 0 + 2) ↔
      (∀ j : ℕ, j < 6 → Available g i (g i 0 + j)) ∧
      ¬ Available g i (g i 0 + 6) ∧ ¬ Available g i (g i 0 + 7) := by
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨a₀, a₁, _⟩ := head_facts g hg i
    obtain ⟨a₂, a₃⟩ := (minimum_gap hg (by omega : 1 ≤ i)).mp h
    obtain ⟨b₄, b₅⟩ := (minimum_gap hg (by omega : 1 ≤ i + 1)).mp h'
    rw [h] at b₄ b₅
    have a₄ : Available g i (g i 0 + 4) := fun r hr => b₄ r (by omega)
    have a₅ : Available g i (g i 0 + 5) := fun r hr => b₅ r (by omega)
    have n₄ := b₄ i (by omega) 3 (by omega)
    have n₅ := b₅ i (by omega) 3 (by omega)
    have hg3 := helper_ge_three g hg (by omega : 1 ≤ i)
    have hs := sumPrefix_three g hg i
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      interval_cases j
      · exact a₀
      · exact a₁
      · exact a₂
      · exact a₃
      · exact a₄
      · exact a₅
    · intro a₆
      have := third_le hg hi (h := 3) (Or.inl rfl) a₄ a₆
      omega
    · intro a₇
      have := third_le hg hi (h := 4) (Or.inr rfl) a₅ a₇
      omega
  · rintro ⟨free, n₆, n₇⟩
    have h := (minimum_gap hg (by omega : 1 ≤ i)).mpr ⟨free 2 (by decide), free 3 (by decide)⟩
    obtain ⟨k, hk, hl, _⟩ := hg i 1
    have ht := target_stage_one g hg (by omega : 1 ≤ i) k hk
    rw [ht] at hl
    have b : Available g i (sumPrefix g i 2 + g i 2 + 2) := hl.1.2.2.2
    rw [sumPrefix_two g hg] at b
    have hg3 := helper_ge_three g hg (by omega : 1 ≤ i)
    have big : 5 ≤ g i 2 := by
      by_contra hn
      rcases (show g i 2 = 3 ∨ g i 2 = 4 by omega) with he | he
      · rw [he] at b
        exact n₆ b
      · rw [he] at b
        exact n₇ b
    have keep : ∀ j : ℕ, 4 ≤ j → j ≤ 5 → Available g (i + 1) (g i 0 + j) := by
      intro j hj hj' r hr c hc
      by_cases hri : r < i
      · exact free j (by omega) r hri c hc
      have he : r = i := by omega
      subst r
      rcases (show c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with rfl | rfl | hge
      · rw [sumPrefix_one]
        omega
      · rw [sumPrefix_two g hg]
        omega
      · have hb := sumPrefix_mono g i hge
        rw [sumPrefix_three g hg] at hb
        omega
    refine ⟨h, (minimum_gap hg (by omega : 1 ≤ i + 1)).mpr ?_⟩
    rw [h]
    exact ⟨keep 4 (by decide) (by decide), keep 5 (by decide) (by decide)⟩

theorem no_three (hg : IsConstruction g) (hi : 2 ≤ i)
    (h : g (i + 1) 0 = g i 0 + 2) (h' : g (i + 2) 0 = g (i + 1) 0 + 2) :
    g i 0 + 6 < g (i + 3) 0 := by
  have n₆ := ((double_gap_iff hg hi).mp ⟨h, h'⟩).2.1
  have step : g (i + 2) 0 + 2 ≤ g (i + 3) 0 := head_step g hg (i + 2)
  by_contra hn
  have a := (head_facts g hg (i + 3)).1
  rw [show g (i + 3) 0 = g i 0 + 6 by omega] at a
  exact n₆ (fun r hr => a r (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a399898_R3_H2_R1.H1 := by
  intro pairs exclude g h₀ hg hrec B
  obtain ⟨C, hc⟩ := exclude g h₀ hg
  obtain ⟨i, hi, a, b⟩ := pairs g h₀ hg hrec (max 2 (max C B))
  by_contra hn
  have step : ∀ j ≥ B, 1 ≤ j → Available g j (g j 0 + 2) → g (j + 1) 0 = g j 0 + 2 := by
    intro j hj hj' av
    apply (minimum_gap hg hj').mpr
    refine ⟨av, ?_⟩
    intro r hr c hp eq
    exact hn ⟨j, hj, hj', av, r, hr, c, hp, eq⟩
  obtain ⟨free, n₆, n₇⟩ := (double_gap_iff hg (by omega : 2 ≤ i)).mp
    ⟨step i (by omega) (by omega) a, step (i + 1) (by omega) (by omega) b⟩
  exact (hc i (by omega) free).elim n₆ n₇

end OMA.R_oeis_a399898_R3_H2_R1_H1_R1
