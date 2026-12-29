import OMAReductions.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2
import Mathlib

open OMA.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic (grundy)

theorem OMA.solution : OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2.H1 := by
  intro B K M hK hKM hB hdet
  have key : ∀ t₁ t₂ : ℕ, t₁ < t₂ →
      (∀ d : ℕ, 0 < d → d ≤ K → grundy (M + t₁ - d) = grundy (M + t₂ - d)) →
      ∃ N₀ p : ℕ, 0 < N₀ ∧ 0 < p ∧
        ∀ n : ℕ, N₀ ≤ n → n < 2 * N₀ + 2 * p → grundy (n + p) = grundy n := by
    intro t₁ t₂ hlt hwin
    have P : ∀ j : ℕ, ∀ d : ℕ, 0 < d → d ≤ K →
        grundy (M + t₁ + j - d) = grundy (M + t₂ + j - d) := by
      intro j
      induction j with
      | zero => simpa using hwin
      | succ j ih =>
        intro d hd hdK
        rcases Nat.eq_or_lt_of_le hd with h1 | h1
        · subst h1
          rw [show M + t₁ + (j + 1) - 1 = M + t₁ + j by omega,
            show M + t₂ + (j + 1) - 1 = M + t₂ + j by omega]
          exact hdet _ _ (by omega) (by omega) (fun d' hd' => ih d' hd'.1 hd'.2)
        · rw [show M + t₁ + (j + 1) - d = M + t₁ + j - (d - 1) by omega,
            show M + t₂ + (j + 1) - d = M + t₂ + j - (d - 1) by omega]
          exact ih (d - 1) (by omega) (by omega)
    refine ⟨M + t₁, t₂ - t₁, by omega, by omega, fun n hn _ => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := hdet (M + t₁ + j) (M + t₂ + j) (by omega) (by omega)
      (fun d hd => P j d hd.1 hd.2)
    rw [show M + t₁ + j + (t₂ - t₁) = M + t₂ + j by omega]
    exact h.symm
  obtain ⟨t₁, t₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : ℕ => (fun d : Fin K => (⟨grundy (M + t - (d.val + 1)), hB _⟩ : Fin B)))
  have hwin : ∀ d : ℕ, 0 < d → d ≤ K → grundy (M + t₁ - d) = grundy (M + t₂ - d) := by
    intro d hd hdK
    have h' := congrArg Fin.val (congrFun heq ⟨d - 1, by omega⟩)
    simp only at h'
    rwa [show d - 1 + 1 = d by omega] at h'
  rcases lt_or_gt_of_ne hne with h | h
  · exact key t₁ t₂ h hwin
  · exact key t₂ t₁ h (fun d hd hdK => (hwin d hd hdK).symm)
