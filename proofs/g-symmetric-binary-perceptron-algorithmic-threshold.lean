import OMAStatements.S_g_symmetric_binary_perceptron_algorithmic_threshold

open OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold

private lemma spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> rfl

private lemma dot_flipAll : ∀ (g : List Int) (s : List Bool), dot g (flipAll s) = -dot g s
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot, flipAll]
  | g :: gs, s :: ss => by
    simp [dot, flipAll, spin_not, Int.mul_neg]
    rw [show List.map (fun b => !b) ss = flipAll ss from rfl, dot_flipAll gs ss]
    omega

private lemma dot_natAbs_le_l1Norm : ∀ (g : List Int) (s : List Bool), (dot g s).natAbs ≤ l1Norm g
  | [], _ => by simp [dot, l1Norm]
  | _ :: _, [] => by simp [dot, l1Norm]
  | g :: gs, s :: ss => by
    have ih := dot_natAbs_le_l1Norm gs ss
    cases s <;> simp [dot, l1Norm, spin] at ih ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G κ s hs g hg
    rw [dot_flipAll, Int.natAbs_neg]
    exact hs g hg
  · intro G κ₁ κ₂ s hle hs g hg
    exact Nat.le_trans (hs g hg) hle
  · intro G₁ G₂ κ s hs g hg
    exact hs g (List.mem_append_left G₂ hg)
  · intro G κ s hbound g hg
    exact Nat.le_trans (dot_natAbs_le_l1Norm g s) (hbound g hg)
