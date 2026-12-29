import OMAStatements.S_mo_176415

open OMA.S_mo_176415

theorem OMA.solution : type_of% @OMA.S_mo_176415.main := by
  intro B ⟨hL, hR⟩
  have hzL : ∀ y, B 0 y = 0 := by
    intro y
    have h1 := hL 0 0 y
    rw [Int.add_zero] at h1
    omega
  have hzR : ∀ x, B x 0 = 0 := by
    intro x
    have h1 := hR x 0 0
    rw [Int.add_zero] at h1
    omega
  refine ⟨hzL, hzR, ?_, ?_⟩
  · intro x y
    have h1 := hL (-x) x y
    rw [Int.add_left_neg, hzL y] at h1
    omega
  · intro x y
    have h1 := hR x (-y) y
    rw [Int.add_left_neg, hzR x] at h1
    omega
