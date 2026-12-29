import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Verify the explicit minimum of a quadratic on an integer interval. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p l h ⟨a, b, c, hp⟩
  dsimp only
  intro hlh
  let d := p 1 + p (-1) - 2*p 0
  let s := p 1 - p 0
  let r := (d-s-1)/d
  let j := if 0<d then min h (max l r) else if p l≤p h then l else h
  change l ≤ j ∧ j ≤ h ∧ (j = l ∨ j = h ∨ (p j < p (j-1) ∧ p j ≤ p (j+1)))
  by_cases hdPos : 0 < d
  · let q := min h (max l r)
    have hj : j = q := if_pos hdPos
    rw [hj]
    refine ⟨le_min hlh (le_max_left _ _), min_le_left _ _, ?_⟩
    by_cases hql : q = l
    · exact Or.inl hql
    by_cases hqh : q = h
    · exact Or.inr (Or.inl hqh)
    have hHigh : max l r ≤ h := by
      by_contra! hh
      exact hqh (min_eq_left hh.le)
    have hqMax : q = max l r := min_eq_right hHigh
    have hlr : l ≤ r := by
      by_contra! hr
      exact hql (hqMax.trans (max_eq_left hr.le))
    have hqr : q = r := hqMax.trans (max_eq_right hlr)
    have hd : d = 2*a := by
      dsimp [d]
      rw [hp 1, hp (-1), hp 0]
      ring
    have hs : s = a+b := by
      dsimp [s]
      rw [hp 1, hp 0]
      ring
    have hrLeft : a*(2*r-1)+b < 0 := by
      have hle := (Int.le_ediv_iff_mul_le hdPos).mp
        (show r ≤ (d-s-1)/d from le_rfl)
      rw [hd, hs] at hle
      nlinarith only [hle]
    have hrRight : 0 ≤ a*(2*r+1)+b := by
      have hlt := (Int.ediv_lt_iff_lt_mul hdPos).mp
        (show (d-s-1)/d < r+1 by
          change r < r+1
          omega)
      have hle : d-s ≤ (r+1)*d := by omega
      rw [hd, hs] at hle
      nlinarith only [hle]
    refine Or.inr (Or.inr ?_)
    rw [hqr, hp r, hp (r-1), hp (r+1)]
    exact ⟨by nlinarith only [hrLeft], by nlinarith only [hrRight]⟩
  · have hj : j = (if p l ≤ p h then l else h) := if_neg hdPos
    rw [hj]
    split
    · exact ⟨le_rfl, hlh, Or.inl rfl⟩
    · exact ⟨hlh, le_rfl, Or.inr (Or.inl rfl)⟩
