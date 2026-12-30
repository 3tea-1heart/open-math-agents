import OMAStatements.S_mo_487031

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_487031.main := by
  intro Y _ K ν H δ C d c m g f l t h y
  obtain ⟨r, p, rfl⟩ := exists_pos_add_of_lt' h
  refine le_of_tendsto' (l _ (d.trans h) y).abs fun s => ?_
  have i s := (g r p s y).1
  have := (m r p y).1
  have := norm_integral_le_of_norm_le_const (μ := ν r y) (f := fun z => OMA.S_mo_487031.diff (K δ · z) s) (.of_forall (f s))
  simp only [OMA.S_mo_487031.diff, g r p _ y] at this ⊢
  rw [integral_div, integral_sub (by exact (i s).add (i _)) ((i 0).const_mul 2), integral_add (i s) (i _), integral_const_mul] at this
  exact this.trans (mul_le_of_le_one_right c (m r p y).2)
