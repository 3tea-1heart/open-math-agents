import OMAStatements.S_mo_261135

-- Cocycle and functional equation: compare factors pair by pair after reindexing; the maximal parabolic formula is a direct induction on p.
open OMA.S_mo_261135

theorem OMA.solution : type_of% @OMA.S_mo_261135.main := by
  have nz (w : ℂ) (h : 1 < w.re) : completedRiemannZeta w ≠ 0 := fun i =>
    riemannZeta_ne_zero_of_one_lt_re h
      (by simp [riemannZeta_def_of_ne_zero (Complex.ne_zero_of_one_lt_re h), i])
  have fe {a b c d} (h : completedRiemannZeta a ≠ 0 ∧ completedRiemannZeta b ≠ 0) (i : c = 1 - b)
      (j : d = 1 - a) : completedRiemannZeta a / completedRiemannZeta b *
        (completedRiemannZeta c / completedRiemannZeta d) = 1 := by
    rw [i, j, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub]
    grind
  refine ⟨fun n v w s H => ?_, fun n s H => ?_, (and_iff_left_of_imp fun T => ?_).2 fun p q h z H => ?_⟩
  · simp_rw [glnC, invSet, Finset.prod_filter]
    refine .trans ?_ (congrArg (_ * ·) ((v.prodCongr v).prod_comp _))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have := H a
    have := H (a.2, a.1)
    have := v.injective.eq_iff (a := a.1) (b := a.2)
    simp [invSet] at *
    grind
  · simp_rw [glnC, invSet, Finset.prod_filter]
    rw [← Equiv.prod_comp ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a _ => ?_
    simp
    split_ifs with h
    · exact fe (H _ _ (by simpa)) (by ring) (by ring)
    · simp
  · refine ⟨fun n _ z H => ?_, fun n _ z h i => fe ⟨h, i⟩ (by ring) (by ring), fun p q h _ =>
      ⟨by simp [Nat.cast_pred h], fun j _ => ⟨by lia, nz _ (by simp [Nat.cast_pred h]; lia)⟩,
        fun j => ⟨by lia, nz _ (by norm_cast; lia)⟩, fun k _ => ?_⟩, fun p q h z _ j => ?_⟩
    · rw [T _ 1 (by lia) z fun k _ => H k (by lia)]
      simp [Nat.sub_sub]
    · have := @Nat.cast_sub ℂ _ p k
      have := @Nat.cast_sub ℂ _ p (k + 1)
      grind
    · have := Nat.cast_nonneg (α := ℝ) j
      have := Nat.cast_nonneg (α := ℝ) p
      constructor <;> apply nz <;> simp [Nat.cast_pred h] <;> linarith
  · rw [maxParC, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    induction p, h using Nat.le_induction with
    | base => simp; ring_nf
    | succ p h i =>
      rw [Fin.prod_univ_castSucc]
      simp [-Finset.prod_div_distrib]
      rw [i fun k l => by convert H (k + 1) (by lia) using 2; push_cast; ring]
      have := H (j + 1) (by lia)
      simp [Nat.cast_pred h] at this ⊢
      ring_nf at this ⊢
      field_simp
