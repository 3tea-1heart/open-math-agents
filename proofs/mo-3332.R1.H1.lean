import OMAReductions.R_mo_3332_R1

/-!
Proof of `mo-3332.R1.H1`: the 2D Brouwer fixed point theorem on the closed unit disk, via the
covering map `exp`. Without a fixed point, `v z = z - h z` never vanishes, so it has a continuous
logarithm on the (simply connected) disk. On the unit circle `z = exp (t * I)` this logarithm
differs from `t * I + log (v z / z)` by a constant, which is impossible after a full turn.
-/

section

open Complex Metric
open scoped Real

theorem OMA.solution : OMA.R_mo_3332_R1.H1 := by
  intro h hh
  by_contra hno
  push Not at hno
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let e := orthonormalBasisOneI.repr
  let P : closedBall (0 : ℂ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => ⟨e z, by simp; exact mem_closedBall_zero_iff.1 z.2⟩
  let f z := e.symm (h (P z))
  have hv (z : closedBall (0 : ℂ) 1) : (z : ℂ) - f z ≠ 0 := fun H =>
    hno (P z) (Subtype.ext (e.toEquiv.symm_apply_eq.1 (sub_eq_zero.1 H).symm))
  have hf : Continuous f := by unfold f P; fun_prop
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun z => ⟨_, hv z⟩, by fun_prop⟩ ⟨0, by simp⟩ _ (Subtype.ext (exp_log (hv _)))
  let c (t : ℝ) : closedBall (0 : ℂ) 1 := ⟨exp (t * I), by simp⟩
  let w (t : ℝ) := 1 - f (c t) / c t
  have hc t : (c t : ℂ) ≠ 0 := exp_ne_zero _
  have hw t : w t ≠ 0 := fun H => hv (c t) <|
    sub_eq_zero.2 ((div_eq_one_iff_eq (hc t)).1 (sub_eq_zero.1 H).symm).symm
  have hs t : w t ∈ slitPlane := by
    have : (f (c t) / c t).re ≤ 1 := (re_le_norm _).trans <| by
      simp [c, f]; exact mem_closedBall_zero_iff.1 (h _).2
    rw [mem_slitPlane_iff]
    by_contra! H
    exact hw t (Complex.ext (le_antisymm H.1 (sub_nonneg.2 this)) H.2)
  have key t : exp (L (c t) - t * I - log (w t)) = 1 := by
    have : exp (L (c t)) = c t - f (c t) := congrArg Subtype.val (congrFun hL (c t))
    rw [exp_sub, exp_sub, exp_log (hw t), this, show exp (t * I) = c t from rfl, sub_div,
      div_self (hc t)]
    exact div_self (hw t)
  have hcc : Continuous c := by unfold c; fun_prop
  have hwc : Continuous w := by unfold w; fun_prop (disch := assumption)
  have := isCoveringMap_exp.const_of_comp (g := fun t : ℝ => L (c t) - t * I - log (w t))
    (.sub (by fun_prop) (hwc.clog hs)) (fun a b => Subtype.ext (by simp [key])) (2 * π) 0
  have h2 : c (2 * π) = c 0 := Subtype.ext (by simp [c])
  simp [w, h2] at this

end
