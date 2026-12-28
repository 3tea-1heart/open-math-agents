import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/33290
-- Credit: @Genbox

open SimpleGraph BigOperators

private theorem rectangleColoring {V : Type} [Fintype V] {s t : ℕ}
    (hst : s ≤ t) (e : V ≃ Fin s × Fin t) (G : SimpleGraph V)
    (hAdj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ((e x).1 = (e y).1 ∨ (e x).2 = (e y).2)) :
    G.CDSColorable := by
  classical
  -- Cyclic addition in Fin t is cancellative even in the empty case.
  let row (x : V) := Fin.castLE hst (e x).1
  let c (x : V) := row x + (e x).2
  let C : G.Coloring ℕ := Coloring.mk (fun x => (c x).val) (by
    intro x y hxy hcol
    obtain ⟨hne, h⟩ := (hAdj x y).mp hxy
    have he : row x + (e x).2 = row y + (e y).2 := Fin.ext hcol
    apply hne
    apply e.injective
    rcases h with h₁ | h₂
    · rw [show row x = row y from congrArg (Fin.castLE hst) h₁] at he
      exact Prod.ext h₁ (add_left_cancel he)
    · rw [h₂] at he
      exact Prod.ext ((Fin.castLEEmb hst).injective (add_right_cancel he)) h₂)
  refine ⟨C, fun k => ?_⟩
  have hsum : (⋃ i : Fin k, C.colorClass i.val).ncard =
      ∑ i < k, (C.colorClass i).ncard := by
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  unfold indepNumK
  refine Eq.symm (IsGreatest.csSup_eq ⟨⟨fun i => C.colorClass i.val,
    fun i => C.isIndepSet_colorClass _, hsum⟩, ?_⟩)
  rintro n ⟨f, hf, rfl⟩
  by_cases hk : k ≤ t
  · -- Inject the i-th independent set into color i without changing any row.
    rw [Nat.Iio_eq_range, ← Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k]
    refine (Set.ncard_iUnion_le_of_fintype f).trans (Finset.sum_le_sum ?_)
    intro i _
    let j := Fin.castLE hk i
    have : NeZero t := ⟨j.pos.ne'⟩
    let shift (x : V) := e.symm ((e x).1, j - row x)
    apply Set.ncard_le_ncard_of_injOn shift
    · intro x _
      change (c (shift x)).val = j.val
      simp only [c, shift, row, Equiv.apply_symm_apply]
      rw [add_comm, sub_add_cancel]
    · intro x hx y hy he
      have hrow : (e x).1 = (e y).1 := by
        simpa only [shift, Equiv.apply_symm_apply] using congrArg (fun v => (e v).1) he
      by_contra hne
      exact hf i hx hy hne ((hAdj x y).mpr ⟨hne, Or.inl hrow⟩)
  · -- All colors already occur below k.
    rw [← hsum]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro x _
    exact Set.mem_iUnion.mpr ⟨⟨(c x).val, (c x).isLt.trans (lt_of_not_ge hk)⟩, rfl⟩

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1.H1 := by
  intro μ a b hab
  let e : μ.Cell ≃ Fin a × Fin b :=
    { toFun := fun x => ⟨⟨x.val.1, ((hab x.val).mp x.property).1⟩,
        ⟨x.val.2, ((hab x.val).mp x.property).2⟩⟩
      invFun := fun x => ⟨(x.1.val, x.2.val), (hab _).mpr ⟨x.1.isLt, x.2.isLt⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x; rfl }
  have hAdj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ ((e x).1 = (e y).1 ∨ (e x).2 = (e y).2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    have h₁ : (e x).1 = (e y).1 ↔ x.val.1 = y.val.1 := Fin.ext_iff
    have h₂ : (e x).2 = (e y).2 ↔ x.val.2 = y.val.2 := Fin.ext_iff
    rw [h₁, h₂]
    grind
  by_cases h : a ≤ b
  · exact rectangleColoring h e _ hAdj
  · apply rectangleColoring (Nat.le_of_not_ge h) (e.trans (Equiv.prodComm _ _))
    intro x y
    change μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ ((e x).2 = (e y).2 ∨ (e x).1 = (e y).1)
    rw [hAdj x y, or_comm]