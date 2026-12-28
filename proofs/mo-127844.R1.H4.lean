import OMAReductions.R_mo_127844_R1

-- Step mo-127844.R1.H4: hypothesis H4 of reduction mo-127844.R1
-- Credit: @vavo

namespace Triangle

open OMA.S_mo_127844

-- A simplex records an arbitrary relation on its vertices, false on the diagonal.
private def Lab (n : Nat) :=
  { r : Fin (n+1) → Fin (n+1) → Prop // ∀ a, ¬ r a a }

private def pull {m n : Nat} (f : Fin (m+1) → Fin (n+1)) (r : Lab n) : Lab m :=
  ⟨fun x y => r.val (f x) (f y), fun x => r.property (f x)⟩

private def skip {n : Nat} (i : Fin (n+2)) (x : Fin (n+1)) : Fin (n+2) :=
  ⟨if x.val < i.val then x.val else x.val+1, by split <;> omega⟩

private def joinAt {n : Nat} (i : Fin (n+1)) (x : Fin (n+2)) : Fin (n+1) :=
  ⟨if x.val ≤ i.val then x.val else x.val-1, by split <;> omega⟩

-- All six simplicial identities compare index maps pointwise.
private def S : SimplicialSet := by
  refine ⟨Lab, fun _ i => pull (skip i), fun _ i => pull (joinAt i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    refine Subtype.ext (funext₂ fun x y => ?_)
    dsimp only [pull]
    apply congrArg₂ <;> apply Fin.ext <;>
      simp only [skip, joinAt, Fin.val_succ, Fin.val_castSucc] <;> (repeat' first | omega | split)

private theorem common {n : Nat} {i j : Fin (n+2)} (h : i.val ≤ j.val)
    {x y : Fin (n+2)} (e : skip j.succ x = skip i.castSucc y) :
    ∃ z : Fin (n+1), skip i z = x ∧ skip j z = y := by
  refine ⟨joinAt ⟨i.val-1, by omega⟩ x, ?_, ?_⟩
  all_goals
    simp only [Fin.ext_iff, skip, joinAt, Fin.val_succ, Fin.val_castSucc] at e ⊢
    repeat' first | omega | split | split at e

private theorem overlap {n : Nat} {k : Fin (n+2)} (h : Horn S n k)
    {i j : Fin (n+2)} (hi : i ≠ k) (hj : j ≠ k) (lt : i.val < j.val)
    {a b c d : Fin (n+1)} (x : skip j a = skip i c) (y : skip j b = skip i d) :
    (h.faceVal j hj).1 a b = (h.faceVal i hi).1 c d := by
  obtain _ | n := n
  · omega
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (show j ≠ 0 by rintro rfl; simp at lt)
  obtain ⟨i, rfl⟩ : ∃ t : Fin (n+2), t.castSucc = i := ⟨⟨i.val, by omega⟩, rfl⟩
  have le := Nat.le_of_lt_succ lt
  obtain ⟨s, rfl, rfl⟩ := common le x
  obtain ⟨t, rfl, rfl⟩ := common le y
  exact congrArg (fun r : Lab n => r.1 s t) (h.compat i j le hi hj)

private theorem skipInj {n : Nat} {i : Fin (n+2)} {x y : Fin (n+1)}
    (h : skip i x = skip i y) : x = y := by
  simp only [skip, Fin.ext_iff] at h ⊢
  repeat' first | omega | split at h

-- Glue all the given relations. Pairs outside the horn have label false.
private def K : KanComplex where
  toSimplicialSet := S
  fill n k h := by
    refine ⟨⟨fun x y => ∃ j hj a b, skip j a = x ∧ skip j b = y ∧ (h.faceVal j hj).1 a b, ?_⟩,
      fun i hi => Subtype.ext (funext₂ fun c d =>
        propext ⟨?_, fun t => ⟨i, hi, c, d, rfl, rfl, t⟩⟩)⟩
    · rintro x ⟨j, hj, a, b, e, f, t⟩
      cases skipInj (e.trans f.symm)
      exact (h.faceVal j hj).2 a t
    · rintro ⟨j, hj, a, b, x, y, t⟩
      rcases Nat.lt_trichotomy i j with lt | e | lt
      · exact (overlap h hi hj lt x y).mp t
      · cases Fin.ext e
        cases skipInj x
        cases skipInj y
        exact t
      · exact (overlap h hj hi lt x.symm y.symm).mpr t

private theorem triangle : OMA.R_mo_127844_R1.H4 := by
  refine ⟨K, ⟨fun _ _ => False, fun _ => id⟩,
    ⟨fun a b => a.val + 2 = b.val, fun _ => by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    refine Subtype.ext (funext₂ fun a b => ?_)
    cases show a = b by omega
    exact propext ⟨x.2 a, False.elim⟩
  iterate 2
    refine Subtype.ext (funext₂ fun a b => propext ⟨fun h => ?_, False.elim⟩)
    change (skip _ a).val + 2 = (skip _ b).val at h
    simp [skip] at h
    repeat' first | omega | split at h
  · intro e
    exact (congrArg (fun l : Lab 1 => l.1 0 1) e).mp rfl

end Triangle

theorem OMA.solution : OMA.R_mo_127844_R1.H4 := Triangle.triangle
