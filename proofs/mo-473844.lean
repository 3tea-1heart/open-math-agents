import OMAStatements.S_mo_473844

open OMA.S_mo_473844 Mark
open scoped commutatorElement

private def route (i : ℕ) : List Mark := [cPos i, bPos i, cNeg i, bNeg i]

private theorem adjacent (p q : List Mark) (x y : Mark)
    (h : (p ++ x :: y :: q).Nodup) :
    (p ++ x :: y :: q).formPerm x = y := by
  have hlen : p.length + 1 < (p ++ x :: y :: q).length := by simp
  simpa [List.getElem_append_right, Nat.add_sub_cancel_left] using
    List.formPerm_apply_lt_getElem _ h p.length hlen

private theorem old_nd (n : ℕ) : (oldBoundary n).Nodup := by
  induction n with
  | zero => simp [oldBoundary]
  | succ n ih =>
    have he : oldBoundary (n + 1) = oldBoundary n ++ feet n := by
      simp [oldBoundary, List.range_succ]
    rw [he, List.nodup_append']
    refine ⟨ih, by simp [feet], ?_⟩
    simp [List.disjoint_left, oldBoundary, feet]
    grind

private theorem split_range (n i : ℕ) (hi : i < n) :
    ∃ q, List.range n = List.range i ++ i :: q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ]
    by_cases hn : i < n
    · obtain ⟨q, hq⟩ := ih hn
      exact ⟨q ++ [n], by rw [hq, List.append_assoc]; rfl⟩
    · obtain rfl : i = n := by omega
      exact ⟨[], rfl⟩

private theorem edges (n i : ℕ) (hi : i < n) :
    step n (cPos i) = bPos i ∧ step n (bPos i) = cNeg i ∧
    step n (cNeg i) = bNeg i ∧
    step n (bNeg i) = (if i + 1 < n then cPos (i + 1) else base) := by
  obtain ⟨q, hq⟩ := split_range n i hi
  let p := oldBoundary i
  have he : oldBoundary n = p ++ cPos i :: bNeg i :: cNeg i :: bPos i :: q.flatMap feet := by
    simp [oldBoundary, hq, p, feet]
  have hnd := old_nd n
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (oldBoundary n).formPerm (cNeg i) = bPos i
    have eq : oldBoundary n = (p ++ [cPos i, bNeg i]) ++ cNeg i :: bPos i :: q.flatMap feet := by
      simpa [List.append_assoc] using he
    rw [eq] at hnd ⊢
    exact adjacent _ _ _ _ hnd
  · change (oldBoundary n).formPerm (bNeg i) = cNeg i
    have eq : oldBoundary n = (p ++ [cPos i]) ++ bNeg i :: cNeg i :: bPos i :: q.flatMap feet := by
      simpa [List.append_assoc] using he
    rw [eq] at hnd ⊢
    exact adjacent _ _ _ _ hnd
  · change (oldBoundary n).formPerm (cPos i) = bNeg i
    rw [he] at hnd ⊢
    exact adjacent _ _ _ _ hnd
  · unfold step
    change (oldBoundary n).formPerm (bPos i) = _
    split
    next h =>
      obtain ⟨r, hr⟩ := split_range n (i + 1) h
      have eq : oldBoundary n =
          (p ++ [cPos i, bNeg i, cNeg i]) ++ bPos i :: cPos (i + 1) ::
            bNeg (i + 1) :: cNeg (i + 1) :: bPos (i + 1) :: r.flatMap feet := by
        simp [oldBoundary, hr, p, List.range_succ (n := i), feet, List.append_assoc]
      rw [eq] at hnd ⊢
      exact adjacent _ _ _ _ hnd
    next h =>
      obtain rfl : n = i + 1 := by omega
      have eq : oldBoundary (i + 1) =
          base :: (((List.range i).flatMap feet ++ [cPos i, bNeg i, cNeg i]) ++ [bPos i]) := by
        simp [oldBoundary, List.range_succ, feet, List.append_assoc]
      rw [eq, List.formPerm_cons_concat_apply_last]

private theorem start (n : ℕ) :
    step n base = (if 0 < n then cPos 0 else base) := by
  split
  next h =>
    obtain ⟨q, hq⟩ := split_range n 0 h
    have eq : oldBoundary n = base :: cPos 0 :: bNeg 0 :: cNeg 0 :: bPos 0 :: q.flatMap feet := by
      simp [oldBoundary, hq, feet]
    have hnd := old_nd n
    rw [eq] at hnd
    simpa [step, mate, eq] using List.formPerm_apply_head _ _ _ hnd
  next h =>
    obtain rfl : n = 0 := by omega
    simp [step, mate, oldBoundary]

private theorem trace (n m : ℕ) (hm : m ≤ n) :
    List.iterate (step n) base (4 * m + 1) = base :: (List.range m).flatMap route ∧
    (step n)^[4 * m + 1] base = (if m < n then cPos m else base) := by
  induction m with
  | zero => exact ⟨rfl, start n⟩
  | succ m ih =>
    have h : m < n := by omega
    obtain ⟨hl, hp⟩ := ih (by omega)
    rw [if_pos h] at hp
    obtain ⟨hc, hb, hc', hb'⟩ := edges n m h
    have hlen : 4 * (m + 1) + 1 = 4 * m + 1 + 4 := by omega
    rw [hlen, List.iterate_add, hl, hp]
    constructor
    · change (base :: (List.range m).flatMap route) ++
        [cPos m, step n (cPos m), step n (step n (cPos m)),
          step n (step n (step n (cPos m)))] = _
      simp [hc, hb, hc', List.range_succ, route]
    · rw [show 4 * m + 1 + 4 = 4 + (4 * m + 1) by omega,
        Function.iterate_add_apply, hp]
      change step n (step n (step n (step n (cPos m)))) = _
      rw [hc, hb, hc', hb']

private theorem order_perm (n : ℕ) :
    (base :: (List.range n).flatMap route).Perm (oldBoundary n) := by
  have hp (i : ℕ) : (route i).Perm (feet i) := by
    apply List.Perm.cons
    exact (List.Perm.swap (cNeg i) (bPos i) _).trans
      ((List.Perm.cons _ (List.Perm.swap (bNeg i) (bPos i) _)).trans
        (List.Perm.swap (bNeg i) (cNeg i) _))
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    simpa [oldBoundary, List.range_succ] using ih.append (hp n)

theorem OMA.solution : type_of% @OMA.S_mo_473844.main := by
  intro n
  have ht (k : ℕ) : tour k = base :: (List.range k).flatMap route := (trace k k le_rfl).1
  have hp : (tour n).Perm (oldBoundary n) := (ht n) ▸ order_perm n
  refine ⟨hp.nodup_iff.mpr (old_nd n), hp, ?_, ?_, ?_⟩
  · simpa using (trace n n le_rfl).2
  · rw [ht, ht]
    simp [List.range_succ, route]
  · intro G _ f c b
    rw [ht]
    simp only [List.map_cons, label, List.prod_cons]
    congr 1
    clear hp
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.map_append,
        List.prod_append, List.prod_append, ih]
      simp [route, label, commutatorElement_def, mul_assoc]
